module

public import Louvain.Aggregation

/-! # The passes

Each pass puts communities together, with fewer communities and a larger modularity unless it
changes nothing. The passes stop, and every level is a local maximum of the modularity for the moves
of the communities of the level before. -/

@[expose] public section

open Finset Function

namespace Louvain

variable {V : Type*} [Fintype V] {G : Network V}

/-- The communities of the first phase are among the initial ones, and one of them has disappeared
unless nothing has moved. -/
theorem Run.eq_id_or_exists_notMem_range {l : List V} {c : V → V} (h : Run G l id c) :
    c = id ∨ ∃ i, i ∉ Set.range c := by
  classical
  have range_subset : ∀ {l : List V} {c c' : V → V}, Run G l c c' → Set.range c' ⊆ Set.range c := by
    intro l c c' h
    induction h with
    | nil c => exact le_rfl
    | cons hc _ ih =>
      refine ih.trans ?_
      cases hc with
      | move j _ _ _ =>
        rintro _ ⟨x, rfl⟩
        rw [update_apply]
        split_ifs
        exacts [⟨j, rfl⟩, ⟨x, rfl⟩]
      | stay _ => exact le_rfl
  induction l with
  | nil => cases h; exact .inl rfl
  | cons i l ih =>
    cases h with
    | cons hc h =>
      cases hc with
      | move j hj _ _ =>
        refine .inr ⟨i, fun hi => ?_⟩
        obtain ⟨x, hx⟩ := range_subset h hi
        by_cases hxi : x = i
        · subst hxi; simp only [id, update_self] at hx; exact hj.1 hx
        · rw [update_of_ne hxi] at hx; exact hxi hx
      | stay _ => exact ih h

/-- The partition into single nodes has one community for each node. -/
def botEquiv (V : Type*) : Quotient (⊥ : Setoid V) ≃ V where
  toFun := Quotient.lift id fun a b (h : (⊥ : Setoid V) a b) => show a = b from h
  invFun := Quotient.mk _
  left_inv q := by induction q using Quotient.ind; rfl
  right_inv _ := rfl

theorem numCommunities_bot : numCommunities (⊥ : Setoid V) = Fintype.card V := by
  rw [numCommunities, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (botEquiv V)

open scoped Classical in
/-- No move of a whole community of `P` to a neighbouring one improves the modularity. -/
def IsStable (G : Network V) (P : Setoid V) : Prop :=
  IsLocalMax (aggregate G P) (id : Quotient P → Quotient P)

omit [Fintype V] in
theorem update_mk {ι : Type*} {P : Setoid V} {_ : DecidableEq (Quotient P)} [DecidableRel P]
    (c : Quotient P → ι) (i v : V) (l : ι) :
    update c ⟦i⟧ l ⟦v⟧ = if P v i then l else c ⟦v⟧ := by
  rw [update_apply]
  simp only [Quotient.eq]

/-- What a pass in a given order does: nothing, or it puts communities of the level before together,
with fewer communities and a larger modularity. -/
theorem PassInOrder.cases {P P' : Setoid V} {σ : List (Quotient P)} (h : PassInOrder G P σ P') :
    P ≤ P' ∧ ((P' = P ∧ IsStable G P) ∨
      (numCommunities P' < numCommunities P ∧
        modularity G (Quotient.mk P) < modularity G (Quotient.mk P'))) := by
  classical
  obtain ⟨c, ⟨t, hr, hmax⟩, rfl⟩ := h
  refine ⟨fun x y hxy => ?_, ?_⟩
  · change c ⟦x⟧ = c ⟦y⟧
    rw [Quotient.sound hxy]
  rcases hr.eq_id_or_exists_notMem_range with rfl | ⟨C, hC⟩
  · exact .inl ⟨Setoid.ext fun x y => Quotient.eq, hmax⟩
  · right
    constructor
    · rw [numCommunities, numCommunities, Nat.card_congr (Setoid.quotientKerEquivRange _)]
      have hsub : Set.range (fun i : V => c ⟦i⟧) ⊆ Set.range c := by
        rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩
      refine (Nat.card_mono (Set.toFinite _) hsub).trans_lt ?_
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_lt hC
    · have hne : c ≠ id := fun h => hC ⟨C, by rw [h]; rfl⟩
      have hlt : ∀ {l : List (Quotient P)} {d e : Quotient P → Quotient P},
          Run (aggregate G P) l d e → e = d ∨
            modularity (aggregate G P) d < modularity (aggregate G P) e := by
        intro l d e h
        exact h.isLocalMax_or_lt.imp_left And.left
      have := (hlt hr).resolve_left hne
      rw [modularity_aggregate_id, modularity_aggregate] at this
      refine this.trans_eq (modularity_congr G fun i j => ?_)
      exact (Quotient.eq (r := Setoid.ker fun i : V => c ⟦i⟧)).symm

/-- After a pass that changes nothing, no pass changes anything, whatever the order. -/
theorem IsStable.pass_eq {P P' : Setoid V}
    (hP : IsStable G P) (h : Pass G P P') : P' = P := by
  classical
  obtain ⟨σ, -, c, ⟨t, hr, -⟩, rfl⟩ := h
  rw [hP.run_eq hr]
  exact Setoid.ext fun x y => Quotient.eq

/-- What a pass does, in whatever order: nothing, and then no pass from `P` changes anything, or it
puts communities of `P` together, with fewer communities (`claim:decrease`) and a larger
modularity. -/
theorem Pass.cases {P P' : Setoid V} (h : Pass G P P') :
    P ≤ P' ∧ ((P' = P ∧ IsStable G P) ∨
      (numCommunities P' < numCommunities P ∧
        modularity G (Quotient.mk P) < modularity G (Quotient.mk P'))) :=
  let ⟨_, _, h⟩ := h
  h.cases

theorem exists_pass (G : Network V) (P : Setoid V) : ∃ P', Pass G P P' := by
  classical
  obtain ⟨c, hc⟩ := exists_firstPhase (aggregate G P) (σ := univ.toList) (by simp)
  exact ⟨_, _, ⟨nodup_toList _, by simp⟩, c, hc, rfl⟩

/-- The passes stop (`claim:stop`): on a network of `N` nodes, the hierarchy is constant from the
level `N - 1` on. -/
theorem IsHierarchy.eventually_const {H : ℕ → Setoid V} (hH : IsHierarchy G H) {k : ℕ}
    (hk : Fintype.card V ≤ k + 1) : H (k + 1) = H k := by
  have key : ∀ k, H (k + 1) = H k ∨ numCommunities (H (k + 1)) + (k + 1) ≤ Fintype.card V := by
    intro k
    induction k with
    | zero =>
      rcases (hH.2 0).cases.2 with ⟨h, -⟩ | ⟨h, -⟩
      · exact .inl h
      · rw [hH.1, numCommunities_bot] at h; exact .inr (by simpa using h)
    | succ k ih =>
      rcases (hH.2 (k + 1)).cases.2 with ⟨h, -⟩ | ⟨h, -⟩
      · exact .inl h
      · refine .inr ?_
        rcases ih with ih | ih
        · have hmax : IsStable G (H k) := by
            rcases (hH.2 k).cases.2 with ⟨-, h⟩ | ⟨h, -⟩
            · exact h
            · rw [ih] at h; exact absurd h (lt_irrefl _)
          have := hH.2 (k + 1)
          rw [ih] at this h
          rw [hmax.pass_eq this] at h
          exact absurd h (lt_irrefl _)
        · omega
  refine (key k).resolve_right fun h => ?_
  have hpos : 0 < numCommunities (H (k + 1)) := by
    have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    have : Nonempty (Quotient (H (k + 1))) := this.map (Quotient.mk _)
    exact Nat.card_pos
  omega

/-- The algorithm has an output on every network (`claim:stop`). -/
theorem exists_isOutput (G : Network V) : ∃ P, IsOutput G P := by
  choose next hnext using exists_pass G
  let H : ℕ → Setoid V := fun k => next^[k] ⊥
  have hH : IsHierarchy G H :=
    ⟨rfl, fun k => by simpa only [H, iterate_succ_apply'] using hnext (H k)⟩
  exact ⟨_, H, hH, Fintype.card V, rfl, hH.eventually_const (Nat.le_succ _)⟩

open scoped Classical in
/-- The intermediate partitions are local maxima of the modularity at different scales
(`claim:levels`): moving one entity, the community `S` of the level before that holds `i`, to the
community of a node `j` that a link joins to it does not improve the modularity. -/
theorem Pass.isLocalMax {P P' : Setoid V} (h : Pass G P P') {i j : V} (hij : ¬ P i j)
    (link : 0 < G.weight i j) :
    modularity G (fun v => if P v i then (⟦j⟧ : Quotient P') else ⟦v⟧)
      ≤ modularity G (Quotient.mk P') := by
  obtain ⟨σ, -, c, ⟨t, -, hmax⟩, rfl⟩ := h
  have hN : (aggregate G P).Neighbour ⟦i⟧ ⟦j⟧ := by
    refine ⟨fun h => hij (P.symm (Quotient.exact h)), ?_⟩
    refine lt_of_lt_of_le link ?_
    have hterm : ∀ a b : V, 0 ≤ if (⟦a⟧ : Quotient P) = ⟦i⟧ ∧ (⟦b⟧ : Quotient P) = ⟦j⟧
        then G.weight a b else 0 := fun a b => by split_ifs; exacts [G.nonneg a b, le_rfl]
    calc G.weight i j = if (⟦i⟧ : Quotient P) = ⟦i⟧ ∧ (⟦j⟧ : Quotient P) = ⟦j⟧
          then G.weight i j else 0 := by simp
      _ ≤ ∑ b, if (⟦i⟧ : Quotient P) = ⟦i⟧ ∧ (⟦b⟧ : Quotient P) = ⟦j⟧ then G.weight i b else 0 :=
          single_le_sum (fun b _ => hterm i b) (mem_univ j)
      _ ≤ (aggregate G P).weight ⟦i⟧ ⟦j⟧ :=
          single_le_sum (f := fun a => ∑ b, if (⟦a⟧ : Quotient P) = ⟦i⟧ ∧ (⟦b⟧ : Quotient P) = ⟦j⟧
            then G.weight a b else 0) (fun a _ => sum_nonneg fun b _ => hterm a b) (mem_univ i)
  have := hmax ⟦i⟧ ⟦j⟧ hN
  rw [gain, sub_nonpos, modularity_aggregate, modularity_aggregate] at this
  convert this using 1
  · refine modularity_congr G fun a b => ?_
    have hmk : ∀ v : V, (if P v i then (⟦j⟧ : Quotient (Setoid.ker fun i : V => c ⟦i⟧)) else ⟦v⟧)
        = ⟦if P v i then j else v⟧ := fun v => by split_ifs <;> rfl
    rw [hmk, hmk, Quotient.eq, update_mk, update_mk]
    change c ⟦_⟧ = c ⟦_⟧ ↔ _
    split_ifs <;> rfl
  · exact modularity_congr G fun a b => Quotient.eq (r := Setoid.ker fun i : V => c ⟦i⟧)

open scoped Classical in
/-- Moving a community of `P` to another one, on the network of the communities, merges the two. -/
theorem gain_aggregate_id (P : Setoid V) (i j : V) :
    gain (aggregate G P) id (⟦i⟧ : Quotient P) ⟦j⟧
      = modularity G (fun v => if P v i then (⟦j⟧ : Quotient P) else ⟦v⟧)
        - modularity G (Quotient.mk P) := by
  rw [gain, modularity_aggregate_id, modularity_aggregate]
  congr 2
  ext v
  rw [update_mk]
  rfl

open scoped Classical in
/-- A partition is stable when merging two linked communities does not improve the modularity. -/
theorem isStable_of_merge_le {P : Setoid V}
    (h : ∀ i j, ¬ P i j → 0 < G.weight i j →
      modularity G (fun v => if P v i then (⟦j⟧ : Quotient P) else ⟦v⟧)
        ≤ modularity G (Quotient.mk P)) : IsStable G P := by
  intro C D hCD
  have hex : ∃ i j, (⟦i⟧ : Quotient P) = C ∧ (⟦j⟧ : Quotient P) = D ∧ 0 < G.weight i j := by
    by_contra hno
    push Not at hno
    refine absurd hCD.2 (not_lt.2 (sum_nonpos fun i _ => sum_nonpos fun j _ => ?_))
    split_ifs with hij
    exacts [hno i j hij.1 hij.2, le_rfl]
  obtain ⟨i, j, rfl, rfl, hij⟩ := hex
  have hP : ¬ P i j := fun h => hCD.1 (Quotient.sound (P.symm h))
  simpa only [id, gain_aggregate_id, sub_nonpos] using h i j hP hij

open scoped Classical in
/-- The maximum that is attained when the passes stop (`claim:stop`) is a local one: putting two
communities of the output together, linked or not, does not improve the modularity. -/
theorem IsOutput.merge_le {P : Setoid V} (h : IsOutput G P) (i j : V) :
    modularity G (fun v => if P v i then (⟦j⟧ : Quotient P) else ⟦v⟧)
      ≤ modularity G (Quotient.mk P) := by
  obtain ⟨H, hH, k, rfl, hk⟩ := h
  have hmax : IsStable G (H k) := by
    rcases (hH.2 k).cases.2 with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · rw [hk] at h; exact absurd h (lt_irrefl _)
  have hgain : gain (aggregate G (H k)) id (⟦i⟧ : Quotient (H k)) ⟦j⟧ ≤ 0 := by
    by_cases hN : (aggregate G (H k)).Neighbour ⟦i⟧ ⟦j⟧
    · exact hmax _ _ hN
    by_cases hij : (⟦j⟧ : Quotient (H k)) = ⟦i⟧
    · rw [hij]; exact (gain_self (aggregate G (H k)) id (⟦i⟧ : Quotient (H k))).le
    have hw : (aggregate G (H k)).weight ⟦i⟧ ⟦j⟧ = 0 :=
      le_antisymm (not_lt.1 fun h => hN ⟨hij, h⟩) ((aggregate G (H k)).nonneg _ _)
    have hm := (aggregate G (H k)).totalWeight_nonneg
    have h1 : pull (aggregate G (H k)) id (⟦i⟧ : Quotient (H k)) ⟦i⟧ = 0 := by
      refine sum_eq_zero fun x _ => ?_
      rw [ite_eq_right]; rintro ⟨h, h'⟩; exact h h'
    have h2 : pull (aggregate G (H k)) id (⟦i⟧ : Quotient (H k)) ⟦j⟧ ≤ 0 := by
      refine sum_nonpos fun x _ => ?_
      split_ifs with hx
      · obtain rfl : x = ⟦j⟧ := hx.2
        rw [excess, hw, zero_sub, neg_nonpos]
        exact div_nonneg (mul_nonneg (Network.degree_nonneg _ _) (Network.degree_nonneg _ _))
          (by linarith)
      · exact le_rfl
    rw [gain_eq_pull]
    simp only [id] at h1 ⊢
    rw [h1, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h2
  rwa [gain_aggregate_id, sub_nonpos] at hgain

open scoped Classical in
/-- The network of single nodes is the original one, up to the names of the nodes. -/
theorem isIso_aggregate_bot (G : Network V) : IsIso (aggregate G ⊥) G (botEquiv V) := by
  have hmk : ∀ a b : V, (⟦a⟧ : Quotient (⊥ : Setoid V)) = ⟦b⟧ ↔ a = b := fun a b => Quotient.eq
  intro C D
  induction C using Quotient.ind with | _ i
  induction D using Quotient.ind with | _ j
  change G.weight i j = ∑ a, ∑ b, _
  simp only [hmk]
  rw [sum_eq_single i (fun a _ ha => by simp [ha]) (by simp),
    sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- On the original network a pass is the first phase itself: starting from single nodes, the
network of the communities is the original one, up to the names of the nodes. -/
theorem PassInOrder.firstPhase {P : Setoid V} {σ : List (Quotient (⊥ : Setoid V))}
    (h : PassInOrder G ⊥ σ P) :
    ∃ c, FirstPhase G (σ.map (botEquiv V)) c ∧ P = Setoid.ker c := by
  classical
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨_, (isIso_aggregate_bot G).firstPhase hc, Setoid.ext fun x y => ?_⟩
  change c ⟦x⟧ = c ⟦y⟧ ↔ botEquiv V (c ⟦x⟧) = botEquiv V (c ⟦y⟧)
  exact (botEquiv V).injective.eq_iff.symm

/-- A result of the first phase on the original network is a pass from the partition into single
nodes, the nodes being considered in the same order. -/
theorem FirstPhase.passInOrder {σ : List V} {c : V → V} (h : FirstPhase G σ c) :
    PassInOrder G ⊥ (σ.map (Quotient.mk ⊥)) (Setoid.ker c) := by
  classical
  refine ⟨_, (isIso_aggregate_bot G).symm.firstPhase h, Setoid.ext fun x y => ?_⟩
  change c x = c y ↔ (botEquiv V).symm (c x) = (botEquiv V).symm (c y)
  exact (botEquiv V).symm.injective.eq_iff.symm

open scoped Classical in
/-- A result of the first phase on a network `H` that is, up to the names of the nodes, the network
of the communities of `P` is a pass from `P`. -/
theorem FirstPhase.pass_of_isIso {W : Type*} [Fintype W] {H : Network W} {P : Setoid V}
    {e : Quotient P ≃ W} (he : IsIso (aggregate G P) H e) {σ : List W} (hσ : IsOrder σ) {c : W → W}
    (h : FirstPhase H σ c) : Pass G P (Setoid.ker fun i => c (e ⟦i⟧)) := by
  refine ⟨σ.map e.symm, ⟨hσ.1.map e.symm.injective, fun C => ?_⟩, _, he.symm.firstPhase h,
    Setoid.ext fun x y => ?_⟩
  · exact List.mem_map.2 ⟨e C, hσ.2 _, e.symm_apply_apply C⟩
  · change c (e ⟦x⟧) = c (e ⟦y⟧) ↔ e.symm (c (e ⟦x⟧)) = e.symm (c (e ⟦y⟧))
    exact e.symm.injective.eq_iff.symm

open scoped Classical in
/-- A pass from `P` is the first phase on any network `H` that is, up to the names of the nodes, the
network of the communities of `P`. -/
theorem Pass.firstPhase_of_isIso {W : Type*} [Fintype W] {H : Network W} {P P' : Setoid V}
    {e : Quotient P ≃ W} (he : IsIso (aggregate G P) H e) (h : Pass G P P') :
    ∃ (σ : List W) (c : W → W), IsOrder σ ∧ FirstPhase H σ c ∧
      P' = Setoid.ker fun i => c (e ⟦i⟧) := by
  obtain ⟨σ, hσ, c, hc, rfl⟩ := h
  refine ⟨σ.map e, _, ⟨hσ.1.map e.injective, fun w => ?_⟩, he.firstPhase hc,
    Setoid.ext fun x y => ?_⟩
  · exact List.mem_map.2 ⟨e.symm w, hσ.2 _, e.apply_symm_apply w⟩
  · change c ⟦x⟧ = c ⟦y⟧ ↔ e (c (e.symm (e ⟦x⟧))) = e (c (e.symm (e ⟦y⟧)))
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact e.injective.eq_iff.symm

open scoped Classical in
/-- Communities of communities (`claim:hierarchy`): the communities that a labelling `c` of the
communities of `P` puts together form the same network whether they are built from the network of
the communities of `P` or from the original one. -/
theorem isIso_aggregate_aggregate {P : Setoid V} {κ : Type*} [Finite κ] {c : Quotient P → κ}
    (hc : Surjective c) :
    ∃ e : Quotient (Setoid.ker c) ≃ Quotient (Setoid.ker fun i : V => c ⟦i⟧),
      (∀ i : V, e ⟦⟦i⟧⟧ = ⟦i⟧) ∧
        IsIso (aggregate (aggregate G P) (Setoid.ker c))
          (aggregate G (Setoid.ker fun i : V => c ⟦i⟧)) e := by
  have hq : Surjective fun i : V => c ⟦i⟧ := hc.comp Quotient.mk_surjective
  let e := (Setoid.quotientKerEquivOfSurjective c hc).trans
    (Setoid.quotientKerEquivOfSurjective _ hq).symm
  have he : ∀ i : V, e ⟦⟦i⟧⟧ = ⟦i⟧ := fun i => by
    rw [Equiv.trans_apply, Equiv.symm_apply_eq]; rfl
  refine ⟨e, he, fun C D => ?_⟩
  induction C using Quotient.ind with | _ C
  induction C using Quotient.ind with | _ i
  induction D using Quotient.ind with | _ D
  induction D using Quotient.ind with | _ j
  rw [he, he]
  have h1 : ∀ a b : Quotient P, (⟦a⟧ : Quotient (Setoid.ker c)) = ⟦b⟧ ↔ c a = c b :=
    fun a b => Quotient.eq
  have h2 : ∀ a b : V, (⟦a⟧ : Quotient (Setoid.ker fun i : V => c ⟦i⟧)) = ⟦b⟧ ↔ c ⟦a⟧ = c ⟦b⟧ :=
    fun a b => Quotient.eq
  have h3 := sum_aggregate G P fun C D => if c C = c ⟦i⟧ ∧ c D = c ⟦j⟧ then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at h3
  change ∑ a, ∑ b, _ = ∑ C, ∑ D, _
  simp only [h1, h2]
  exact h3.symm

/-- A hierarchy of two passes that ends at a stable partition gives an output of the algorithm. -/
theorem IsStable.isOutput {P₁ P₂ : Setoid V} (h : IsStable G P₂) (h₁ : Pass G ⊥ P₁)
    (h₂ : Pass G P₁ P₂) : IsOutput G P₂ := by
  have h₃ : Pass G P₂ P₂ := by
    obtain ⟨P', hP'⟩ := exists_pass G P₂
    rwa [h.pass_eq hP'] at hP'
  refine ⟨fun k => match k with | 0 => ⊥ | 1 => P₁ | _ => P₂, ⟨rfl, fun k => ?_⟩, 2, rfl, rfl⟩
  match k with
  | 0 => exact h₁
  | 1 => exact h₂
  | _ + 2 => exact h₃

end Louvain
