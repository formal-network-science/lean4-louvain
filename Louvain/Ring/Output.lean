module

public import Louvain.Ring.SecondPass

/-! # The ring of cliques: the outputs of the algorithm

The groups of two consecutive cliques are the partitions of maximum modularity, and an output of the
algorithm. Another order of the cliques in the second pass gives an output whose modularity is
smaller, so the output depends on the order of the nodes. -/

@[expose] public section

open Finset Function

namespace Louvain

open Compute

theorem modularity_ringNetwork_pairs :
    modularity ringNetwork (fun a : Fin 30 => a.val / 2) = 293 / 330 := by
  have h1 : (∑ i : Fin 30, ∑ j : Fin 30, if i.val / 2 = j.val / 2 then ringWeight i j else 0)
      = 630 := by decide +kernel
  have h2 : (∑ i : Fin 30, ∑ j : Fin 30, if i.val / 2 = j.val / 2 then 22 * 22 else 0)
      = 29040 := by decide +kernel
  refine (modularity_natNetwork (n := 30) (hw := ringWeight_comm) ringDegree ringTotal (by decide)
    _).trans ?_
  refine (congrArg₂ (fun x y : ℕ => (((660 : ℕ) : ℝ) * x - y) / ((660 : ℕ) : ℝ) ^ 2) h1 h2).trans ?_
  norm_num

/-- The labels `skipLabel` once the community of `a` has been merged into that of `b`. -/
def mergeLabel (a b x : Fin 30) : Fin 30 :=
  if skipLabel x = skipLabel a then skipLabel b else skipLabel x

/-- Whether merging the communities of `a` and `b` does not improve the modularity. -/
def mergeOk (a b : Fin 30) : Bool :=
  660 * (∑ i, ∑ j, if mergeLabel a b i = mergeLabel a b j then ringWeight i j else 0)
      + (∑ i : Fin 30, ∑ j : Fin 30, if skipLabel i = skipLabel j then 22 * 22 else 0)
    ≤ 660 * (∑ i : Fin 30, ∑ j : Fin 30, if skipLabel i = skipLabel j then ringWeight i j else 0)
      + ∑ i, ∑ j, if mergeLabel a b i = mergeLabel a b j then 22 * 22 else 0

/-- Whether two cliques are not linked. -/
def unlinked (a b : Fin 30) : Bool := ringWeight a b == 0

theorem mergeOk_of_link : ∀ a b : Fin 30,
    unlinked a b = true ∨ skipLabel a = skipLabel b ∨ mergeOk a b = true := by decide +kernel

/-- Merging two linked communities of `skipLabel` does not improve the modularity. -/
theorem skip_merge_le (a b : Fin 30) (hab : ringWeight a b ≠ 0) (hne : skipLabel a ≠ skipLabel b) :
    modularity ringNetwork (mergeLabel a b) ≤ modularity ringNetwork skipLabel :=
  modularity_natNetwork_le (n := 30) (hw := ringWeight_comm) ringDegree ringTotal (by decide)
    (of_decide_eq_true (((mergeOk_of_link a b).resolve_left
      fun h => hab (beq_iff_eq.1 h)).resolve_left hne))

theorem not_pairing_skip : ∀ s : Fin 30, ¬ ∀ a b : Fin 30,
    skipLabel a = skipLabel b ↔ (a - s).val / 2 = (b - s).val / 2 := by decide +kernel

theorem isOrder_skip : IsOrder skipOrder := by
  constructor <;> decide +kernel

namespace IsRingOfCliques

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {q : V → ZMod 30}

open scoped Classical

/-- The modularity of a partition of the cliques is computed on the network of the cliques. -/
theorem modularity_comp {ι : Type*} (h : IsRingOfCliques G 30 5 q) (d : ZMod 30 → ι) :
    modularity (ofSimpleGraph G) (fun v => d (q v)) = modularity ringNetwork d := by
  have h1 := h.isIso_ringNetwork.modularity d
  have h2 := modularity_aggregate (ofSimpleGraph G) (Setoid.ker q) (d ∘ h.cliqueEquiv)
  exact h2.symm.trans h1

/-- The groups of two consecutive cliques have the modularity `293/330`, the global maximum
(`claim:ring2`). -/
theorem modularity_of_isPairing (h : IsRingOfCliques G 30 5 q) {P : Setoid V}
    (hP : IsPairing q P) : modularity (ofSimpleGraph G) (Quotient.mk P) = 293 / 330 := by
  obtain ⟨s, hs⟩ := hP
  have h1 : modularity (ofSimpleGraph G) (Quotient.mk P)
      = modularity (ofSimpleGraph G) (fun v => (q v - s).val / 2) :=
    modularity_congr _ fun u v => Quotient.eq.trans (hs u v)
  have h2 := h.modularity_comp fun a => (a - s).val / 2
  have h3 := (isIso_shift (-s)).modularity (fun a : Fin 30 => a.val / 2)
  have h4 : modularity ringNetwork (fun a : ZMod 30 => (a - s).val / 2)
      = modularity ringNetwork ((fun a : Fin 30 => a.val / 2) ∘ Equiv.addRight (-s)) := by
    refine congrArg (modularity ringNetwork) (funext fun a : ZMod 30 => ?_)
    change (a - s).val / 2 = (a + -s).val / 2
    rw [sub_eq_add_neg]
  exact h1.trans (h2.trans (h4.trans (h3.trans modularity_ringNetwork_pairs)))

/-- A partition has the maximum modularity exactly when it combines the cliques into groups of two
(`claim:ring2`). -/
theorem modularity_eq_iff (h : IsRingOfCliques G 30 5 q) (P : Setoid V) :
    modularity (ofSimpleGraph G) (Quotient.mk P) = 293 / 330 ↔ IsPairing q P :=
  ⟨h.isPairing_of_modularity_eq, h.modularity_of_isPairing⟩

/-- After the second pass nothing changes: no pass changes a partition of maximum modularity. -/
theorem isStable_of_isPairing (h : IsRingOfCliques G 30 5 q) {P : Setoid V} (hP : IsPairing q P) :
    IsStable (ofSimpleGraph G) P := by
  refine isStable_of_merge_le fun i j _ _ => ?_
  rw [h.modularity_of_isPairing hP]
  let f : V → Quotient P := fun v => if P v i then ⟦j⟧ else ⟦v⟧
  exact le_of_eq_of_le (modularity_congr _ fun u v => (Quotient.eq (r := Setoid.ker f)).symm)
    (h.modularity_le (Setoid.ker f))

theorem pass_cliques (h : IsRingOfCliques G 30 5 q) :
    Pass (ofSimpleGraph G) ⊥ (Setoid.ker q) := by
  obtain ⟨P, hP⟩ := exists_pass (ofSimpleGraph G) ⊥
  rwa [h.firstPass hP] at hP

/-- With the cliques in the order of the ring in the second pass, the algorithm ends with the
cliques merged into groups of two (`claim:ring3`), the global maximum of the modularity. -/
theorem exists_isOutput_isPairing (h : IsRingOfCliques G 30 5 q) :
    ∃ P, IsPairing q P ∧ IsOutput (ofSimpleGraph G) P := by
  choose v hv using h.surjective
  let σ : List (Quotient (Setoid.ker q)) := (List.range 30).map fun k : ℕ => ⟦v (0 + (k : ZMod 30))⟧
  have hσ : IsOrder σ := by
    constructor
    · refine List.Nodup.map_on (fun a ha b hb hab => ?_) List.nodup_range
      have h1 : q (v (0 + (a : ZMod 30))) = q (v (0 + (b : ZMod 30))) := Quotient.exact hab
      rw [hv, hv, zero_add, zero_add, ZMod.natCast_eq_natCast_iff'] at h1
      have := List.mem_range.1 ha
      have := List.mem_range.1 hb
      omega
    · intro C
      induction C using Quotient.ind with | _ u
      refine List.mem_map.2 ⟨(q u).val, List.mem_range.2 (ZMod.val_lt _), Quotient.sound ?_⟩
      change q (v _) = q u
      rw [hv]; simp
  obtain ⟨c, hc⟩ := exists_firstPhase (aggregate (ofSimpleGraph G) (Setoid.ker q)) hσ.2
  have h2 : PassInOrder (ofSimpleGraph G) (Setoid.ker q) σ (Setoid.ker fun i => c ⟦i⟧) :=
    ⟨c, hc, rfl⟩
  have h3 := h.secondPass (v := fun k : ℕ => v (0 + (k : ZMod 30))) (fun k _ => hv _) h2
  exact ⟨_, h3, (h.isStable_of_isPairing h3).isOutput h.pass_cliques ⟨σ, hσ, h2⟩⟩

/-- In another order of the cliques, the second pass does not find the global maximum of the
modularity, and the algorithm stops there (`claim:ring2`). -/
theorem exists_isOutput_lt (h : IsRingOfCliques G 30 5 q) :
    ∃ P, Pass (ofSimpleGraph G) (Setoid.ker q) P ∧ IsOutput (ofSimpleGraph G) P ∧
      modularity (ofSimpleGraph G) (Quotient.mk P) < 293 / 330 := by
  let d : ZMod 30 → Fin 30 := fun a => skipLabel a
  let P : Setoid V := Setoid.ker fun v => d (q v)
  have hmk : ∀ u v : V, (⟦u⟧ : Quotient P) = ⟦v⟧ ↔ d (q u) = d (q v) := fun u v => Quotient.eq
  have hpass : Pass (ofSimpleGraph G) (Setoid.ker q) P := by
    have h1 := h.isIso_ringNetwork.symm.firstPhase firstPhase_skip
    refine ⟨_, ⟨isOrder_skip.1.map h.cliqueEquiv.symm.injective, fun C => ?_⟩, _, h1, ?_⟩
    · exact List.mem_map.2 ⟨h.cliqueEquiv C, isOrder_skip.2 _, h.cliqueEquiv.symm_apply_apply C⟩
    · refine Setoid.ext fun u v => ?_
      change d (q u) = d (q v) ↔ h.cliqueEquiv.symm (d (q u)) = h.cliqueEquiv.symm (d (q v))
      exact h.cliqueEquiv.symm.injective.eq_iff.symm
  have hstable : IsStable (ofSimpleGraph G) P := by
    refine isStable_of_merge_le fun i j hij hw => ?_
    have h1 : modularity (ofSimpleGraph G) (Quotient.mk P) = modularity ringNetwork d :=
      (modularity_congr _ hmk).trans (h.modularity_comp d)
    let d' : ZMod 30 → Fin 30 := fun x => mergeLabel (q i) (q j) x
    have h2 : modularity (ofSimpleGraph G) (fun v => if P v i then (⟦j⟧ : Quotient P) else ⟦v⟧)
        = modularity ringNetwork d' := by
      refine (modularity_congr _ fun u v => ?_).trans (h.modularity_comp d')
      have h3 : ∀ v : V, (if P v i then (⟦j⟧ : Quotient P) else ⟦v⟧) = ⟦if P v i then j else v⟧ :=
        fun v => by split_ifs <;> rfl
      have h4 : ∀ v : V, d (q (if P v i then j else v)) = d' (q v) := fun v => by
        by_cases hv : d (q v) = d (q i)
        · rw [ite_eq_left (show P v i from hv)]
          exact (ite_eq_left (show skipLabel (q v) = skipLabel (q i) from hv)).symm
        · rw [ite_eq_right (show ¬ P v i from hv)]
          exact (ite_eq_right (show ¬ skipLabel (q v) = skipLabel (q i) from hv)).symm
      rw [h3, h3, hmk, h4, h4]
    rw [h1, h2]
    have hne : ringWeight (q i) (q j) ≠ 0 := by
      intro h0
      have h5 := h.sum_sum_weight (q i) (q j)
      rw [h0, Nat.cast_zero] at h5
      have h6 := (sum_eq_zero_iff_of_nonneg fun a _ => sum_nonneg fun b _ =>
        (ofSimpleGraph G).nonneg a b).1 h5 i (by simp)
      have h7 := (sum_eq_zero_iff_of_nonneg fun b _ => (ofSimpleGraph G).nonneg i b).1 h6 j
        (by simp)
      exact hw.ne' h7
    exact skip_merge_le (q i) (q j) hne hij
  refine ⟨P, hpass, hstable.isOutput h.pass_cliques hpass, lt_of_le_of_ne (h.modularity_le P) ?_⟩
  intro hmax
  obtain ⟨s, hs⟩ := h.isPairing_of_modularity_eq hmax
  refine not_pairing_skip s fun a b => ?_
  obtain ⟨u, rfl⟩ := h.surjective a
  obtain ⟨w, rfl⟩ := h.surjective b
  exact hs u w

/-- The output of the algorithm depends on the order of the nodes (`claim:order`). -/
theorem exists_isOutput_ne (h : IsRingOfCliques G 30 5 q) :
    ∃ P P', IsOutput (ofSimpleGraph G) P ∧ IsOutput (ofSimpleGraph G) P' ∧
      modularity (ofSimpleGraph G) (Quotient.mk P')
        < modularity (ofSimpleGraph G) (Quotient.mk P) := by
  obtain ⟨P, hP, hout⟩ := h.exists_isOutput_isPairing
  obtain ⟨P', -, hout', hlt⟩ := h.exists_isOutput_lt
  exact ⟨P, P', hout, hout', by rwa [h.modularity_of_isPairing hP]⟩

end IsRingOfCliques

/-- A ring of `30` cliques of `5` nodes: the node `0` of each clique is linked to the node `1` of
the next one. -/
def ringGraph : SimpleGraph (ZMod 30 × Fin 5) where
  Adj u v := (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (v.1 = u.1 + 1 ∧ u.2 = 0 ∧ v.2 = 1) ∨
    (u.1 = v.1 + 1 ∧ v.2 = 0 ∧ u.2 = 1)
  symm := ⟨fun u v h => by
    rcases h with ⟨h, h'⟩ | h | h
    exacts [.inl ⟨h.symm, h'.symm⟩, .inr (.inr h), .inr (.inl h)]⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨-, h⟩ | ⟨-, h, h'⟩ | ⟨-, h, h'⟩
    · exact h rfl
    · rw [h] at h'; exact absurd h' (by decide)
    · rw [h] at h'; exact absurd h' (by decide)⟩

/-- The ring of cliques exists. -/
theorem isRingOfCliques_ringGraph : IsRingOfCliques ringGraph 30 5 Prod.fst where
  card a := by
    rw [Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x : ZMod 30 => x = a)),
      Nat.card_prod]
    simp
  clique u v h hne := .inl ⟨h, fun h' => hne (Prod.ext h h')⟩
  link a := by
    have h1 : ∀ a : ZMod 30, a ≠ a + 1 := by decide
    have h2 : ∀ a : ZMod 30, a ≠ a + 1 + 1 := by decide
    refine ⟨((a, 0), (a + 1, 1)), ⟨rfl, rfl, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩, ?_⟩
    rintro ⟨⟨a', x⟩, ⟨b', y⟩⟩ ⟨ha, hb, h⟩
    dsimp only at ha hb
    subst ha; subst hb
    rcases h with ⟨h, -⟩ | ⟨-, h, h'⟩ | ⟨h, -⟩
    · exact absurd h (h1 _)
    · dsimp only at h h'; rw [h, h']
    · exact absurd h (h2 _)
  noLink u v h := by
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    exacts [.inl h, .inr (.inl h), .inr (.inr h)]

end Louvain
