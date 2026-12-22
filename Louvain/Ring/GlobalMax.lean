module

public import Louvain.Ring.Counts
public import Mathlib.Tactic.IntervalCases

/-! # The ring of cliques: the global maximum of the modularity

No partition of the ring of `30` cliques of `5` nodes has a larger modularity than the partitions
into groups of two consecutive cliques, and no other partition reaches it.

For a community with total degree `d` and `e` links to the rest, `d² + 660 e ≥ 74 d`, with equality
only for two consecutive cliques: a community that splits a clique has `e ≥ 4`, and otherwise `d` is
`22` times its number of cliques. The sum over the communities gives `Q ≤ 1 - 74/660`. -/

@[expose] public section

open Finset Function

namespace Louvain

namespace IsRingOfCliques

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {q : V → ZMod 30}

open scoped Classical

/-- The total degree of a set of nodes. -/
noncomputable def degreeSum (G : SimpleGraph V) (S : Finset V) : ℝ :=
  ∑ a ∈ S, (ofSimpleGraph G).degree a

/-- The number of links that leave a set of nodes. -/
noncomputable def cut (G : SimpleGraph V) (S : Finset V) : ℝ :=
  ∑ a ∈ S, ∑ b ∈ Sᶜ, (ofSimpleGraph G).weight a b

/-- A set of nodes that splits a clique has at least `4` links to the rest. -/
theorem four_le_cut (h : IsRingOfCliques G 30 5 q) {S : Finset V} {u v : V} (hq : q u = q v)
    (hu : u ∈ S) (hv : v ∉ S) : 4 ≤ cut G S := by
  let A := S.filter fun x => q x = q u
  let B := Sᶜ.filter fun x => q x = q u
  have hAB : #A + #B = 5 := by
    rw [← h.card_filter (q u), ← card_union_of_disjoint]
    · congr 1
      ext x
      by_cases hx : x ∈ S <;> simp [A, B, hx]
    · exact disjoint_filter_filter (disjoint_compl_right)
  have hA : 1 ≤ #A := card_pos.2 ⟨u, by simp [A, hu]⟩
  have hB : 1 ≤ #B := card_pos.2 ⟨v, by simp [B, hv, hq]⟩
  have h4 : 4 ≤ #A * #B := by
    have : #B = 5 - #A := by omega
    have hA5 : #A ≤ 4 := by omega
    rw [this]
    interval_cases #A <;> simp
  have h1 : (#A * #B : ℝ) = ∑ a ∈ A, ∑ b ∈ B, (ofSimpleGraph G).weight a b := by
    have : ∀ a ∈ A, ∑ b ∈ B, (ofSimpleGraph G).weight a b = #B := by
      intro a ha
      rw [card_eq_sum_ones, Nat.cast_sum]
      refine sum_congr rfl fun b hb => ?_
      have ha := mem_filter.1 ha
      have hb := mem_filter.1 hb
      rw [h.weight_eq (ha.2.trans hb.2.symm), ite_eq_right, Nat.cast_one]
      rintro rfl
      exact (mem_compl.1 hb.1) ha.1
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  have h2 : ∑ a ∈ A, ∑ b ∈ B, (ofSimpleGraph G).weight a b ≤ cut G S := by
    refine (sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun b _ _ => (ofSimpleGraph G).nonneg a b).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun a _ _ => sum_nonneg fun b _ => (ofSimpleGraph G).nonneg a b
  have h3 : (4 : ℝ) ≤ #A * #B := by exact_mod_cast h4
  linarith

/-- The links that leave a union of cliques. -/
theorem cut_preimage (h : IsRingOfCliques G 30 5 q) (T : Finset (ZMod 30)) :
    cut G {v | q v ∈ T} = ∑ a ∈ T, ∑ b ∈ Tᶜ, (ringWeight a b : ℝ) := by
  have h1 : ∀ (U : Finset (ZMod 30)) (f : V → ℝ),
      ∑ v with q v ∈ U, f v = ∑ a ∈ U, ∑ v with q v = a, f v := by
    intro U f
    rw [← sum_fiberwise_of_maps_to (s := ({v | q v ∈ U} : Finset V)) (t := U) (g := q)
      (fun v hv => (mem_filter.1 hv).2)]
    refine sum_congr rfl fun a ha => sum_congr ?_ fun _ _ => rfl
    ext v
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hv => hv.2, fun hv => ⟨hv ▸ ha, hv⟩⟩
  have hcompl : (({v | q v ∈ T} : Finset V))ᶜ = ({v | q v ∈ Tᶜ} : Finset V) := by ext; simp
  rw [cut, hcompl, h1]
  refine sum_congr rfl fun a _ => ?_
  simp only [h1]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => h.sum_sum_weight a b

theorem degreeSum_preimage (h : IsRingOfCliques G 30 5 q) (T : Finset (ZMod 30)) :
    degreeSum G {v | q v ∈ T} = 22 * #T := by
  rw [degreeSum, ← sum_fiberwise_of_maps_to (t := T) (g := q) (fun v hv => (mem_filter.1 hv).2)]
  have : ∀ a ∈ T,
      ∑ v ∈ ({v | q v ∈ T} : Finset V) with q v = a, (ofSimpleGraph G).degree v = 22 := by
    intro a ha
    rw [← h.sum_degree_clique a]
    refine sum_congr ?_ fun _ _ => rfl
    ext v
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hv => hv.2, fun hv => ⟨hv ▸ ha, hv⟩⟩
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_comm]

/-- Each clique of `T` whose next or previous clique is not in `T` has a link that leaves `T`. -/
theorem le_sum_ringWeight (T : Finset (ZMod 30)) (a : ZMod 30) :
    ((if a + 1 ∈ T then 0 else 1) + (if a - 1 ∈ T then 0 else 1) : ℝ)
      ≤ ∑ b ∈ Tᶜ, (ringWeight a b : ℝ) := by
  have h1 : a + 1 ≠ a - 1 := by revert a; decide
  have hw1 : ringWeight a (a + 1) = 1 := by revert a; decide
  have hw2 : ringWeight a (a - 1) = 1 := by revert a; decide
  have h2 : ∑ b ∈ ({a + 1, a - 1} : Finset (ZMod 30)), (if b ∈ T then (0 : ℝ) else 1)
      ≤ ∑ b ∈ Tᶜ, (ringWeight a b : ℝ) := by
    have h3 : ∑ b ∈ ({a + 1, a - 1} : Finset (ZMod 30)), (if b ∈ T then (0 : ℝ) else 1)
        = ∑ b ∈ ({a + 1, a - 1} : Finset (ZMod 30)) with b ∉ T, (ringWeight a b : ℝ) := by
      rw [sum_filter]
      refine sum_congr rfl fun b hb => ?_
      rcases mem_insert.1 hb with rfl | hb
      · by_cases hT : a + 1 ∈ T <;> simp [hT, hw1]
      · obtain rfl := mem_singleton.1 hb
        by_cases hT : a - 1 ∈ T <;> simp [hT, hw2]
    rw [h3]
    exact sum_le_sum_of_subset_of_nonneg (fun b hb => mem_compl.2 (mem_filter.1 hb).2)
      fun _ _ _ => Nat.cast_nonneg _
  rwa [sum_pair h1] at h2

/-- The inequality for one community, and its equality case. -/
theorem community_bound (h : IsRingOfCliques G 30 5 q) {S : Finset V} (hS : S.Nonempty) :
    74 * degreeSum G S ≤ degreeSum G S ^ 2 + 660 * cut G S ∧
      (74 * degreeSum G S = degreeSum G S ^ 2 + 660 * cut G S →
        ∃ a, S = ({v | q v = a ∨ q v = a + 1} : Finset V)) := by
  by_cases hsplit : ∃ u v, q u = q v ∧ u ∈ S ∧ v ∉ S
  · obtain ⟨u, v, hq, hu, hv⟩ := hsplit
    have h4 := h.four_le_cut hq hu hv
    have : 74 * degreeSum G S < degreeSum G S ^ 2 + 660 * cut G S := by
      nlinarith [sq_nonneg (degreeSum G S - 37)]
    exact ⟨this.le, fun he => absurd he this.ne⟩
  push Not at hsplit
  let T := S.image q
  have hST : S = ({v | q v ∈ T} : Finset V) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, T, mem_image]
    exact ⟨fun hv => ⟨v, hv, rfl⟩, fun ⟨u, hu, huv⟩ => hsplit u v huv hu⟩
  have hD : degreeSum G S = 22 * #T := by rw [hST]; exact h.degreeSum_preimage T
  have hE : cut G S = ∑ a ∈ T, ∑ b ∈ Tᶜ, (ringWeight a b : ℝ) := by
    rw [hST]; exact h.cut_preimage T
  have hT0 : T.Nonempty := hS.image q
  -- the cliques of `T` at the ends of its arcs
  have hends : ∑ a ∈ T, ((if a + 1 ∈ T then 0 else 1) + (if a - 1 ∈ T then 0 else 1) : ℝ)
      ≤ cut G S := by
    rw [hE]; exact sum_le_sum fun a _ => le_sum_ringWeight T a
  have hE0 : 0 ≤ cut G S := by
    rw [hE]; exact sum_nonneg fun a _ => sum_nonneg fun b _ => Nat.cast_nonneg _
  by_cases h4 : 4 ≤ #T
  · have h4' : (4 : ℝ) ≤ #T := by exact_mod_cast h4
    have : 74 * degreeSum G S < degreeSum G S ^ 2 + 660 * cut G S := by rw [hD]; nlinarith
    exact ⟨this.le, fun he => absurd he this.ne⟩
  have hne : T ≠ univ := by
    intro hu
    rw [hu, card_univ, ZMod.card] at h4
    exact h4 (by norm_num)
  have step : ∀ s : ZMod 30, (∀ a ∈ T, a + s ∈ T) → (∀ b : ZMod 30, ∃ k : ℕ, b = k * s) →
      False := by
    intro s hs hgen
    obtain ⟨a, ha⟩ := hT0
    refine hne (eq_univ_iff_forall.2 fun b => ?_)
    obtain ⟨k, hk⟩ := hgen (b - a)
    have : ∀ k : ℕ, a + k * s ∈ T := by
      intro k
      induction k with
      | zero => simpa using ha
      | succ k ih => rw [Nat.cast_succ, add_one_mul, ← add_assoc]; exact hs _ ih
    rw [show b = a + k * s by rw [← hk]; ring]
    exact this k
  have hsucc : ∃ a ∈ T, a + 1 ∉ T := by
    by_contra hno
    push Not at hno
    exact step 1 hno fun b => ⟨b.val, by simp⟩
  have hpred : ∃ a ∈ T, a - 1 ∉ T := by
    by_contra hno
    push Not at hno
    exact step (-1) (fun a ha => by rw [← sub_eq_add_neg]; exact hno a ha)
      fun b => ⟨(-b).val, by simp⟩
  have h2 : 2 ≤ cut G S := by
    obtain ⟨a, ha, ha'⟩ := hsucc
    obtain ⟨b, hb, hb'⟩ := hpred
    rw [sum_add_distrib] at hends
    have h5 : (1 : ℝ) ≤ ∑ a ∈ T, if a + 1 ∈ T then (0 : ℝ) else 1 := by
      refine le_trans (by simp [ha']) (single_le_sum
        (f := fun a => if a + 1 ∈ T then (0 : ℝ) else 1) (fun a _ => by split_ifs <;> norm_num) ha)
    have h6 : (1 : ℝ) ≤ ∑ a ∈ T, if a - 1 ∈ T then (0 : ℝ) else 1 := by
      refine le_trans (by simp [hb']) (single_le_sum
        (f := fun a => if a - 1 ∈ T then (0 : ℝ) else 1) (fun a _ => by split_ifs <;> norm_num) hb)
    linarith
  have hT1 : 1 ≤ #T := card_pos.2 hT0
  have hcases : #T = 1 ∨ #T = 2 ∨ #T = 3 := by omega
  rcases hcases with h1 | h1 | h1
  · have : 74 * degreeSum G S < degreeSum G S ^ 2 + 660 * cut G S := by
      rw [hD, h1]; norm_num; linarith
    exact ⟨this.le, fun he => absurd he this.ne⟩
  · refine ⟨by rw [hD, h1]; norm_num; linarith, fun he => ?_⟩
    have hcut : cut G S = 2 := by rw [hD, h1] at he; norm_num at he; linarith
    obtain ⟨a, b, hab, hTab⟩ := card_eq_two.1 h1
    have hfin : ∀ a, S = ({v | q v ∈ ({a, a + 1} : Finset (ZMod 30))} : Finset V) →
        ∃ a, S = ({v | q v = a ∨ q v = a + 1} : Finset V) := fun a ha =>
      ⟨a, by rw [ha]; ext v; simp⟩
    by_cases hb1 : b = a + 1
    · exact hfin a (by rw [hST, hTab, hb1])
    by_cases ha1 : a = b + 1
    · exact hfin b (by rw [hST, hTab, ha1, pair_comm])
    · exfalso
      have hx1 : ∀ x : ZMod 30, x + 1 ≠ x := by decide
      have hx2 : ∀ x : ZMod 30, x - 1 ≠ x := by decide
      have e1 : a + 1 ∉ T := by
        rw [hTab]; simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hx1 a, Ne.symm hb1⟩
      have e2 : a - 1 ∉ T := by
        rw [hTab]; simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hx2 a, fun h' => ha1 (by rw [← h']; ring)⟩
      have e3 : b + 1 ∉ T := by
        rw [hTab]; simp only [mem_insert, mem_singleton, not_or]
        exact ⟨Ne.symm ha1, hx1 b⟩
      have e4 : b - 1 ∉ T := by
        rw [hTab]; simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h' => hb1 (by rw [← h']; ring), hx2 b⟩
      have hsum :
          ∑ x ∈ T, ((if x + 1 ∈ T then 0 else 1) + (if x - 1 ∈ T then 0 else 1) : ℝ) = 4 := by
        have : ∀ x ∈ T, ((if x + 1 ∈ T then 0 else 1) + (if x - 1 ∈ T then 0 else 1) : ℝ) = 2 := by
          intro x hx
          rw [hTab, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · rw [ite_eq_right e1, ite_eq_right e2]; norm_num
          · rw [ite_eq_right e3, ite_eq_right e4]; norm_num
        rw [sum_congr rfl this, sum_const, h1]; norm_num
      linarith
  · have : 74 * degreeSum G S < degreeSum G S ^ 2 + 660 * cut G S := by
      rw [hD, h1]; norm_num; linarith
    exact ⟨this.le, fun he => absurd he this.ne⟩

/-- The term of a community in the modularity, by its total degree and its links to the rest. -/
theorem modularity_eq (h : IsRingOfCliques G 30 5 q) (P : Setoid V) :
    modularity (ofSimpleGraph G) (Quotient.mk P)
      = 293 / 330 - ∑ C : Quotient P, (degreeSum G {v | ⟦v⟧ = C} ^ 2 + 660 * cut G {v | ⟦v⟧ = C}
          - 74 * degreeSum G {v | ⟦v⟧ = C}) / 660 ^ 2 := by
  have hm : 2 * (ofSimpleGraph G).totalWeight = 660 := by rw [h.totalWeight_eq]; norm_num
  have htot : ∀ C : Quotient P, totWeight (ofSimpleGraph G) (Quotient.mk P) C
      = degreeSum G {v | ⟦v⟧ = C} := fun C => totWeight_eq _ _ _
  have hin : ∀ C : Quotient P, inWeight (ofSimpleGraph G) (Quotient.mk P) C
      = degreeSum G {v | ⟦v⟧ = C} - cut G {v | ⟦v⟧ = C} := by
    intro C
    rw [eq_sub_iff_add_eq, inWeight_eq, cut, degreeSum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => sum_add_sum_compl _ _
  have hsum : ∑ C : Quotient P, degreeSum G {v | ⟦v⟧ = C} = 660 := by
    rw [← hm, Network.two_mul_totalWeight]
    exact sum_fiberwise_of_maps_to (fun v _ => mem_univ (⟦v⟧ : Quotient P)) _
  rw [modularity_eq_sum, hm]
  simp only [htot, hin]
  rw [eq_sub_iff_add_eq, ← sum_add_distrib]
  have : ∀ C : Quotient P, (degreeSum G {v | ⟦v⟧ = C} - cut G {v | ⟦v⟧ = C}) / 660
      - (degreeSum G {v | ⟦v⟧ = C} / 660) ^ 2 + (degreeSum G {v | ⟦v⟧ = C} ^ 2
        + 660 * cut G {v | ⟦v⟧ = C} - 74 * degreeSum G {v | ⟦v⟧ = C}) / 660 ^ 2
      = 586 / 660 ^ 2 * degreeSum G {v | ⟦v⟧ = C} := fun C => by ring
  rw [sum_congr rfl fun C _ => this C, ← mul_sum, hsum]
  norm_num

/-- The global maximum of the modularity of the ring (`claim:ring2`): no partition has a modularity
larger than `293/330`. -/
theorem modularity_le (h : IsRingOfCliques G 30 5 q) (P : Setoid V) :
    modularity (ofSimpleGraph G) (Quotient.mk P) ≤ 293 / 330 := by
  rw [h.modularity_eq, sub_le_self_iff]
  refine sum_nonneg fun C _ => div_nonneg (sub_nonneg.2 ?_) (by norm_num)
  induction C using Quotient.ind with | _ v
  exact (h.community_bound ⟨v, by simp⟩).1

/-- The global maximum is reached only by the groups of two consecutive cliques (`claim:ring2`). -/
theorem isPairing_of_modularity_eq (h : IsRingOfCliques G 30 5 q) {P : Setoid V}
    (hP : modularity (ofSimpleGraph G) (Quotient.mk P) = 293 / 330) : IsPairing q P := by
  rw [h.modularity_eq, sub_eq_self, sum_eq_zero_iff_of_nonneg] at hP
  swap
  · intro C _
    refine div_nonneg (sub_nonneg.2 ?_) (by norm_num)
    induction C using Quotient.ind with | _ v
    exact (h.community_bound ⟨v, by simp⟩).1
  have hcomm : ∀ v : V, ∃ a, ∀ u, P u v ↔ q u = a ∨ q u = a + 1 := by
    intro v
    have h1 := hP ⟦v⟧ (mem_univ _)
    rw [div_eq_zero_iff, sub_eq_zero] at h1
    obtain ⟨a, ha⟩ := (h.community_bound ⟨v, by simp⟩).2 (h1.resolve_right (by norm_num)).symm
    refine ⟨a, fun u => ?_⟩
    have := Finset.ext_iff.1 ha u
    simp only [mem_filter, mem_univ, true_and] at this
    rw [← this]
    exact Quotient.eq.symm
  choose r hr using h.surjective
  choose f hf using hcomm
  -- `F a` is the first clique of the community of the clique `a`
  let F : ZMod 30 → ZMod 30 := fun a => f (r a)
  have hF : ∀ u a, P u (r a) ↔ q u = F a ∨ q u = F a + 1 := fun u a => hf (r a) u
  have hself : ∀ a, a = F a ∨ a = F a + 1 := fun a => by
    have := (hF (r a) a).1 (P.refl _)
    rwa [hr] at this
  have hinj : ∀ x y : ZMod 30, (x = y ∨ x = y + 1) → (x + 1 = y ∨ x + 1 = y + 1) → x = y := by
    decide
  have hFeq : ∀ a b, (b = F a ∨ b = F a + 1) → F b = F a := by
    intro a b hb
    have hba : P (r b) (r a) := (hF _ _).2 (by rwa [hr])
    have hall : ∀ u, (q u = F b ∨ q u = F b + 1) ↔ (q u = F a ∨ q u = F a + 1) := fun u => by
      rw [← hF, ← hF]
      exact ⟨fun h' => P.trans h' hba, fun h' => P.trans h' (P.symm hba)⟩
    have e1 := (hall (r (F b))).1 (.inl (hr _))
    have e2 := (hall (r (F b + 1))).1 (.inr (hr _))
    rw [hr] at e1 e2
    exact hinj _ _ e1 e2
  let s := F 0
  have hne : (1 : ZMod 30) ≠ 0 := by decide
  have heven : ∀ k : ℕ, F (s + 2 * k) = s + 2 * k := by
    intro k
    induction k with
    | zero => simpa using hFeq 0 s (.inl rfl)
    | succ k ih =>
      have h1 : F (s + 2 * k + 1) = s + 2 * k := by
        have := hFeq (s + 2 * k) (s + 2 * k + 1) (.inr (by rw [ih]))
        rw [this, ih]
      have h2 : s + 2 * ((k + 1 : ℕ) : ZMod 30) = s + 2 * k + 1 + 1 := by push_cast; ring
      rw [h2]
      rcases hself (s + 2 * k + 1 + 1) with h3 | h3
      · exact h3.symm
      · exfalso
        have h4 : F (s + 2 * k + 1 + 1) = s + 2 * k + 1 := (add_right_cancel h3).symm
        have h5 := hFeq (s + 2 * k + 1 + 1) (s + 2 * k + 1) (.inl h4.symm)
        rw [h4, h1] at h5
        exact hne (by simpa using h5)
  have hodd : ∀ k : ℕ, F (s + 2 * k + 1) = s + 2 * k := fun k => by
    rw [hFeq (s + 2 * k) (s + 2 * k + 1) (.inr (by rw [heven])), heven]
  have hform : ∀ a, F a = s + 2 * (((a - s).val / 2 : ℕ) : ZMod 30) := by
    intro a
    have ha : a = s + ((a - s).val : ZMod 30) := by simp
    rcases Nat.even_or_odd' (a - s).val with ⟨k, hk | hk⟩
    · rw [hk] at ha ⊢
      rw [Nat.mul_div_cancel_left _ (by norm_num)]
      conv_lhs => rw [ha]
      push_cast
      exact heven k
    · rw [hk] at ha ⊢
      rw [show (2 * k + 1) / 2 = k by omega]
      conv_lhs => rw [ha]
      push_cast
      rw [← add_assoc]
      exact hodd k
  have hcancel : ∀ x y : ZMod 30,
      2 * ((x.val / 2 : ℕ) : ZMod 30) = 2 * ((y.val / 2 : ℕ) : ZMod 30) →
        x.val / 2 = y.val / 2 := by decide +kernel
  refine ⟨s, fun u v => ?_⟩
  have hPF : P u v ↔ F (q u) = F (q v) := by
    have hu : P u (r (q u)) := (hF _ _).2 (hself _)
    have hv : P v (r (q v)) := (hF _ _).2 (hself _)
    constructor
    · intro huv
      have : P (r (q u)) (r (q v)) := P.trans (P.symm hu) (P.trans huv hv)
      rw [hF, hr] at this
      exact hFeq _ _ this
    · intro huv
      have : P u (r (q v)) := (hF _ _).2 (by rw [← huv]; exact hself _)
      exact P.trans this (P.symm hv)
  rw [hPF, hform, hform, add_right_inj]
  exact ⟨hcancel _ _, fun h' => by rw [h']⟩

end IsRingOfCliques

end Louvain
