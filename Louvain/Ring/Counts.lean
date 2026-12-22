module

public import Louvain.Passes
public import Mathlib.Tactic.FinCases

/-! # The ring of cliques: the numbers of links

The numbers of links inside and between the cliques of a ring of `30` cliques of `5` nodes, and the
degrees of its nodes, wherever the links between cliques are attached. -/

@[expose] public section

open Finset Function

namespace Louvain

/-- The weights of the network of the cliques of the ring: `20` on each clique, twice its `10`
links, and `1` between consecutive ones. -/
def ringWeight (a b : ZMod 30) : ℕ := if a = b then 20 else if b = a + 1 ∨ a = b + 1 then 1 else 0

theorem ringWeight_comm : ∀ a b, ringWeight a b = ringWeight b a := by decide

theorem sum_ringWeight : ∀ a, ∑ b, ringWeight a b = 22 := by decide +kernel

namespace IsRingOfCliques

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {q : V → ZMod 30}

open scoped Classical

theorem card_filter (h : IsRingOfCliques G 30 5 q) (a : ZMod 30) : #{v | q v = a} = 5 := by
  rw [← h.card a, Nat.card_eq_fintype_card, Fintype.card_subtype]

omit [Fintype V] in
theorem weight_eq (h : IsRingOfCliques G 30 5 q) {i j : V} (hij : q i = q j) :
    (ofSimpleGraph G).weight i j = if j = i then 0 else 1 := by
  by_cases hj : j = i
  · subst hj; simp [ofSimpleGraph]
  · simp [ofSimpleGraph, hj, h.clique i j hij (Ne.symm hj)]

/-- Each node is linked to the `4` other nodes of its clique. -/
theorem sum_weight_clique (h : IsRingOfCliques G 30 5 q) (i : V) :
    ∑ j with q j = q i, (ofSimpleGraph G).weight i j = 4 := by
  have h1 : ∑ j with q j = q i, (ofSimpleGraph G).weight i j
      = ∑ j with q j = q i, ((1 : ℝ) - if j = i then 1 else 0) := by
    refine sum_congr rfl fun j hj => ?_
    rw [h.weight_eq (mem_filter.1 hj).2.symm]
    split_ifs <;> norm_num
  rw [h1, sum_sub_distrib, sum_const, h.card_filter, sum_ite_eq' _ i]
  simp; norm_num

/-- The weight of the links between two cliques, each counted from the first one. -/
theorem sum_sum_weight (h : IsRingOfCliques G 30 5 q) (a b : ZMod 30) :
    ∑ i with q i = a, ∑ j with q j = b, (ofSimpleGraph G).weight i j = ringWeight a b := by
  have hsucc : ∀ a, ∑ i with q i = a, ∑ j with q j = a + 1, (ofSimpleGraph G).weight i j = 1 := by
    intro a
    obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, huniq⟩ := h.link a
    rw [sum_eq_single u, sum_eq_single v]
    · simp [ofSimpleGraph, huv]
    · intro j hj hjv
      have : ¬ G.Adj u j := fun hadj =>
        hjv (congrArg Prod.snd (huniq (u, j) ⟨hu, (mem_filter.1 hj).2, hadj⟩))
      simp [ofSimpleGraph, this]
    · intro hv'; exact absurd (by simpa using hv) hv'
    · intro i hi hiu
      refine sum_eq_zero fun j hj => ?_
      have : ¬ G.Adj i j := fun hadj =>
        hiu (congrArg Prod.fst (huniq (i, j) ⟨(mem_filter.1 hi).2, (mem_filter.1 hj).2, hadj⟩))
      simp [ofSimpleGraph, this]
    · intro hu'; exact absurd (by simpa using hu) hu'
  by_cases hab : a = b
  · subst hab
    have : ∀ i ∈ ({i | q i = a} : Finset V),
        ∑ j with q j = a, (ofSimpleGraph G).weight i j = 4 := by
      intro i hi
      obtain rfl := (mem_filter.1 hi).2
      exact h.sum_weight_clique i
    rw [sum_congr rfl this, sum_const, h.card_filter]
    simp [ringWeight]; norm_num
  by_cases h1 : b = a + 1
  · subst h1
    have : (1 : ZMod 30) ≠ 0 := by decide
    rw [hsucc]; simp [ringWeight, this]
  by_cases h2 : a = b + 1
  · subst h2
    have h0 : (1 : ZMod 30) ≠ 0 := by decide
    have hswap : ∑ i with q i = b + 1, ∑ j with q j = b, (ofSimpleGraph G).weight i j
        = ∑ j with q j = b, ∑ i with q i = b + 1, (ofSimpleGraph G).weight j i := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => (ofSimpleGraph G).symm i j
    rw [hswap, hsucc]
    simp [ringWeight, h0]
  · have hz : ringWeight a b = 0 := by simp [ringWeight, hab, h1, h2]
    rw [hz, Nat.cast_zero]
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    have hi := (mem_filter.1 hi).2
    have hj := (mem_filter.1 hj).2
    have : ¬ G.Adj i j := fun hadj => by
      rcases h.noLink i j hadj with h' | h' | h' <;> rw [hi, hj] at h'
      exacts [hab h', h1 h', h2 h']
    simp [ofSimpleGraph, this]

theorem sum_fiber {M : Type*} [AddCommMonoid M] (q : V → ZMod 30) (f : V → M) :
    ∑ i, f i = ∑ a, ∑ i with q i = a, f i := by
  rw [← sum_fiberwise_of_maps_to (fun i _ => mem_univ (q i))]

/-- The degrees of the nodes of a clique add up to `22`: `10` links inside it, counted twice, and
the two links that leave it. -/
theorem sum_degree_clique (h : IsRingOfCliques G 30 5 q) (a : ZMod 30) :
    ∑ i with q i = a, (ofSimpleGraph G).degree i = 22 := by
  have : ∀ i, (ofSimpleGraph G).degree i
      = ∑ b, ∑ j with q j = b, (ofSimpleGraph G).weight i j := fun i => sum_fiber q _
  simp only [this]
  rw [sum_comm]
  simp only [h.sum_sum_weight]
  exact_mod_cast sum_ringWeight a

/-- The ring has `330` links. -/
theorem totalWeight_eq (h : IsRingOfCliques G 30 5 q) : (ofSimpleGraph G).totalWeight = 330 := by
  have h1 := (ofSimpleGraph G).two_mul_totalWeight
  rw [sum_fiber q] at h1
  simp only [h.sum_degree_clique, sum_const, card_univ, ZMod.card] at h1
  norm_num at h1
  linarith

/-- A node has at most one link to each other clique. -/
theorem sum_weight_le_one (h : IsRingOfCliques G 30 5 q) (i : V) {b : ZMod 30} (hb : b ≠ q i) :
    ∑ j with q j = b, (ofSimpleGraph G).weight i j ≤ 1 := by
  have h1 : ∑ j with q j = b, (ofSimpleGraph G).weight i j
      ≤ ∑ i' with q i' = q i, ∑ j with q j = b, (ofSimpleGraph G).weight i' j :=
    single_le_sum (f := fun i' => ∑ j with q j = b, (ofSimpleGraph G).weight i' j)
      (fun i' _ => sum_nonneg fun j _ => (ofSimpleGraph G).nonneg i' j) (by simp)
  rw [h.sum_sum_weight] at h1
  refine h1.trans ?_
  have : ringWeight (q i) b ≤ 1 := by
    simp only [ringWeight, hb.symm, ite_false]; split_ifs <;> norm_num
  exact_mod_cast this

theorem degree_eq (h : IsRingOfCliques G 30 5 q) (i : V) :
    (ofSimpleGraph G).degree i = 4 + ∑ j with q j ≠ q i, (ofSimpleGraph G).weight i j := by
  rw [← h.sum_weight_clique i, Network.degree, sum_filter_add_sum_filter_not]

theorem four_le_degree (h : IsRingOfCliques G 30 5 q) (i : V) : 4 ≤ (ofSimpleGraph G).degree i := by
  rw [h.degree_eq]
  have : 0 ≤ ∑ j with q j ≠ q i, (ofSimpleGraph G).weight i j :=
    sum_nonneg fun j _ => (ofSimpleGraph G).nonneg i j
  linarith

/-- A node with a link to another clique has degree at least `5`. -/
theorem five_le_degree (h : IsRingOfCliques G 30 5 q) {i j : V} (hij : G.Adj i j)
    (hq : q j ≠ q i) : 5 ≤ (ofSimpleGraph G).degree i := by
  rw [h.degree_eq]
  have : (ofSimpleGraph G).weight i j ≤ ∑ j with q j ≠ q i, (ofSimpleGraph G).weight i j :=
    single_le_sum (fun j _ => (ofSimpleGraph G).nonneg i j) (by simpa using hq)
  simp only [ofSimpleGraph, hij, ite_true] at this ⊢
  linarith

theorem degree_eq_four_or (h : IsRingOfCliques G 30 5 q) (i : V) :
    (ofSimpleGraph G).degree i = 4 ∨ 5 ≤ (ofSimpleGraph G).degree i := by
  by_cases hi : ∃ j, G.Adj i j ∧ q j ≠ q i
  · obtain ⟨j, hj, hq⟩ := hi
    exact .inr (h.five_le_degree hj hq)
  · push Not at hi
    left
    rw [h.degree_eq, sum_eq_zero, add_zero]
    intro j hj
    have : ¬ G.Adj i j := fun hadj => (mem_filter.1 hj).2 (hi j hadj)
    simp [ofSimpleGraph, this]

/-- The degrees of the other nodes of the clique of `i`. -/
theorem sum_degree_erase (h : IsRingOfCliques G 30 5 q) (i : V) :
    ∑ j ∈ ({j | q j = q i} : Finset V).erase i, (ofSimpleGraph G).degree j
      = 22 - (ofSimpleGraph G).degree i := by
  rw [← h.sum_degree_clique (q i), eq_sub_iff_add_eq, sum_erase_add _ _ (by simp)]

theorem card_erase (h : IsRingOfCliques G 30 5 q) (i : V) :
    #(({j | q j = q i} : Finset V).erase i) = 4 := by
  rw [card_erase_of_mem (by simp), h.card_filter]

theorem degree_le_six (h : IsRingOfCliques G 30 5 q) (i : V) : (ofSimpleGraph G).degree i ≤ 6 := by
  have h1 := card_nsmul_le_sum (({j | q j = q i} : Finset V).erase i) (ofSimpleGraph G).degree 4
    fun j _ => h.four_le_degree j
  rw [h.sum_degree_erase, h.card_erase] at h1
  norm_num at h1
  linarith

/-- Among the other nodes of a clique, one has no link to another clique. -/
theorem exists_degree_eq_four (h : IsRingOfCliques G 30 5 q) (i : V) :
    ∃ j, j ≠ i ∧ q j = q i ∧ (ofSimpleGraph G).degree j = 4 := by
  by_contra hno
  push Not at hno
  have h1 := card_nsmul_le_sum (({j | q j = q i} : Finset V).erase i) (ofSimpleGraph G).degree 5
    fun j hj => (h.degree_eq_four_or j).resolve_left
      (hno j (ne_of_mem_erase hj) (by simpa using mem_of_mem_erase hj))
  rw [h.sum_degree_erase, h.card_erase] at h1
  have := h.four_le_degree i
  norm_num at h1
  linarith

theorem surjective (h : IsRingOfCliques G 30 5 q) : Surjective q := by
  intro a
  have : (({v | q v = a} : Finset V)).Nonempty := card_pos.1 (by rw [h.card_filter]; norm_num)
  obtain ⟨v, hv⟩ := this
  exact ⟨v, by simpa using hv⟩

end IsRingOfCliques

end Louvain
