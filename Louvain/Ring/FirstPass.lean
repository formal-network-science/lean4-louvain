module

public import Louvain.Ring.Counts

/-! # The ring of cliques: the first pass

The first pass of the algorithm finds the cliques of the ring, for every order of the nodes, every
breaking rule and every choice of the nodes that the links between cliques are attached to.

At every step each community lies in one clique, and each clique has at most one community of more
than one node. A node that moves joins the community of its clique with two nodes other than itself,
if there is one, since it has at least two links to it and at most one to any other community.
Otherwise it joins a single node of its clique, since the nodes of the neighbouring cliques that it
is linked to have larger degrees than the nodes of its own clique without outside links. -/

@[expose] public section

open Finset Function

namespace Louvain

namespace IsRingOfCliques

variable {V ι : Type*} [Fintype V] {G : SimpleGraph V} {q : V → ZMod 30} {c : V → ι} {i : V}

open scoped Classical

/-- The invariant of the first phase: each community lies in one clique, and two communities of
more than one node lie in different cliques. -/
structure Invariant (q : V → ZMod 30) (c : V → ι) : Prop where
  clique : ∀ x y, c x = c y → q x = q y
  unique : ∀ x y x' y', x ≠ y → c x = c y → x' ≠ y' → c x' = c y' → q x = q x' → c x = c x'

theorem pull_eq (h : IsRingOfCliques G 30 5 q) (c : V → ι) (i : V) (l : ι) :
    pull (ofSimpleGraph G) c i l = ∑ j with j ≠ i ∧ c j = l, (ofSimpleGraph G).weight i j
      - (ofSimpleGraph G).degree i * (∑ j with j ≠ i ∧ c j = l, (ofSimpleGraph G).degree j)
        / 660 := by
  rw [pull, ← sum_filter, mul_sum, sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [excess, h.totalWeight_eq]; norm_num

/-- The pull of a community of the clique of `i`, by the number of its nodes other than `i`. -/
theorem le_pull (h : IsRingOfCliques G 30 5 q) {l : ι} (hl : ∀ x, x ≠ i → c x = l → q x = q i) :
    (#{j | j ≠ i ∧ c j = l} : ℝ) - 96 / 660 ≤ pull (ofSimpleGraph G) c i l := by
  have h1 : ∑ j with j ≠ i ∧ c j = l, (ofSimpleGraph G).weight i j = #{j | j ≠ i ∧ c j = l} := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj := (mem_filter.1 hj).2
    rw [h.weight_eq (hl j hj.1 hj.2).symm, ite_eq_right hj.1, Nat.cast_one]
  have h2 : ∑ j with j ≠ i ∧ c j = l, (ofSimpleGraph G).degree j
      ≤ 22 - (ofSimpleGraph G).degree i := by
    rw [← h.sum_degree_erase]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
      fun j _ _ => (ofSimpleGraph G).degree_nonneg j
    have hj := (mem_filter.1 hj).2
    exact mem_erase.2 ⟨hj.1, by simpa using hl j hj.1 hj.2⟩
  have h3 := h.four_le_degree i
  have h4 := h.degree_le_six i
  rw [h.pull_eq, h1]
  have :
      (ofSimpleGraph G).degree i * ∑ j with j ≠ i ∧ c j = l, (ofSimpleGraph G).degree j ≤ 96 := by
    nlinarith
  linarith

theorem one_lt_pull (h : IsRingOfCliques G 30 5 q) (hc : ∀ x y, c x = c y → q x = q y) {x y : V}
    (hx : x ≠ i) (hy : y ≠ i) (hxy : x ≠ y) (hcxy : c x = c y) (hq : q x = q i) :
    1 < pull (ofSimpleGraph G) c i (c x) := by
  have h1 := h.le_pull (i := i) (l := c x) fun z _ hz => (hc z x hz).trans hq
  have h2 : 1 < #{j | j ≠ i ∧ c j = c x} :=
    one_lt_card.2 ⟨x, by simp [hx], y, by simp [hy, hcxy], hxy⟩
  have h3 : (2 : ℝ) ≤ #{j | j ≠ i ∧ c j = c x} := by exact_mod_cast h2
  linarith

theorem pull_pos (h : IsRingOfCliques G 30 5 q) (hc : ∀ x y, c x = c y → q x = q y) {x : V}
    (hx : x ≠ i) (hq : q x = q i) : 0 < pull (ofSimpleGraph G) c i (c x) := by
  have h1 := h.le_pull (i := i) (l := c x) fun z _ hz => (hc z x hz).trans hq
  have h2 : 0 < #{j | j ≠ i ∧ c j = c x} := card_pos.2 ⟨x, by simp [hx]⟩
  have h3 : (1 : ℝ) ≤ #{j | j ≠ i ∧ c j = c x} := by exact_mod_cast h2
  linarith

/-- The pull of the community of a node `x` that has no other node but perhaps `i`. -/
theorem pull_single (h : IsRingOfCliques G 30 5 q) {x : V} (hx : x ≠ i) (hq : q x = q i)
    (hs : ∀ y, y ≠ i → c y = c x → y = x) : pull (ofSimpleGraph G) c i (c x)
      = 1 - (ofSimpleGraph G).degree i * (ofSimpleGraph G).degree x / 660 := by
  have h1 : ({j | j ≠ i ∧ c j = c x} : Finset V) = {x} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hj => hs j hj.1 hj.2, fun hj => by subst hj; exact ⟨hx, rfl⟩⟩
  rw [h.pull_eq, h1, sum_singleton, sum_singleton, h.weight_eq hq.symm, ite_eq_right hx]

/-- The pull of a community of another clique. -/
theorem pull_cross (h : IsRingOfCliques G 30 5 q) (hc : ∀ x y, c x = c y → q x = q y) {j : V}
    (hij : G.Adj i j) (hq : q j ≠ q i) : pull (ofSimpleGraph G) c i (c j)
      ≤ 1 - (ofSimpleGraph G).degree i * 5 / 660 := by
  have h1 : ∑ x with x ≠ i ∧ c x = c j, (ofSimpleGraph G).weight i x ≤ 1 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
      fun x _ _ => (ofSimpleGraph G).nonneg i x) (h.sum_weight_le_one i hq)
    have hx := (mem_filter.1 hx).2
    simpa using hc x j hx.2
  have h2 : 5 ≤ ∑ x with x ≠ i ∧ c x = c j, (ofSimpleGraph G).degree x := by
    have h3 : 5 ≤ (ofSimpleGraph G).degree j := h.five_le_degree hij.symm (Ne.symm hq)
    refine h3.trans (single_le_sum (fun x _ => (ofSimpleGraph G).degree_nonneg x) ?_)
    simpa using hij.ne'
  have h3 := h.four_le_degree i
  rw [h.pull_eq]
  have : (ofSimpleGraph G).degree i * 5 ≤ (ofSimpleGraph G).degree i
      * ∑ x with x ≠ i ∧ c x = c j, (ofSimpleGraph G).degree x :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  linarith

theorem gain_le_gain_iff (h : IsRingOfCliques G 30 5 q) (c : V → ι) (i : V) (l l' : ι) :
    gain (ofSimpleGraph G) c i l ≤ gain (ofSimpleGraph G) c i l' ↔
      pull (ofSimpleGraph G) c i l ≤ pull (ofSimpleGraph G) c i l' := by
  rw [gain_eq_pull, gain_eq_pull, h.totalWeight_eq]
  constructor <;> intro h <;> linarith

omit [Fintype V] in
theorem neighbour_of_clique (h : IsRingOfCliques G 30 5 q) {x : V} (hx : x ≠ i) (hq : q x = q i) :
    (ofSimpleGraph G).Neighbour i x := by
  refine ⟨hx, ?_⟩
  rw [h.weight_eq hq.symm, ite_eq_right hx]; norm_num

/-- Each step of the first phase keeps the invariant. -/
theorem invariant_consider (h : IsRingOfCliques G 30 5 q) (hc : Invariant q c) {c' : V → ι}
    (hs : Consider (ofSimpleGraph G) c i c') : Invariant q c' := by
  cases hs with
  | stay _ => exact hc
  | move j hj pos max =>
    have hmax : ∀ x, x ≠ i → q x = q i →
        pull (ofSimpleGraph G) c i (c x) ≤ pull (ofSimpleGraph G) c i (c j) := fun x hx hq =>
      (h.gain_le_gain_iff c i _ _).1 (max x (h.neighbour_of_clique hx hq))
    have hadj : G.Adj i j := by
      by_contra hno
      have := hj.2
      simp [ofSimpleGraph, hno] at this
    have hd := h.four_le_degree i
    -- the node joins a community of its own clique
    have hqj : q j = q i := by
      by_contra hq
      have hcross := h.pull_cross hc.clique hadj hq
      obtain ⟨a, hai, hqa, hda⟩ := h.exists_degree_eq_four i
      have ha := hmax a hai hqa
      by_cases hs : ∀ y, y ≠ i → c y = c a → y = a
      · rw [h.pull_single hai hqa hs, hda] at ha
        linarith
      · push Not at hs
        obtain ⟨y, hyi, hy, hya⟩ := hs
        have := h.one_lt_pull hc.clique hai hyi (Ne.symm hya) hy.symm hqa
        linarith
    have hval : ∀ x, x ≠ i → update c i (c j) x = c x := fun x hx => update_of_ne hx _ _
    -- a community of the clique with two nodes other than `i` is the one that `i` joins
    have hbig : ∀ x y, x ≠ i → y ≠ i → x ≠ y → c x = c y → q x = q i → c x = c j := by
      intro x y hx hy hxy hcxy hqx
      by_cases hs : ∀ z, z ≠ i → c z = c j → z = j
      · have h1 := h.one_lt_pull hc.clique hx hy hxy hcxy hqx
        have h2 := hmax x hx hqx
        rw [h.pull_single hj.1 hqj hs] at h2
        have h3 := h.four_le_degree j
        have : 0 ≤ (ofSimpleGraph G).degree i * (ofSimpleGraph G).degree j := by nlinarith
        linarith
      · push Not at hs
        obtain ⟨z, hzi, hz, hzj⟩ := hs
        exact hc.unique x y j z hxy hcxy (Ne.symm hzj) hz.symm (hqx.trans hqj.symm)
    have hclique : ∀ x y, update c i (c j) x = update c i (c j) y → q x = q y := by
      intro x y hxy
      by_cases hx : x = i <;> by_cases hy : y = i
      · rw [hx, hy]
      · subst hx; rw [update_self, hval y hy] at hxy; exact hqj.symm.trans (hc.clique _ _ hxy)
      · subst hy; rw [update_self, hval x hx] at hxy; exact (hc.clique _ _ hxy).trans hqj
      · rw [hval x hx, hval y hy] at hxy; exact hc.clique _ _ hxy
    -- the label of a community with two nodes in the clique of `i` is that of `j`
    have hlab : ∀ x y, x ≠ y → update c i (c j) x = update c i (c j) y → q x = q i →
        update c i (c j) x = c j := by
      intro x y hxy hcxy hqx
      by_cases hx : x = i
      · subst hx; exact update_self ..
      by_cases hy : y = i
      · subst hy; rw [hcxy]; exact update_self ..
      rw [hval x hx, hval y hy] at hcxy
      rw [hval x hx]
      exact hbig x y hx hy hxy hcxy hqx
    refine ⟨hclique, fun x y x' y' hxy hcxy hxy' hcxy' hqq => ?_⟩
    by_cases hqx : q x = q i
    · rw [hlab x y hxy hcxy hqx, hlab x' y' hxy' hcxy' (hqq ▸ hqx)]
    · have hne : ∀ z, q z = q x → z ≠ i := fun z hz hzi => hqx (by rw [← hz, hzi])
      have hx := hne x rfl
      have hy := hne y (hclique _ _ hcxy).symm
      have hx' := hne x' hqq.symm
      have hy' := hne y' ((hclique _ _ hcxy').symm.trans hqq.symm)
      rw [hval x hx, hval y hy] at hcxy
      rw [hval x' hx', hval y' hy'] at hcxy'
      rw [hval x hx, hval x' hx']
      exact hc.unique x y x' y' hxy hcxy hxy' hcxy' hqq

theorem invariant_run (h : IsRingOfCliques G 30 5 q) (hc : Invariant q c) {σ : List V} {c' : V → ι}
    (hr : Run (ofSimpleGraph G) σ c c') : Invariant q c' := by
  induction hr with
  | nil _ => exact hc
  | cons hs _ ih => exact ih (h.invariant_consider hc hs)

/-- At a local maximum with the invariant, the communities are the cliques. -/
theorem eq_of_isLocalMax (h : IsRingOfCliques G 30 5 q) (hc : Invariant q c)
    (hmax : IsLocalMax (ofSimpleGraph G) c) {x y : V} (hq : q x = q y) : c x = c y := by
  by_contra hne
  have hxy : x ≠ y := fun h => hne (by rw [h])
  -- a node alone in its community would join another community of its clique
  have key : ∀ x y, q x = q y → c x ≠ c y → ¬ ∀ z, c z = c x → z = x := by
    intro x y hq hne hs
    have hyx : y ≠ x := fun h => hne (by rw [h])
    have h1 := hmax x y (h.neighbour_of_clique hyx hq.symm)
    rw [← gain_self (ofSimpleGraph G) c x, h.gain_le_gain_iff] at h1
    have h2 := h.pull_pos hc.clique hyx hq.symm
    have h3 : pull (ofSimpleGraph G) c x (c x) = 0 :=
      sum_eq_zero fun z _ => by
        rw [ite_eq_right]
        rintro ⟨hz, hz'⟩
        exact hz (hs z hz')
    linarith
  have h1 := key x y hq hne
  have h2 := key y x hq.symm (Ne.symm hne)
  push Not at h1 h2
  obtain ⟨x', hx', hxx'⟩ := h1
  obtain ⟨y', hy', hyy'⟩ := h2
  exact hne (hc.unique x x' y y' (Ne.symm hxx') hx'.symm (Ne.symm hyy') hy'.symm hq)

/-- The first pass finds the natural partition of the ring of `30` cliques of `5` nodes, where each
community is a clique (`claim:ring1`): it does so for every order of the nodes and every breaking
rule. -/
theorem firstPass (h : IsRingOfCliques G 30 5 q) {P : Setoid V}
    (hP : Pass (ofSimpleGraph G) ⊥ P) : P = Setoid.ker q := by
  obtain ⟨σ, -, hσ⟩ := hP
  obtain ⟨c, ⟨t, hr, hmax⟩, rfl⟩ := hσ.firstPhase
  have hc : Invariant q c := h.invariant_run
    ⟨fun x y hxy => by rw [show x = y from hxy], fun x y _ _ hxy hcxy => absurd hcxy hxy⟩ hr
  exact Setoid.ext fun x y => ⟨hc.clique x y, h.eq_of_isLocalMax hc hmax⟩

end IsRingOfCliques

end Louvain
