module

public import Louvain.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # The modularity of a weighted network

The modularity as a sum over the communities, its range, and the gain of modularity when a node
moves, with Eq. (2) of the paper. -/

@[expose] public section

open Finset Function

namespace Louvain

variable {V ι : Type*} [Fintype V] (G : Network V)

theorem Network.degree_nonneg (i : V) : 0 ≤ G.degree i := sum_nonneg fun j _ => G.nonneg i j

theorem Network.two_mul_totalWeight : 2 * G.totalWeight = ∑ i, G.degree i := by
  simp only [totalWeight, degree]; ring

theorem Network.totalWeight_nonneg : 0 ≤ G.totalWeight := by
  have := G.two_mul_totalWeight
  have h : 0 ≤ ∑ i, G.degree i := sum_nonneg fun i _ => G.degree_nonneg i
  linarith

/-- `Σ_in`: the sum of the weights `A_ab` over the ordered pairs of nodes of the community `l`. Each
link inside the community counts twice, once from each end. -/
noncomputable def inWeight (c : V → ι) (l : ι) : ℝ := by
  classical exact ∑ a, ∑ b, if c a = l ∧ c b = l then G.weight a b else 0

/-- `Σ_tot`: the sum of the weights of the links attached to the nodes of the community `l`. -/
noncomputable def totWeight (c : V → ι) (l : ι) : ℝ := by
  classical exact ∑ a, if c a = l then G.degree a else 0

/-- `k_{i,in}`: the sum of the weights of the links from `i` to the nodes of the community `l`. -/
noncomputable def linkWeight (c : V → ι) (i : V) (l : ι) : ℝ := by
  classical exact ∑ b, if c b = l then G.weight i b else 0

theorem inWeight_eq [DecidableEq ι] (c : V → ι) (l : ι) :
    inWeight G c l = ∑ a with c a = l, ∑ b with c b = l, G.weight a b := by
  rw [inWeight, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : c a = l
  · simp only [ha, true_and, ite_true, sum_filter]
  · simp [ha]

theorem totWeight_eq [DecidableEq ι] (c : V → ι) (l : ι) :
    totWeight G c l = ∑ a with c a = l, G.degree a := by
  rw [totWeight, sum_filter]
  exact sum_congr rfl fun a _ => by congr

/-- The term of the pair `i, j` in the modularity, `A_ij - k_i k_j / (2m)`. -/
noncomputable def excess (i j : V) : ℝ :=
  G.weight i j - G.degree i * G.degree j / (2 * G.totalWeight)

theorem excess_comm (i j : V) : excess G i j = excess G j i := by
  rw [excess, excess, G.symm i j, mul_comm (G.degree i)]

open scoped Classical in
/-- The excess between `i` and the other nodes of the community `l`. -/
noncomputable def pull (c : V → ι) (i : V) (l : ι) : ℝ :=
  ∑ j, if j ≠ i ∧ c j = l then excess G i j else 0

theorem pull_congr {c c' : V → ι} {i : V} (h : ∀ j, j ≠ i → c j = c' j) (l : ι) :
    pull G c i l = pull G c' i l := by
  classical
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · simp [hj]
  · simp [hj, h j hj]

open scoped Classical in
/-- The modularity splits into the pairs without `i`, and the pairs of `i` with its community. -/
theorem modularity_eq_pull (c : V → ι) (i : V) :
    modularity G c = 1 / (2 * G.totalWeight) *
      ((∑ a, ∑ b, if a ≠ i ∧ b ≠ i ∧ c a = c b then excess G a b else 0)
        + 2 * pull G c i (c i) + excess G i i) := by
  rw [modularity]
  congr 1
  have hterm : ∀ a b, (G.weight a b - G.degree a * G.degree b / (2 * G.totalWeight))
      * (if c a = c b then (1 : ℝ) else 0)
      = (if a ≠ i ∧ b ≠ i ∧ c a = c b then excess G a b else 0)
        + (if a = i then (if b ≠ i ∧ c b = c i then excess G i b else 0) else 0)
        + (if b = i then (if a ≠ i ∧ c a = c i then excess G i a else 0) else 0)
        + (if a = i then (if b = i then excess G i i else 0) else 0) := by
    intro a b
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha; subst hb; simp [excess]
    · subst ha; simp [hb, excess, eq_comm]
    · subst hb; simp only [ha, excess_comm G b a]; simp [excess, ha]
    · simp [ha, hb, excess]
  simp only [hterm, sum_add_distrib]
  have h1 : ∑ a, ∑ b, (if a = i then (if b ≠ i ∧ c b = c i then excess G i b else 0) else 0)
      = pull G c i (c i) := by
    rw [sum_eq_single i (fun a _ ha => by simp [ha]) (by simp)]
    simp [pull]
  have h2 : ∑ a, ∑ b, (if b = i then (if a ≠ i ∧ c a = c i then excess G i a else 0) else 0)
      = pull G c i (c i) := by
    simp [pull]
  have h3 : ∑ a, ∑ b, (if a = i then (if b = i then excess G i i else 0) else 0) = excess G i i := by
    rw [sum_eq_single i (fun a _ ha => by simp [ha]) (by simp)]
    simp
  rw [h1, h2, h3]; ring

/-- The gain of a move compares the excess between the node and its two communities. -/
theorem gain_eq_pull (c : V → ι) (i : V) (l : ι) :
    gain G c i l = 1 / G.totalWeight * (pull G c i l - pull G c i (c i)) := by
  classical
  have hp : pull G (update c i l) i l = pull G c i l :=
    pull_congr G (fun j hj => update_of_ne hj _ _) l
  have hrest : (∑ a, ∑ b, if a ≠ i ∧ b ≠ i ∧ update c i l a = update c i l b
      then excess G a b else 0)
      = ∑ a, ∑ b, if a ≠ i ∧ b ≠ i ∧ c a = c b then excess G a b else 0 := by
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases ha : a = i
    · simp [ha]
    by_cases hb : b = i
    · simp [hb]
    simp [ha, hb]
  have hu : gain G c i l = modularity G (update c i l) - modularity G c := by
    rw [gain]
  rw [hu, modularity_eq_pull G (update c i l) i, modularity_eq_pull G c i, hrest, update_self, hp]
  ring

/-- The gain of moving an isolated node `i` into a community `C`, Eq. (2) (`eq:2`):
`ΔQ = [(Σ_in + 2 k_{i,in})/2m - ((Σ_tot + k_i)/2m)²] - [Σ_in/2m - (Σ_tot/2m)² - (k_i/2m)²]`. -/
theorem equation2 (c : V → ι) (i : V) (l : ι) (isolated : ∀ j, j ≠ i → c j ≠ c i) (hl : l ≠ c i) :
    gain G c i l =
      ((inWeight G c l + 2 * linkWeight G c i l) / (2 * G.totalWeight)
          - ((totWeight G c l + G.degree i) / (2 * G.totalWeight)) ^ 2)
        - (inWeight G c l / (2 * G.totalWeight) - (totWeight G c l / (2 * G.totalWeight)) ^ 2
          - (G.degree i / (2 * G.totalWeight)) ^ 2) := by
  classical
  have h0 : pull G c i (c i) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : j = i
    · simp [hj]
    · simp [isolated j hj]
  have h1 : pull G c i l
      = linkWeight G c i l - G.degree i * totWeight G c l / (2 * G.totalWeight) := by
    rw [pull, linkWeight, totWeight, mul_sum, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · simp [hj, hl.symm]
    · by_cases hc : c j = l <;> simp [hj, hc, excess]
  rw [gain_eq_pull, h0, h1]
  ring

@[simp]
theorem gain_self (c : V → ι) (i : V) : gain G c i (c i) = 0 := by
  rw [gain_eq_pull, sub_self, mul_zero]

/-- A move is a removal followed by an insertion (`claim:removal`): the gain of moving `i` to `l'`
is the change when `i` is removed to the community `l`, plus the gain of moving it from `l` to
`l'`. -/
theorem gain_eq_removal_add_insertion [DecidableEq V] (c : V → ι) (i : V) (l l' : ι) :
    gain G c i l' = gain G c i l + gain G (update c i l) i l' := by
  have h : ∀ (d : V → ι) (x : ι), gain G d i x = modularity G (update d i x) - modularity G d := by
    intro d x; rw [gain]; congr!
  rw [h, h, h, update_idem]; ring

/-- The change of modularity when `i` is removed from its community (`claim:removal`), `l` being the
label of an empty community: the expression of Eq. (2), with the opposite sign, for the community
of `i` without `i`. -/
theorem removal_gain [DecidableEq V] (c : V → ι) (i : V) (l : ι) (hl : ∀ j, c j ≠ l) :
    gain G c i l =
      (inWeight G (update c i l) (c i) / (2 * G.totalWeight)
          - (totWeight G (update c i l) (c i) / (2 * G.totalWeight)) ^ 2
          - (G.degree i / (2 * G.totalWeight)) ^ 2)
        - ((inWeight G (update c i l) (c i) + 2 * linkWeight G (update c i l) i (c i))
              / (2 * G.totalWeight)
          - ((totWeight G (update c i l) (c i) + G.degree i) / (2 * G.totalWeight)) ^ 2) := by
  have h1 := gain_eq_removal_add_insertion G c i l (c i)
  have h2 := equation2 G (update c i l) i (c i)
    (fun j hj => by simpa [update_of_ne hj] using hl j) (by simpa using hl i)
  rw [gain_self] at h1
  linarith

/-- The modularity as a sum over the communities: `Q = ∑_C [Σ_in/2m - (Σ_tot/2m)²]`. -/
theorem modularity_eq_sum [Fintype ι] (c : V → ι) : modularity G c =
    ∑ l, (inWeight G c l / (2 * G.totalWeight) - (totWeight G c l / (2 * G.totalWeight)) ^ 2) := by
  classical
  have key : ∀ f : V → V → ℝ, ∑ l, ∑ a, ∑ b, (if c a = l ∧ c b = l then f a b else 0)
      = ∑ a, ∑ b, f a b * if c a = c b then 1 else 0 := by
    intro f
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_eq_single (c a) (fun l _ hl => by simp [hl.symm]) (by simp)]
    by_cases h : c a = c b
    · simp [h]
    · simp [h, Ne.symm h]
  have h1 : ∀ l, inWeight G c l / (2 * G.totalWeight) - (totWeight G c l / (2 * G.totalWeight)) ^ 2
      = 1 / (2 * G.totalWeight) * ∑ a, ∑ b, if c a = l ∧ c b = l then
          G.weight a b - G.degree a * G.degree b / (2 * G.totalWeight) else 0 := by
    intro l
    have h2 : totWeight G c l ^ 2
        = ∑ a, ∑ b, if c a = l ∧ c b = l then G.degree a * G.degree b else 0 := by
      rw [totWeight, sq, sum_mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      by_cases ha : c a = l <;> by_cases hb : c b = l <;> simp [ha, hb]
    have h3 : ∑ a, ∑ b, (if c a = l ∧ c b = l then
          G.weight a b - G.degree a * G.degree b / (2 * G.totalWeight) else 0)
        = inWeight G c l - totWeight G c l ^ 2 / (2 * G.totalWeight) := by
      rw [h2, inWeight, sum_div, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_div, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ => by split_ifs <;> simp
    rw [h3]; ring
  simp only [h1, ← mul_sum]
  rw [key, modularity]

/-- The modularity lies between `-1` and `1` (`claim:range`): the fraction of the weight inside the
communities and its expected value both lie between `0` and `1`. -/
theorem modularity_mem_Icc (c : V → ι) : modularity G c ∈ Set.Icc (-1 : ℝ) 1 := by
  classical
  have hm := G.totalWeight_nonneg
  rcases hm.eq_or_lt with h0 | hpos
  · simp [modularity, ← h0]
  have h2m : 0 < 2 * G.totalWeight := by linarith
  set a := ∑ i, ∑ j, G.weight i j * (if c i = c j then (1 : ℝ) else 0) with ha
  set b := ∑ i, ∑ j, G.degree i * G.degree j * (if c i = c j then (1 : ℝ) else 0) with hb
  have hQ : modularity G c = a / (2 * G.totalWeight) - b / (2 * G.totalWeight) ^ 2 := by
    rw [modularity, ha, hb]
    simp only [sub_mul, sum_sub_distrib, div_mul_eq_mul_div, ← sum_div]
    field_simp
  have ha0 : 0 ≤ a := sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (G.nonneg i j) (by split_ifs <;> norm_num)
  have ha1 : a ≤ 2 * G.totalWeight := by
    rw [G.two_mul_totalWeight]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    exact mul_le_of_le_one_right (G.nonneg i j) (by split_ifs <;> norm_num)
  have hb0 : 0 ≤ b := sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (G.degree_nonneg i) (G.degree_nonneg j)) (by split_ifs <;> norm_num)
  have hb1 : b ≤ (2 * G.totalWeight) ^ 2 := by
    rw [G.two_mul_totalWeight, sq, sum_mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    exact mul_le_of_le_one_right (mul_nonneg (G.degree_nonneg i) (G.degree_nonneg j))
      (by split_ifs <;> norm_num)
  have h1 : 0 ≤ a / (2 * G.totalWeight) := by positivity
  have h2 : a / (2 * G.totalWeight) ≤ 1 := (div_le_one h2m).2 ha1
  have h3 : 0 ≤ b / (2 * G.totalWeight) ^ 2 := by positivity
  have h4 : b / (2 * G.totalWeight) ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hb1
  rw [hQ, Set.mem_Icc]
  constructor <;> linarith

end Louvain
