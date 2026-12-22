module

public import Louvain.Compute
public import Mathlib.Tactic.NormNum

/-! # Local maxima on networks with self-loops

The networks of communities have self-loops. On such a network a node can be left in a community
that it would gain to leave: the first phase only considers the communities of its neighbours, and
none of them may be better, while a community of its own is. -/

@[expose] public section

open Finset Function

namespace Louvain

open Compute

/-- The weights of a network of three nodes: a link of weight `2` from `0` to `2` and from `1` to
`2`, and a self-loop of weight `1` on `0`, which counts twice. -/
def loopWeight : Fin 3 → Fin 3 → ℕ := ![![2, 0, 2], ![0, 0, 2], ![2, 2, 0]]

theorem loopWeight_comm : ∀ i j, loopWeight i j = loopWeight j i := by decide

/-- The network of the weights `loopWeight`. -/
def loopNetwork : Network (Fin 3) := natNetwork loopWeight loopWeight_comm

/-- The first phase puts the three nodes together. -/
theorem firstPhase_loopNetwork : FirstPhase loopNetwork [0, 1, 2] fun _ => 2 :=
  firstPhase_of_mem_runs (k := ![4, 2, 4]) (M := 10) (by decide) (by decide) (by decide)
    (L := [2, 2, 2]) 1 (by decide +kernel) rfl (by decide +kernel) (by decide)

/-- An individual move can improve the modularity at the end of the first phase, on a network with
self-loops (`claim:phase1`): the first phase puts the three nodes of `loopNetwork` together, and the
modularity grows by `2/25` when the node `0` is put in a community of its own. -/
theorem exists_firstPhase_gain_pos :
    FirstPhase loopNetwork [0, 1, 2] (fun _ => 2) ∧
      gain loopNetwork (fun _ : Fin 3 => (2 : Fin 3)) 0 0 = 2 / 25 := by
  refine ⟨firstPhase_loopNetwork, ?_⟩
  have hdeg : ∀ i, loopNetwork.degree i = (![4, 2, 4] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> simp [Network.degree, loopNetwork, natNetwork, loopWeight, Fin.sum_univ_three]
      <;> norm_num
  have hm : loopNetwork.totalWeight = 5 := by
    have := loopNetwork.two_mul_totalWeight
    simp [hdeg, Fin.sum_univ_three] at this
    linarith
  rw [gain_eq_pull]
  simp only [pull, excess, hdeg, hm, Fin.sum_univ_three]
  simp [loopNetwork, natNetwork, loopWeight]
  norm_num

end Louvain
