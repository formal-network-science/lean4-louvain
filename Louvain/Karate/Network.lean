module

public import Louvain.Karate.Weights

/-! # The network of the Karate Club

The weights of `Louvain.Karate.Weights` are those of the graph of the club. -/

@[expose] public section

open Finset Function

namespace Louvain

open Compute

/-- The weights of the network: `1` for each link. -/
def karateWeight (i j : Fin 34) : ℕ :=
  if (i.val, j.val) ∈ karateLinks ∨ (j.val, i.val) ∈ karateLinks then 1 else 0

theorem karateWeight_eq_bit : ∀ i j, karateWeight i j = karateBit i j := by decide +kernel

theorem karateWeight_comm (i j : Fin 34) : karateWeight i j = karateWeight j i := by
  rw [karateWeight_eq_bit, karateWeight_eq_bit, karateBit_comm]

/-- The network of the Karate Club. -/
def karate : Network (Fin 34) := natNetwork karateWeight karateWeight_comm

theorem karate_eq : karate = natNetwork karateBit karateBit_comm :=
  Network.ext (funext fun i => funext fun j => congrArg Nat.cast (karateWeight_eq_bit i j))

theorem karateWeight_self : ∀ i, karateWeight i i = 0 := by decide +kernel

/-- The network with the weights `karateWeight` is the graph of the club. -/
theorem ofSimpleGraph_karateGraph : ofSimpleGraph karateGraph = karate := by
  classical
  refine Network.ext (funext fun i => funext fun j => ?_)
  change (if karateGraph.Adj i j then (1 : ℝ) else 0) = ((karateWeight i j : ℕ) : ℝ)
  by_cases hij : i = j
  · subst hij; rw [karateWeight_self]; simp
  · simp only [karateGraph, SimpleGraph.fromRel_adj, ne_eq, hij, not_false_eq_true, true_and,
      karateWeight]
    split_ifs <;> simp

end Louvain
