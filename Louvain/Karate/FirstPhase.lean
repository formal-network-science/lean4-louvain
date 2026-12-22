module

public import Louvain.Karate.Weights

/-! # The first pass on the Karate Club -/

@[expose] public section

open Finset Function

namespace Louvain

open Compute

/-- The communities of the first pass, numbered from `0` in the order of their labels. -/
def karateFirst : Fin 34 → Fin 6 :=
  ![3, 3, 1, 1, 0, 2, 2, 1, 5, 1, 0, 3, 1, 1, 5, 5, 2, 3, 5, 3, 5, 3, 5, 4, 4, 4, 5, 4, 4, 5, 5, 4,
    5, 5]

/-- Four sweeps from single nodes, in the order of the nodes, for every breaking rule. -/
theorem karate_states : ∀ L ∈ states karateBit karateDegree 156
      (List.replicate 4 (List.finRange 34)).flatten [List.range 34],
    isMax karateBit karateDegree 156 L = true ∧
      ∀ i j, label L i = label L j ↔ karateFirst i = karateFirst j := by
  decide +kernel

/-- The first pass on the network of the club, in the order of the nodes. -/
theorem karate_firstPass {P : Setoid (Fin 34)} :
    PassInOrder (natNetwork karateBit karateBit_comm) ⊥ ((List.finRange 34).map (Quotient.mk ⊥)) P ↔
      P = Setoid.ker karateFirst :=
  passInOrder_bot_iff karateDegree_eq (by decide +kernel) (by norm_num) List.mem_finRange 4
    karate_states

end Louvain
