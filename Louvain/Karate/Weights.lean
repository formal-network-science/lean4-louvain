module

public import Louvain.Links

/-! # The weights of the Karate Club

The weights as binary digits, with which the kernel computes the passes. -/

@[expose] public section

open Finset Function

namespace Louvain

open Compute

/-- The links of each node, as binary digits. -/
def karateDigits : Fin 34 → ℕ :=
  ![2150252030, 1076502669, 4697629579, 12423, 1089, 66625, 65585, 15, 13958643717, 8589934596, 49,
    1, 9, 8589934607, 12884901888, 12884901888, 96, 3, 12884901888, 8589934595, 12884901888, 3,
    12884901888, 13589544960, 2315255808, 2172649472, 9126805504, 8615100420, 10737418244,
    12960399360, 12884902146, 13203668993, 12361974020, 8537301760]

/-- The weights of the network of the club. -/
def karateBit : Fin 34 → Fin 34 → ℕ := bitWeight karateDigits

theorem karateBit_comm : ∀ i j, karateBit i j = karateBit j i := by decide +kernel

/-- The degrees of the nodes. -/
def karateDegree : Fin 34 → ℕ :=
  ![16, 9, 10, 6, 3, 4, 4, 4, 5, 2, 3, 1, 2, 5, 2, 2, 2, 2, 2, 3, 2, 2, 2, 5, 3, 3, 2, 4, 3, 4, 4,
    6, 12, 17]

theorem karateDegree_eq : ∀ i, karateDegree i = ∑ j, karateBit i j := by decide +kernel

end Louvain
