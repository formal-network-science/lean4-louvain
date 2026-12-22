module

public import Louvain.Karate.Weights

/-! # The first pass on the Karate Club -/

@[expose] public section

open Finset Function

namespace Louvain

open Compute

/-- The labels at the end of the first phase, on the network of the club. -/
def karateLabels : List ℕ :=
  [21, 21, 12, 12, 10, 16, 16, 12, 32, 12, 10, 21, 12, 12, 32, 32, 16, 21, 32, 21, 32, 21, 32, 25,
    25, 25, 32, 25, 25, 32, 32, 25, 32, 32]

/-- The first phase on the network of the club, in the order of the nodes: four sweeps, and the
labels `karateLabels`. -/
theorem firstPhase_karate : FirstPhase (natNetwork karateBit karateBit_comm) (List.finRange 34)
    ![21, 21, 12, 12, 10, 16, 16, 12, 32, 12, 10, 21, 12, 12, 32, 32, 16, 21, 32, 21, 32, 21, 32,
      25, 25, 25, 32, 25, 25, 32, 32, 25, 32, 32] :=
  firstPhase_of_mem_runs (k := karateDegree) (M := 156) (L := karateLabels) karateDegree_eq
    (by decide +kernel) (by norm_num) 4 (mem_runs_of_runLast _ _ _ (by decide +kernel)) rfl
    (by decide +kernel) (by decide +kernel)

end Louvain
