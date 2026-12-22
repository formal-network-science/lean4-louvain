module

public import Louvain.Compute

/-! # Graphs given by the list of their links

The weights of such a graph as binary digits, with which the kernel computes the passes. -/

@[expose] public section

open Function

namespace Louvain

variable {n : ℕ}

/-- The weights `0` and `1` read from the binary digits of a number for each node: the digit `j` of
the number of `i` is the weight of the link between `i` and `j`. -/
def bitWeight (d : Fin n → ℕ) (i j : Fin n) : ℕ := d i / 2 ^ j.val % 2

/-- A graph given by the list of its links is the network of the binary digits that encode it. -/
theorem ofSimpleGraph_graphOfLinks {links : List (ℕ × ℕ)} {d : Fin n → ℕ}
    (hd : ∀ i j, bitWeight d i j = bitWeight d j i)
    (h : ∀ i j : Fin n, bitWeight d i j
      = if i ≠ j ∧ ((i.val, j.val) ∈ links ∨ (j.val, i.val) ∈ links) then 1 else 0) :
    ofSimpleGraph (graphOfLinks n links) = natNetwork (bitWeight d) hd := by
  classical
  refine Network.ext (funext fun i => funext fun j => ?_)
  change (if (graphOfLinks n links).Adj i j then (1 : ℝ) else 0) = ((bitWeight d i j : ℕ) : ℝ)
  rw [h]
  simp only [graphOfLinks, SimpleGraph.fromRel_adj]
  split_ifs <;> simp

end Louvain
