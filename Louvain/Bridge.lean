module

public import Louvain.Defs
public import NetworkScience.Multigraph.Basic
public import Mathlib.Tactic.Ring

/-! # The networks of the collection

The multigraphs of the root library, and simple graphs, as weighted networks: the matrix `A`, the
degrees `k_i` and the sum `m` of the weights of the links are those of the library. -/

@[expose] public section

open Finset

namespace Louvain

variable {V : Type*} [DecidableEq V]

/-- A multigraph as a network, each link having weight `1`. Its matrix counts a self-loop twice, as
the matrix `A` of the paper does for the self-loops of the second phase. -/
def ofMultigraph (G : NetworkScience.Multigraph V) : Network V where
  weight i j := G.adj i j
  symm i j := by rw [G.adj_comm]
  nonneg i j := Nat.cast_nonneg _

theorem degree_ofMultigraph [Fintype V] (G : NetworkScience.Multigraph V) (i : V) :
    (ofMultigraph G).degree i = G.degree i := by
  simp [Network.degree, ofMultigraph, NetworkScience.Multigraph.degree]

theorem totalWeight_ofMultigraph [Fintype V] (G : NetworkScience.Multigraph V) :
    (ofMultigraph G).totalWeight = G.numEdges := by
  have h : ∑ i, ∑ j, (ofMultigraph G).weight i j = ((∑ i, G.degree i : ℕ) : ℝ) := by
    push_cast
    exact sum_congr rfl fun i _ => degree_ofMultigraph G i
  rw [Network.totalWeight, h, G.sum_degree]
  push_cast
  ring

/-- A simple graph is the same network, taken directly or as a multigraph. -/
theorem ofMultigraph_ofSimpleGraph (H : SimpleGraph V) [DecidableRel H.Adj] :
    ofMultigraph (NetworkScience.Multigraph.ofSimpleGraph H) = ofSimpleGraph H := by
  refine Network.ext (funext fun i => funext fun j => ?_)
  simp only [ofMultigraph, ofSimpleGraph, NetworkScience.Multigraph.adj_ofSimpleGraph]
  by_cases h : H.Adj i j <;> simp [h]

end Louvain
