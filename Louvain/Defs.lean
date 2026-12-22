module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Setoid.Basic

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Louvain/Challenge.lean`.

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `NetworkScience` or from any other repository of the collection. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

namespace Louvain

open Finset

/-- A weighted network on the nodes `V`: `weight i j` is `A_ij`, the weight of the link between `i`
and `j`. A self-loop on `i` enters `A_ii` twice, once for each of its ends, so that the sum of the
row of `i` is the weight of the link ends attached to `i`. -/
@[ext]
structure Network (V : Type*) where
  /-- The weight `A_ij` of the link between `i` and `j`. -/
  weight : V → V → ℝ
  symm : ∀ i j, weight i j = weight j i
  nonneg : ∀ i j, 0 ≤ weight i j

section Modularity

variable {V ι : Type*} [Fintype V]

/-- `k_i = ∑_j A_ij`, the sum of the weights of the links attached to `i`. -/
def Network.degree (G : Network V) (i : V) : ℝ := ∑ j, G.weight i j

/-- `m = ½ ∑_ij A_ij`, the sum of the weights of all the links. -/
noncomputable def Network.totalWeight (G : Network V) : ℝ := 1 / 2 * ∑ i, ∑ j, G.weight i j

open scoped Classical in
/-- The modularity of the partition that puts each node `i` in the community `c i`, Eq. (1):
`Q = 1/(2m) ∑_ij [A_ij - k_i k_j / (2m)] δ(c_i, c_j)`. It is `0` on a network with no link. -/
noncomputable def modularity (G : Network V) (c : V → ι) : ℝ :=
  1 / (2 * G.totalWeight) * ∑ i, ∑ j,
    (G.weight i j - G.degree i * G.degree j / (2 * G.totalWeight)) * if c i = c j then 1 else 0

/-- `Σ_in`: the sum of the weights `A_ab` over the ordered pairs of nodes of the community `l`. Each
link inside the community counts twice, once from each end, as in the self-loops of Figure 1. In
Eq. (2) `Σ_in` cancels, so that the equation also holds when each link counts once. -/
noncomputable def inWeight (G : Network V) (c : V → ι) (l : ι) : ℝ := by
  classical exact ∑ a, ∑ b, if c a = l ∧ c b = l then G.weight a b else 0

/-- `Σ_tot`: the sum of the weights of the links attached to the nodes of the community `l`. -/
noncomputable def totWeight (G : Network V) (c : V → ι) (l : ι) : ℝ := by
  classical exact ∑ a, if c a = l then G.degree a else 0

/-- `k_{i,in}`: the sum of the weights of the links from `i` to the nodes of the community `l`. -/
noncomputable def linkWeight (G : Network V) (c : V → ι) (i : V) (l : ι) : ℝ := by
  classical exact ∑ b, if c b = l then G.weight i b else 0

open scoped Classical in
/-- The gain of modularity when the node `i` is removed from its community and placed in the
community `l`, the other nodes staying where they are. -/
noncomputable def gain (G : Network V) (c : V → ι) (i : V) (l : ι) : ℝ :=
  modularity G (Function.update c i l) - modularity G c

/-- The neighbours of `i`: the other nodes that a link joins to `i`. -/
def Network.Neighbour (G : Network V) (i j : V) : Prop := j ≠ i ∧ 0 < G.weight i j

open scoped Classical in
/-- One step of the first phase: the node `i` is considered. It is placed in the community of a
neighbour for which the gain is maximum if this gain is positive, whichever the breaking rule
chooses in case of a tie; if no gain is positive, it stays in its community. -/
inductive Consider (G : Network V) (c : V → ι) (i : V) : (V → ι) → Prop
  | move (j : V) (neighbour : G.Neighbour i j) (pos : 0 < gain G c i (c j))
      (max : ∀ j', G.Neighbour i j' → gain G c i (c j') ≤ gain G c i (c j)) :
      Consider G c i (Function.update c i (c j))
  | stay (nonpos : ∀ j, G.Neighbour i j → gain G c i (c j) ≤ 0) : Consider G c i c

/-- The nodes of a list are considered one after the other, from the partition `c` to `c'`. -/
inductive Run (G : Network V) : List V → (V → ι) → (V → ι) → Prop
  | nil (c : V → ι) : Run G [] c c
  | cons {i : V} {l : List V} {c c' c'' : V → ι} (head : Consider G c i c')
      (tail : Run G l c' c'') : Run G (i :: l) c c''

/-- No move of a node to the community of a neighbour improves the modularity. -/
def IsLocalMax (G : Network V) (c : V → ι) : Prop :=
  ∀ i j, G.Neighbour i j → gain G c i (c j) ≤ 0

/-- An order of the nodes: a list of all of them, each once. -/
def IsOrder (σ : List V) : Prop := σ.Nodup ∧ ∀ i, i ∈ σ

/-- `c` is a result of the first phase: each node starts in a community of its own, all the nodes
are considered in the order `σ`, again and again, and the phase stops when no move improves the
modularity. -/
def FirstPhase (G : Network V) (σ : List V) (c : V → V) : Prop :=
  ∃ sweeps : ℕ, Run G (List.replicate sweeps σ).flatten id c ∧ IsLocalMax G c

end Modularity

section Passes

variable {V : Type*} [Fintype V]

open scoped Classical in
/-- The second phase: the network whose nodes are the communities of the partition `P`. The weight
between two communities is the sum of the weights of the links between their nodes, and the links
inside a community become its self-loop, which counts each of them twice, once from each end. -/
noncomputable def aggregate (G : Network V) (P : Setoid V) : Network (Quotient P) where
  weight C D :=
    ∑ i, ∑ j, if (⟦i⟧ : Quotient P) = C ∧ (⟦j⟧ : Quotient P) = D then G.weight i j else 0
  symm C D := sum_comm.trans <| sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    ite_congr (propext and_comm) (fun _ => G.symm j i) fun _ => rfl
  nonneg C D := sum_nonneg fun i _ => sum_nonneg fun j _ => by
    by_cases h : (⟦i⟧ : Quotient P) = C ∧ (⟦j⟧ : Quotient P) = D
    · exact (G.nonneg i j).trans_eq (ite_eq_left h).symm
    · exact (ite_eq_right h).ge

open scoped Classical in
/-- One pass, from the partition `P` of the original network to `P'`: the first phase on the network
of the communities of `P`, considered in the order `σ`, and `P'` puts together the nodes whose
communities the first phase puts together. -/
def PassInOrder (G : Network V) (P : Setoid V) (σ : List (Quotient P)) (P' : Setoid V) : Prop :=
  ∃ c : Quotient P → Quotient P, FirstPhase (aggregate G P) σ c ∧ P' = Setoid.ker fun i => c ⟦i⟧

/-- One pass, the communities being considered in some order. -/
def Pass (G : Network V) (P P' : Setoid V) : Prop :=
  ∃ σ : List (Quotient P), IsOrder σ ∧ PassInOrder G P σ P'

/-- The hierarchy of the algorithm: at the bottom level each node is a community of its own, and
each level comes from the one before by a pass. -/
def IsHierarchy (G : Network V) (P : ℕ → Setoid V) : Prop :=
  P 0 = ⊥ ∧ ∀ k, Pass G (P k) (P (k + 1))

/-- `P` is an output of the algorithm: the passes are iterated from the partition into single nodes
until one of them, at `P`, changes nothing. -/
def IsOutput (G : Network V) (P : Setoid V) : Prop :=
  ∃ H : ℕ → Setoid V, IsHierarchy G H ∧ ∃ k, H k = P ∧ H (k + 1) = P

/-- The number of communities of a partition. -/
noncomputable def numCommunities (P : Setoid V) : ℕ := Nat.card (Quotient P)

end Passes

section Ring

variable {V : Type*}

open scoped Classical in
/-- A simple graph as a network whose links all have weight `1`. -/
noncomputable def ofSimpleGraph (G : SimpleGraph V) : Network V where
  weight i j := if G.Adj i j then 1 else 0
  symm i j := ite_congr (propext (G.adj_comm i j)) (fun _ => rfl) fun _ => rfl
  nonneg i j := by
    by_cases h : G.Adj i j
    · exact zero_le_one.trans_eq (ite_eq_left h).symm
    · exact (ite_eq_right h).ge

/-- A ring of `n` cliques of `m` nodes: `q v` is the clique of the node `v`, exactly one link joins
each clique to the next one, and there is no other link between cliques. Which nodes the links
between cliques are attached to is left free. -/
structure IsRingOfCliques (G : SimpleGraph V) (n m : ℕ) (q : V → ZMod n) : Prop where
  card : ∀ a, Nat.card {v // q v = a} = m
  clique : ∀ u v, q u = q v → u ≠ v → G.Adj u v
  link : ∀ a, ∃! e : V × V, q e.1 = a ∧ q e.2 = a + 1 ∧ G.Adj e.1 e.2
  noLink : ∀ u v, G.Adj u v → q u = q v ∨ q v = q u + 1 ∨ q u = q v + 1

/-- The cliques of a ring of `30` cliques are combined into groups of two consecutive ones, from the
clique `s` on. -/
def IsPairing (q : V → ZMod 30) (P : Setoid V) : Prop :=
  ∃ s : ZMod 30, ∀ u v, P u v ↔ (q u - s).val / 2 = (q v - s).val / 2

end Ring

section Examples

/-- The simple graph on the nodes `0, …, n - 1` whose links are the pairs of a list. -/
def graphOfLinks (n : ℕ) (links : List (ℕ × ℕ)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => (i.val, j.val) ∈ links

/-- The network of Figure 1. -/
def figureGraph : SimpleGraph (Fin 16) := graphOfLinks 16
  [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 7), (2, 4), (2, 5), (2, 6), (3, 7), (4, 10),
   (5, 7), (5, 11), (6, 7), (6, 11), (8, 9), (8, 10), (8, 11), (8, 14), (8, 15), (9, 12), (9, 14),
   (10, 11), (10, 12), (10, 13), (10, 14), (11, 13)]

/-- The communities after the first pass in Figure 1: green `0`, blue `1`, red `2` and light
blue `3`. -/
def figureFirst : Fin 16 → Fin 4 := ![0, 0, 0, 1, 0, 0, 1, 1, 2, 2, 2, 3, 2, 3, 2, 2]

/-- The communities after the second pass in Figure 1: green `0` and light blue `1`. -/
def figureSecond : Fin 16 → Fin 2 := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]

/-- The links of the network of Zachary's Karate Club (W. W. Zachary, Journal of Anthropological
Research 33, 1977), its `34` nodes being numbered from `0` in Zachary's order. -/
def karateLinks : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (0, 11), (0, 12),
   (0, 13), (0, 17), (0, 19), (0, 21), (0, 31), (1, 2), (1, 3), (1, 7), (1, 13), (1, 17), (1, 19),
   (1, 21), (1, 30), (2, 3), (2, 7), (2, 8), (2, 9), (2, 13), (2, 27), (2, 28), (2, 32), (3, 7),
   (3, 12), (3, 13), (4, 6), (4, 10), (5, 6), (5, 10), (5, 16), (6, 16), (8, 30), (8, 32), (8, 33),
   (9, 33), (13, 33), (14, 32), (14, 33), (15, 32), (15, 33), (18, 32), (18, 33), (19, 33),
   (20, 32), (20, 33), (22, 32), (22, 33), (23, 25), (23, 27), (23, 29), (23, 32), (23, 33),
   (24, 25), (24, 27), (24, 31), (25, 31), (26, 29), (26, 33), (27, 33), (28, 31), (28, 33),
   (29, 32), (29, 33), (30, 32), (30, 33), (31, 32), (31, 33), (32, 33)]

/-- The network of the Karate Club. -/
def karateGraph : SimpleGraph (Fin 34) := graphOfLinks 34 karateLinks

end Examples

end Louvain

-- END SHARED DEFINITIONS
