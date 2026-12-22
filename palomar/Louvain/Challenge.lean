module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Setoid.Basic

/-! # Blondel, Guillaume, Lambiotte, Lefebvre 2008: the statements of record

V. D. Blondel, J.-L. Guillaume, R. Lambiotte, E. Lefebvre, *Fast unfolding of communities in large
networks*, J. Stat. Mech. (2008) P10008, <https://doi.org/10.1088/1742-5468/2008/10/P10008>: the
Louvain method.

## Conventions

- A network has finitely many nodes and a symmetric matrix `A` of nonnegative real weights. A
  self-loop enters `A_ii` twice, once for each end, so that `k_i = ∑_j A_ij` holds after the second
  phase, where the links inside a community become its self-loop. In `Σ_in` each link inside the
  community counts twice as well.
- A partition is a labelling `c` of the nodes, or an equivalence relation. Division by zero is zero:
  a network without links has modularity `0`.
- The algorithm is a relation, since the paper leaves two choices free: the breaking rule for ties,
  any of whose choices `Consider` allows, and the order of the nodes, a list `σ`. A theorem about
  every `FirstPhase`, `Pass` or `IsOutput` holds for all choices.
- The first phase considers all the nodes in the same order again and again. It stops when no move
  to the community of a neighbour improves the modularity.
- A level of the hierarchy is a partition of the original nodes: the level `0` has one community per
  node, and a pass runs the first phase on the network of the communities.

## The statements

- Section 1: the modularity lies between `-1` and `1`.
- Section 2: Eq. (2) and its analogue for a removal; the first phase stops, at a local maximum; the
  second phase keeps the modularity; each pass that changes something decreases the number of
  communities and increases the modularity; the passes stop, at a partition that no merging of two
  communities improves.
- The ring of `30` cliques of `5` nodes: the first pass finds the cliques; the second pass finds the
  global maximum, groups of two cliques, when it follows the ring. The paper states this without an
  order; in another order it can miss the maximum (`ring_output_lt`).
- The paper's "no individual move can improve the modularity" is about moves to a neighbouring
  community, as its Section 4 says, and `FirstPhase` ends with it. On networks without self-loops it
  holds for all moves (`firstPhase_gain_nonpos`); after the first pass, where nodes have self-loops,
  putting a node in a community of its own can improve the modularity (`exists_pass_isolate_lt`).
- The output depends on the order of the nodes (`output_depends_on_order`). Figure 1 is what the
  passes give on its network when the first one takes the nodes in the order of their numbers
  (`figure1`).
- Section 3: the passes on Zachary's Karate Club, with `6` and `4` communities, and the modularity
  `0.42` of Table 1. The network has the usual `78` links; Table 1 counts `77`. -/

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

namespace LouvainChallenge

open Finset Function Louvain

/-- The modularity of a partition lies between `-1` and `1` (Section 1). -/
theorem modularity_mem_Icc {V ι : Type*} [Fintype V] (G : Network V) (c : V → ι) :
    modularity G c ∈ Set.Icc (-1 : ℝ) 1 := sorry

/-- **Equation (2)**: the gain of modularity when an isolated node `i` moves into a community `l`,
`ΔQ = [(Σ_in + 2 k_{i,in})/2m - ((Σ_tot + k_i)/2m)²] - [Σ_in/2m - (Σ_tot/2m)² - (k_i/2m)²]`. -/
theorem equation2 {V ι : Type*} [Fintype V] (G : Network V) (c : V → ι) (i : V) (l : ι)
    (isolated : ∀ j, j ≠ i → c j ≠ c i) (hl : l ≠ c i) :
    gain G c i l =
      ((inWeight G c l + 2 * linkWeight G c i l) / (2 * G.totalWeight)
          - ((totWeight G c l + G.degree i) / (2 * G.totalWeight)) ^ 2)
        - (inWeight G c l / (2 * G.totalWeight) - (totWeight G c l / (2 * G.totalWeight)) ^ 2
          - (G.degree i / (2 * G.totalWeight)) ^ 2) := sorry

/-- The similar expression for a removal: the change of modularity when `i` is removed from its
community, `l` being the label of an empty community. The sums are those of the community of `i`
without `i`. -/
theorem removal_gain {V ι : Type*} [Fintype V] [DecidableEq V] (G : Network V) (c : V → ι) (i : V)
    (l : ι) (hl : ∀ j, c j ≠ l) :
    gain G c i l =
      (inWeight G (update c i l) (c i) / (2 * G.totalWeight)
          - (totWeight G (update c i l) (c i) / (2 * G.totalWeight)) ^ 2
          - (G.degree i / (2 * G.totalWeight)) ^ 2)
        - ((inWeight G (update c i l) (c i) + 2 * linkWeight G (update c i l) i (c i))
              / (2 * G.totalWeight)
          - ((totWeight G (update c i l) (c i) + G.degree i) / (2 * G.totalWeight)) ^ 2) := sorry

/-- The gain of a move is the change when `i` is removed, to the community `l`, plus the gain of
moving it from there into the community `l'`. -/
theorem gain_eq_removal_add_insertion {V ι : Type*} [Fintype V] [DecidableEq V] (G : Network V)
    (c : V → ι) (i : V) (l l' : ι) :
    gain G c i l' = gain G c i l + gain G (update c i l) i l' := sorry

/-- The first phase stops, at a local maximum of the modularity: for every order of the nodes there
is a number of sweeps after which no move improves the modularity, whichever breaking rule is
used. -/
theorem firstPhase_stops {V : Type*} [Fintype V] (G : Network V) {σ : List V} (hσ : IsOrder σ) :
    ∃ T, ∀ t ≥ T, ∀ c, Run G (List.replicate t σ).flatten id c → IsLocalMax G c := sorry

/-- The first phase has a result for every order of the nodes. -/
theorem exists_firstPhase {V : Type*} [Fintype V] (G : Network V) {σ : List V} (hσ : IsOrder σ) :
    ∃ c, FirstPhase G σ c := sorry

/-- On a network without self-loops, no individual move at all improves the modularity at the end of
the first phase, be it to a neighbouring community, to another one or to a community of its own. -/
theorem firstPhase_gain_nonpos {V : Type*} [Fintype V] {G : Network V} {σ : List V} {c : V → V}
    (h : FirstPhase G σ c) (loopless : ∀ i, G.weight i i = 0) (i l : V) : gain G c i l ≤ 0 := sorry

open scoped Classical in
/-- An individual move can improve the modularity at the end of the first phase of a later pass,
where the nodes have self-loops: on a graph of seven nodes, the second pass puts all the communities
of the first pass together, and nothing changes after it, but the modularity grows when one of these
communities is put on its own again. -/
theorem exists_pass_isolate_lt : ∃ (G : SimpleGraph (Fin 7)) (P₁ P₂ : Setoid (Fin 7)) (i : Fin 7),
    Pass (ofSimpleGraph G) ⊥ P₁ ∧ Pass (ofSimpleGraph G) P₁ P₂ ∧ IsOutput (ofSimpleGraph G) P₂ ∧
    modularity (ofSimpleGraph G) (Quotient.mk P₂) < modularity (ofSimpleGraph G)
      (fun v => if P₁ v i then none else some (⟦v⟧ : Quotient P₂)) := sorry

open scoped Classical in
/-- The second phase keeps the modularity: a partition `d` of the network of the communities of `P`
has the modularity of the partition that it induces on the original network. -/
theorem modularity_aggregate {V ι : Type*} [Fintype V] (G : Network V) (P : Setoid V)
    (d : Quotient P → ι) : modularity (aggregate G P) d = modularity G fun i => d ⟦i⟧ := sorry

/-- What a pass does: each community of `P'` is a union of communities of `P`, and either nothing
changes or there are fewer communities and the modularity is larger. -/
theorem pass_cases {V : Type*} [Fintype V] {G : Network V} {P P' : Setoid V} (h : Pass G P P') :
    P ≤ P' ∧ (P' = P ∨ (numCommunities P' < numCommunities P ∧
      modularity G (Quotient.mk P) < modularity G (Quotient.mk P'))) := sorry

/-- The passes stop: on a network of `N` nodes, nothing changes from the level `N - 1` of the
hierarchy on, whatever the orders and the breaking rules. -/
theorem hierarchy_stops {V : Type*} [Fintype V] {G : Network V} {H : ℕ → Setoid V}
    (hH : IsHierarchy G H) {k : ℕ} (hk : Fintype.card V ≤ k + 1) : H (k + 1) = H k := sorry

/-- The algorithm has an output on every network. -/
theorem exists_isOutput {V : Type*} [Fintype V] (G : Network V) : ∃ P, IsOutput G P := sorry

open scoped Classical in
/-- The maximum of the modularity that is attained when the passes stop is a local one: putting the
communities of `i` and `j` together does not improve the modularity of the output. -/
theorem output_merge_le {V : Type*} [Fintype V] {G : Network V} {P : Setoid V} (h : IsOutput G P)
    (i j : V) : modularity G (fun v => if P v i then (⟦j⟧ : Quotient P) else ⟦v⟧)
      ≤ modularity G (Quotient.mk P) := sorry

open scoped Classical in
/-- The intermediate partitions are local maxima at different scales: after a pass from `P` to `P'`,
moving the community of `P` that holds `i` to the community of `P'` that holds `j`, for a link
between `i` and `j`, does not improve the modularity. -/
theorem pass_isLocalMax {V : Type*} [Fintype V] {G : Network V} {P P' : Setoid V}
    (h : Pass G P P') {i j : V} (hij : ¬ P i j) (link : 0 < G.weight i j) :
    modularity G (fun v => if P v i then (⟦j⟧ : Quotient P') else ⟦v⟧)
      ≤ modularity G (Quotient.mk P') := sorry

/-- The output of the algorithm depends on the order in which the nodes are considered: on some
network, the first pass in the order `σ` leads to `P` and in the order `σ'` to `P'`, whatever the
breaking rule and the orders of the later passes, and the modularities differ. -/
theorem output_depends_on_order : ∃ (G : SimpleGraph (Fin 6)) (σ σ' : List (Fin 6))
    (P P' : Setoid (Fin 6)), IsOrder σ ∧ IsOrder σ' ∧
    (∀ H, IsHierarchy (ofSimpleGraph G) H →
      PassInOrder (ofSimpleGraph G) ⊥ (σ.map (Quotient.mk ⊥)) (H 1) → ∀ k ≥ 1, H k = P) ∧
    (∀ H, IsHierarchy (ofSimpleGraph G) H →
      PassInOrder (ofSimpleGraph G) ⊥ (σ'.map (Quotient.mk ⊥)) (H 1) → ∀ k ≥ 1, H k = P') ∧
    IsOutput (ofSimpleGraph G) P ∧ IsOutput (ofSimpleGraph G) P' ∧
    modularity (ofSimpleGraph G) (Quotient.mk P)
      < modularity (ofSimpleGraph G) (Quotient.mk P') := sorry

open scoped Classical in
/-- **Figure 1**: with the nodes in the order of their numbers, the first pass finds the
`4` communities of the figure for every breaking rule, and the weights between them are those of the
figure; the second pass finds its `2` communities for every order and breaking rule, with the
weights of the figure; and a third pass changes nothing. -/
theorem figure1 :
    (∀ P, PassInOrder (ofSimpleGraph figureGraph) ⊥ ((List.finRange 16).map (Quotient.mk ⊥)) P ↔
      P = Setoid.ker figureFirst) ∧
    (∀ i j, (aggregate (ofSimpleGraph figureGraph) (Setoid.ker figureFirst)).weight ⟦i⟧ ⟦j⟧
      = (![![14, 4, 1, 1], ![4, 4, 0, 1], ![1, 0, 16, 3], ![1, 1, 3, 2]] : Fin 4 → Fin 4 → ℕ)
        (figureFirst i) (figureFirst j)) ∧
    (∀ P, Pass (ofSimpleGraph figureGraph) (Setoid.ker figureFirst) P ↔
      P = Setoid.ker figureSecond) ∧
    (∀ i j, (aggregate (ofSimpleGraph figureGraph) (Setoid.ker figureSecond)).weight ⟦i⟧ ⟦j⟧
      = (![![26, 3], ![3, 24]] : Fin 2 → Fin 2 → ℕ) (figureSecond i) (figureSecond j)) ∧
    ∀ P, Pass (ofSimpleGraph figureGraph) (Setoid.ker figureSecond) P ↔
      P = Setoid.ker figureSecond := sorry

/-- There is a ring of `30` cliques of `5` nodes. -/
theorem exists_ringOfCliques :
    ∃ (G : SimpleGraph (ZMod 30 × Fin 5)), IsRingOfCliques G 30 5 Prod.fst := sorry

/-- The first pass on the ring of `30` cliques of `5` nodes finds the partition into the cliques,
for every order of the nodes and every breaking rule. -/
theorem ring_firstPass {V : Type*} [Fintype V] {G : SimpleGraph V} {q : V → ZMod 30}
    (h : IsRingOfCliques G 30 5 q) {P : Setoid V} (hP : Pass (ofSimpleGraph G) ⊥ P) :
    P = Setoid.ker q := sorry

/-- The global maximum of the modularity of the ring is `293/330`, and the partitions that reach it
are those that combine the cliques into groups of two consecutive ones. -/
theorem ring_globalMax {V : Type*} [Fintype V] {G : SimpleGraph V} {q : V → ZMod 30}
    (h : IsRingOfCliques G 30 5 q) (P : Setoid V) :
    modularity (ofSimpleGraph G) (Quotient.mk P) ≤ 293 / 330 ∧
      (modularity (ofSimpleGraph G) (Quotient.mk P) = 293 / 330 ↔ IsPairing q P) := sorry

/-- The second pass on the ring finds the global maximum, with groups of two cliques, for every
breaking rule, when it considers the cliques in the order of the ring, from any of them on: `v k` is
a node of the `k`-th clique after the clique `s`. -/
theorem ring_secondPass {V : Type*} [Fintype V] {G : SimpleGraph V} {q : V → ZMod 30}
    (h : IsRingOfCliques G 30 5 q) {s : ZMod 30} {v : ℕ → V} (hv : ∀ k < 30, q (v k) = s + k)
    {P : Setoid V}
    (hP : PassInOrder (ofSimpleGraph G) (Setoid.ker q) ((List.range 30).map fun k => ⟦v k⟧) P) :
    IsPairing q P := sorry

/-- The cliques are merged in a final partition: some output of the algorithm on the ring combines
them into groups of two. -/
theorem ring_output {V : Type*} [Fintype V] {G : SimpleGraph V} {q : V → ZMod 30}
    (h : IsRingOfCliques G 30 5 q) : ∃ P, IsPairing q P ∧ IsOutput (ofSimpleGraph G) P := sorry

/-- In some order of the cliques, with some breaking rule, the second pass on the ring misses the
global maximum, and the algorithm stops there. -/
theorem ring_output_lt {V : Type*} [Fintype V] {G : SimpleGraph V} {q : V → ZMod 30}
    (h : IsRingOfCliques G 30 5 q) :
    ∃ P, Pass (ofSimpleGraph G) (Setoid.ker q) P ∧ IsOutput (ofSimpleGraph G) P ∧
      modularity (ofSimpleGraph G) (Quotient.mk P) < 293 / 330 := sorry

/-- Zachary's Karate Club: with the nodes considered in their order, the first
pass finds `6` communities, for every breaking rule; the second one leaves `4`, for every order and
breaking rule; the third one changes nothing; and the modularity of this output is `0.42` to two
decimals. -/
theorem karate_passes : ∃ P₁ P₂ : Setoid (Fin 34),
    (∀ P, PassInOrder (ofSimpleGraph karateGraph) ⊥ ((List.finRange 34).map (Quotient.mk ⊥)) P ↔
      P = P₁) ∧ numCommunities P₁ = 6 ∧
    (∀ P, Pass (ofSimpleGraph karateGraph) P₁ P ↔ P = P₂) ∧ numCommunities P₂ = 4 ∧
    (∀ P, Pass (ofSimpleGraph karateGraph) P₂ P ↔ P = P₂) ∧
    IsOutput (ofSimpleGraph karateGraph) P₂ ∧
    |modularity (ofSimpleGraph karateGraph) (Quotient.mk P₂) - 0.42| < 0.005 := sorry

end LouvainChallenge
