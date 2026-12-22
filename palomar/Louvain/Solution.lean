module

public import Louvain.Bridge
public import Louvain.Figure1
public import Louvain.Karate
public import Louvain.Order
public import Louvain.Ring.Output
public import Louvain.SelfLoops

/-! # Blondel, Guillaume, Lambiotte, Lefebvre 2008: the proofs of the statements of record

Restates each theorem of `Louvain.Challenge` word for word, in the namespace `LouvainChallenge`, and
proves it from the library. It is the entry point of the library. -/

@[expose] public section

namespace LouvainChallenge

open Finset Function Louvain

/-- The modularity of a partition lies between `-1` and `1` (Section 1). -/
theorem modularity_mem_Icc {V ι : Type*} [Fintype V] (G : Network V) (c : V → ι) :
    modularity G c ∈ Set.Icc (-1 : ℝ) 1 :=
  Louvain.modularity_mem_Icc G c

/-- **Equation (2)**: the gain of modularity when an isolated node `i` moves into a community `l`,
`ΔQ = [(Σ_in + 2 k_{i,in})/2m - ((Σ_tot + k_i)/2m)²] - [Σ_in/2m - (Σ_tot/2m)² - (k_i/2m)²]`. -/
theorem equation2 {V ι : Type*} [Fintype V] (G : Network V) (c : V → ι) (i : V) (l : ι)
    (isolated : ∀ j, j ≠ i → c j ≠ c i) (hl : l ≠ c i) :
    gain G c i l =
      ((inWeight G c l + 2 * linkWeight G c i l) / (2 * G.totalWeight)
          - ((totWeight G c l + G.degree i) / (2 * G.totalWeight)) ^ 2)
        - (inWeight G c l / (2 * G.totalWeight) - (totWeight G c l / (2 * G.totalWeight)) ^ 2
          - (G.degree i / (2 * G.totalWeight)) ^ 2) :=
  Louvain.equation2 G c i l isolated hl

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
          - ((totWeight G (update c i l) (c i) + G.degree i) / (2 * G.totalWeight)) ^ 2) :=
  Louvain.removal_gain G c i l hl

/-- The gain of a move is the change when `i` is removed, to the community `l`, plus the gain of
moving it from there into the community `l'`. -/
theorem gain_eq_removal_add_insertion {V ι : Type*} [Fintype V] [DecidableEq V] (G : Network V)
    (c : V → ι) (i : V) (l l' : ι) :
    gain G c i l' = gain G c i l + gain G (update c i l) i l' :=
  Louvain.gain_eq_removal_add_insertion G c i l l'

/-- The first phase stops, at a local maximum of the modularity: for every order of the nodes there
is a number of sweeps after which no move improves the modularity, whichever breaking rule is
used. -/
theorem firstPhase_stops {V : Type*} [Fintype V] (G : Network V) {σ : List V} (hσ : IsOrder σ) :
    ∃ T, ∀ t ≥ T, ∀ c, Run G (List.replicate t σ).flatten id c → IsLocalMax G c := by
  classical
  exact ⟨Fintype.card (V → V), fun _ ht _ h => isLocalMax_of_sweeps hσ.2 ht h⟩

/-- The first phase has a result for every order of the nodes. -/
theorem exists_firstPhase {V : Type*} [Fintype V] (G : Network V) {σ : List V} (hσ : IsOrder σ) :
    ∃ c, FirstPhase G σ c :=
  Louvain.exists_firstPhase G hσ.2

/-- On a network without self-loops, no individual move at all improves the modularity at the end of
the first phase, be it to a neighbouring community, to another one or to a community of its own. -/
theorem firstPhase_gain_nonpos {V : Type*} [Fintype V] {G : Network V} {σ : List V} {c : V → V}
    (h : FirstPhase G σ c) (loopless : ∀ i, G.weight i i = 0) (i l : V) : gain G c i l ≤ 0 :=
  h.choose_spec.2.gain_nonpos loopless i l

open scoped Classical in
/-- An individual move can improve the modularity at the end of the first phase of a later pass,
where the nodes have self-loops: on a graph of seven nodes, the second pass puts all the communities
of the first pass together, and nothing changes after it, but the modularity grows when one of these
communities is put on its own again. -/
theorem exists_pass_isolate_lt : ∃ (G : SimpleGraph (Fin 7)) (P₁ P₂ : Setoid (Fin 7)) (i : Fin 7),
    Pass (ofSimpleGraph G) ⊥ P₁ ∧ Pass (ofSimpleGraph G) P₁ P₂ ∧ IsOutput (ofSimpleGraph G) P₂ ∧
    modularity (ofSimpleGraph G) (Quotient.mk P₂) < modularity (ofSimpleGraph G)
      (fun v => if P₁ v i then none else some (⟦v⟧ : Quotient P₂)) :=
  Louvain.exists_pass_isolate_lt

open scoped Classical in
/-- The second phase keeps the modularity: a partition `d` of the network of the communities of `P`
has the modularity of the partition that it induces on the original network. -/
theorem modularity_aggregate {V ι : Type*} [Fintype V] (G : Network V) (P : Setoid V)
    (d : Quotient P → ι) : modularity (aggregate G P) d = modularity G fun i => d ⟦i⟧ :=
  Louvain.modularity_aggregate G P d

/-- What a pass does: each community of `P'` is a union of communities of `P`, and either nothing
changes or there are fewer communities and the modularity is larger. -/
theorem pass_cases {V : Type*} [Fintype V] {G : Network V} {P P' : Setoid V} (h : Pass G P P') :
    P ≤ P' ∧ (P' = P ∨ (numCommunities P' < numCommunities P ∧
      modularity G (Quotient.mk P) < modularity G (Quotient.mk P'))) :=
  ⟨h.cases.1, h.cases.2.imp_left And.left⟩

/-- The passes stop: on a network of `N` nodes, nothing changes from the level `N - 1` of the
hierarchy on, whatever the orders and the breaking rules. -/
theorem hierarchy_stops {V : Type*} [Fintype V] {G : Network V} {H : ℕ → Setoid V}
    (hH : IsHierarchy G H) {k : ℕ} (hk : Fintype.card V ≤ k + 1) : H (k + 1) = H k :=
  hH.eventually_const hk

/-- The algorithm has an output on every network. -/
theorem exists_isOutput {V : Type*} [Fintype V] (G : Network V) : ∃ P, IsOutput G P :=
  Louvain.exists_isOutput G

open scoped Classical in
/-- The maximum of the modularity that is attained when the passes stop is a local one: putting the
communities of `i` and `j` together does not improve the modularity of the output. -/
theorem output_merge_le {V : Type*} [Fintype V] {G : Network V} {P : Setoid V} (h : IsOutput G P)
    (i j : V) : modularity G (fun v => if P v i then (⟦j⟧ : Quotient P) else ⟦v⟧)
      ≤ modularity G (Quotient.mk P) :=
  h.merge_le i j

open scoped Classical in
/-- The intermediate partitions are local maxima at different scales: after a pass from `P` to `P'`,
moving the community of `P` that holds `i` to the community of `P'` that holds `j`, for a link
between `i` and `j`, does not improve the modularity. -/
theorem pass_isLocalMax {V : Type*} [Fintype V] {G : Network V} {P P' : Setoid V}
    (h : Pass G P P') {i j : V} (hij : ¬ P i j) (link : 0 < G.weight i j) :
    modularity G (fun v => if P v i then (⟦j⟧ : Quotient P') else ⟦v⟧)
      ≤ modularity G (Quotient.mk P') :=
  h.isLocalMax hij link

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
      < modularity (ofSimpleGraph G) (Quotient.mk P') :=
  Louvain.output_depends_on_order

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
      P = Setoid.ker figureSecond :=
  Louvain.figure1

/-- There is a ring of `30` cliques of `5` nodes. -/
theorem exists_ringOfCliques :
    ∃ (G : SimpleGraph (ZMod 30 × Fin 5)), IsRingOfCliques G 30 5 Prod.fst :=
  ⟨_, isRingOfCliques_ringGraph⟩

/-- The first pass on the ring of `30` cliques of `5` nodes finds the partition into the cliques,
for every order of the nodes and every breaking rule. -/
theorem ring_firstPass {V : Type*} [Fintype V] {G : SimpleGraph V} {q : V → ZMod 30}
    (h : IsRingOfCliques G 30 5 q) {P : Setoid V} (hP : Pass (ofSimpleGraph G) ⊥ P) :
    P = Setoid.ker q :=
  h.firstPass hP

/-- The global maximum of the modularity of the ring is `293/330`, and the partitions that reach it
are those that combine the cliques into groups of two consecutive ones. -/
theorem ring_globalMax {V : Type*} [Fintype V] {G : SimpleGraph V} {q : V → ZMod 30}
    (h : IsRingOfCliques G 30 5 q) (P : Setoid V) :
    modularity (ofSimpleGraph G) (Quotient.mk P) ≤ 293 / 330 ∧
      (modularity (ofSimpleGraph G) (Quotient.mk P) = 293 / 330 ↔ IsPairing q P) :=
  ⟨h.modularity_le P, h.modularity_eq_iff P⟩

/-- The second pass on the ring finds the global maximum, with groups of two cliques, for every
breaking rule, when it considers the cliques in the order of the ring, from any of them on: `v k` is
a node of the `k`-th clique after the clique `s`. -/
theorem ring_secondPass {V : Type*} [Fintype V] {G : SimpleGraph V} {q : V → ZMod 30}
    (h : IsRingOfCliques G 30 5 q) {s : ZMod 30} {v : ℕ → V} (hv : ∀ k < 30, q (v k) = s + k)
    {P : Setoid V}
    (hP : PassInOrder (ofSimpleGraph G) (Setoid.ker q) ((List.range 30).map fun k => ⟦v k⟧) P) :
    IsPairing q P :=
  h.secondPass hv hP

/-- The cliques are merged in a final partition: some output of the algorithm on the ring combines
them into groups of two. -/
theorem ring_output {V : Type*} [Fintype V] {G : SimpleGraph V} {q : V → ZMod 30}
    (h : IsRingOfCliques G 30 5 q) : ∃ P, IsPairing q P ∧ IsOutput (ofSimpleGraph G) P :=
  h.exists_isOutput_isPairing

/-- In some order of the cliques, with some breaking rule, the second pass on the ring misses the
global maximum, and the algorithm stops there. -/
theorem ring_output_lt {V : Type*} [Fintype V] {G : SimpleGraph V} {q : V → ZMod 30}
    (h : IsRingOfCliques G 30 5 q) :
    ∃ P, Pass (ofSimpleGraph G) (Setoid.ker q) P ∧ IsOutput (ofSimpleGraph G) P ∧
      modularity (ofSimpleGraph G) (Quotient.mk P) < 293 / 330 :=
  h.exists_isOutput_lt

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
    |modularity (ofSimpleGraph karateGraph) (Quotient.mk P₂) - 0.42| < 0.005 :=
  Louvain.karate_passes

end LouvainChallenge
