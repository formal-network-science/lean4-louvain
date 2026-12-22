# Audit of the paper and the formalization

Paper: V. D. Blondel, J.-L. Guillaume, R. Lambiotte, E. Lefebvre, *Fast unfolding of communities in
large networks*, J. Stat. Mech. (2008) P10008, <https://doi.org/10.1088/1742-5468/2008/10/P10008>,
arXiv:0803.0476. The audit was made against the published version, whose text differs from the LaTeX
source on arXiv, in Eq. (2) among other places (E2). Page, section and equation numbers are the published
ones. The paper has no numbered theorem: its claims in running text are named by the labels of
[`paper_routes.tsv`](paper_routes.tsv).

Status of the formalization:

- Every mathematical claim that the paper makes about its algorithm is stated and proved: Eq. (2) and
  its analogue for a removal, the end of the first phase, the second phase, the passes, the
  hierarchy, the example of Figure 1, the ring of cliques, and the passes on Zachary's Karate Club.
  Section 9 lists what is not formalized: the experiments, the running times, and statements without
  precise content.
- The algorithm is a relation that allows every breaking rule and every order of the nodes. The
  theorems on what the algorithm does hold for all of them; the examples say which order they take,
  and hold for every breaking rule, except [`ring_output`](../../palomar/Louvain/Challenge.lean#L413) and [`ring_output_lt`](../../palomar/Louvain/Challenge.lean#L418), which state that some
  run ends in a given way.
- The results that the paper takes from other works are proved (Section 2).
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every
  declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The Challenge, [`palomar/Louvain/Challenge.lean`](../../palomar/Louvain/Challenge.lean), restates the main results in Mathlib's vocabulary;
  Comparator accepts the Solution.
- Two claims are stated with an order that the paper does not give: the second pass on the ring of
  cliques finds the global maximum in the order of the ring (E4), and the first pass on the network of
  Figure 1 finds the communities of the figure in the order of the numbers of the nodes (Section 6).

## 1. Summary

| Kind | Findings |
| --- | --- |
| Claims that need a condition | E4: on the ring of 30 cliques, the second pass finds the global maximum in the order of the ring, for every breaking rule; in other orders it can stop below the maximum |
| Imprecise claims | E1: "no individual move can improve the modularity" holds for moves to a neighbouring community. E3: the maximum that is attained is a local one |
| Remarks without consequence | E2: with `Σ_in` as the text defines it, the brackets of Eq. (2) are not the contributions of the communities to the modularity, but it cancels. E5: Table 1 gives 77 links for the Karate Club, whose usual network has 78 |
| Missing hypotheses | the order of the second pass on the ring (Section 4) |
| Redundant hypotheses | none (Section 5) |
| Use of cited results | correct (Section 2) |

## 2. Results from prior work and how the paper uses them

The cited results that the paper's claims rest on are statements about the paper's own objects, so
they are proved in the paper's library rather than in [`Louvain/External/`](../../Louvain/External).

| Result | Where the paper uses it | Source | Theorem | Argument |
| --- | --- | --- | --- | --- |
| The modularity lies between −1 and 1 | Section 1 | Newman, Girvan 2004 [5]; Newman 2006 [11] | [`modularity_mem_Icc`](../../Louvain/Modularity.lean#L212) | the fraction of the weight inside the communities minus a sum of squares, each between 0 and 1 |
| The network of the communities, with self-loops, keeps the modularity | Section 2, the second phase | Arenas, Duch, Fernández, Gómez 2007 [20] | [`modularity_aggregate`](../../Louvain/Aggregation.lean#L77) | the source's: the sums over the nodes, regrouped by communities |
| On the ring of 30 cliques of 5 nodes, groups of 2 cliques have the maximum modularity | Section 2 | Fortunato, Barthélemy 2007 [22] | [`IsRingOfCliques.modularity_le`](../../Louvain/Ring/GlobalMax.lean#L267), [`IsRingOfCliques.modularity_eq_iff`](../../Louvain/Ring/Output.lean#L92) | the formalization's own (below) |

Fortunato and Barthélemy compute the modularity of the single cliques, 0.876, and of the groups of 2,
0.888, and assert that a search for the maximum would find the groups of 2. The paper's "global
maximum" asks for a bound over all partitions. For a community with total degree `d` and `e` links to the rest of the ring,
`d² + 660 e ≥ 74 d`, with equality only for two consecutive cliques; the sum over the communities
gives `Q ≤ 1 - 74/660 = 293/330`. A community that splits a clique has `e ≥ 4`, and otherwise `d` is
22 times its number of cliques.

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| The range of the modularity [5, 11] | Section 1 | correct; not sharp: Brandes et al. (2008, Lemma 3.1) prove `-1/2 ≤ Q ≤ 1` for graphs without weights |
| The network of the communities [20] | Section 2 | correct; that it keeps the modularity, which the algorithm relies on, is left implicit |
| The ring of cliques [22] | Section 2 | correct for the values; the source asserts the global maximum without a proof; it is true |

The other citations give context: the hardness of modularity maximization [14], the other algorithms,
the data and the benchmarks.

## 3. Errors and gaps in the paper

### E1. Section 2, the end of the first phase

Page 4: "This first phase stops when a local maxima of the modularity is attained, i.e. when no
individual move can improve the modularity". The moves that the first phase considers place a node in
the community of a neighbour, and at its end none of them improves the modularity. Section 4 says it
in this form: "it is not possible to increase modularity by moving one single 'entity' from one
community to a neighbouring one". [`FirstPhase`](../../palomar/Louvain/Challenge.lean#L137) ends with this condition, and [`firstPhase_stops`](../../palomar/Louvain/Challenge.lean#L296)
proves that it is reached.

On a network without self-loops the claim holds for every move, to any community or to a new one
([`firstPhase_gain_nonpos`](../../palomar/Louvain/Challenge.lean#L305)). The networks that the second phase builds have self-loops, and there it
fails for the isolation of a node. On the graph [`loopGraph`](../../Louvain/SelfLoops.lean#L20), of seven nodes, the first pass in the
order of the nodes gives three communities, the second pass can put them all together, with modularity
`0`, and the algorithm ends there; putting the community of the node `0` on its own again gives
`11/450` ([`exists_pass_isolate_lt`](../../Louvain/SelfLoops.lean#L54)). An implementation that also tries to isolate the node it
considers can therefore do better.

### E2. Eq. (2): the factor 2

Page 4 defines `Σ_in` as "the sum of the weights of the links inside C". For the brackets of Eq. (2)
to be the contributions of the communities to `Q`, for a node `i` without a self-loop, `Σ_in` must be
the sum of `A_ab` over the ordered pairs of nodes of `C`, which counts each link twice, as the
self-loops of Figure 1 do. `Σ_in` cancels in Eq. (2), which therefore holds with either meaning. [`inWeight`](../../palomar/Louvain/Challenge.lean#L91) is the sum over ordered
pairs.

The LaTeX source on arXiv (line 68) has `Σ_in + k_{i,in}` where the published Eq. (2) has
`Σ_in + 2 k_{i,in}`. The published form is the right one ([`equation2`](../../Louvain/Modularity.lean#L123)): `k_{i,in}` does not cancel,
and with the arXiv form the gain is too small by `k_{i,in} / 2m`. An implementation of the arXiv form
computes wrong gains.

### E3. Section 2: "a maximum of modularity is attained"

Page 4: "The passes are iterated … until there are no more changes and a maximum of modularity is
attained". The maximum is local: at the end, no merging of two communities improves the modularity
([`output_merge_le`](../../palomar/Louvain/Challenge.lean#L341)), and the output can miss the global maximum ([`ring_output_lt`](../../palomar/Louvain/Challenge.lean#L418),
[`output_depends_on_order`](../../Louvain/Order.lean#L68)). The paper calls its method a heuristic, and Section 4 speaks of "local
maxima of modularity at different scales", which [`pass_isLocalMax`](../../palomar/Louvain/Challenge.lean#L349) states.

### E4. Section 2, the ring of cliques: the order of the second pass

Page 5: "The second pass finds the global maximum of modularity where cliques are combined into
groups of 2". The paper does not say in which order the cliques are considered. In the order of the
ring, from any clique on, the second pass finds the maximum for every breaking rule
([`ring_secondPass`](../../palomar/Louvain/Challenge.lean#L405)). In other orders it can miss it: when the cliques `1, 4, 7, …, 28` come first,
each can join the next clique, the cliques `0, 3, 6, …` are left alone between groups of 2, and no
pass changes this partition. Its modularity is `175/198 = 0.884`, below `293/330 = 0.888`
([`ring_output_lt`](../../palomar/Louvain/Challenge.lean#L418)). With a suitable breaking rule every order reaches the maximum: fix a pairing of
consecutive cliques, and let each clique that is still alone join its partner.

The order of the ring is the natural one when the nodes are numbered clique by clique, and the
paper's conclusion, that the cliques are distinct after the first pass and can be merged in the
final partition, holds as it is: the first pass finds the cliques in every order
([`ring_firstPass`](../../palomar/Louvain/Challenge.lean#L391)), and [`ring_output`](../../palomar/Louvain/Challenge.lean#L413) gives the final partition.

### E5. Table 1: the links of the Karate Club

Table 1 gives "34/77" nodes and links for the Karate Club. The network in common use has 78 links,
and [`karateGraph`](../../palomar/Louvain/Challenge.lean#L248) is this one; a version with 77 links, without the link between the nodes 23 and 34
(numbered from 1), is in use too. The numbers that the paper reports, 6 communities, then 4, then no
change, and a modularity of 0.42, are those of the network with 78 links with the nodes in their
order ([`karate_passes`](../../Louvain/Karate.lean#L77)); the modularity is `49/117 = 0.4188`. In a computation outside Lean, the
version with 77 links gives 6 and 4 communities too, with modularity 0.4161, so that the row of the
table is right for either.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Section 2, the second pass on the ring | the cliques are considered in the order of the ring | the cliques `1, 4, …, 28` first (E4) | the order in [`ring_secondPass`](../../palomar/Louvain/Challenge.lean#L405); the counterexample in [`ring_output_lt`](../../palomar/Louvain/Challenge.lean#L418) |

## 5. Redundant hypotheses

None. The Lean statements leave out two conditions that the paper's formulas presuppose, since Lean's
division by zero is zero: the network may have no link (`m = 0`), where the modularity is `0`, and a
community in Eq. (2) may be empty.

## 6. How the formalization reads the paper

- **Networks.** A network is a symmetric matrix `A` of nonnegative real weights on a finite type
  ([`Network`](../../palomar/Louvain/Challenge.lean#L65)). A self-loop enters `A_ii` twice, once for each end: this is what makes
  `k_i = ∑_j A_ij` the sum of the weights of the link ends at `i` after the second phase, and what
  Figure 1 draws. The simple graphs of Mathlib and the multigraphs of the collection's root library
  give such networks, with the same degrees and the same number of links ([`ofSimpleGraph`](../../palomar/Louvain/Challenge.lean#L192),
  [`ofMultigraph`](../../Louvain/Bridge.lean#L22), [`degree_ofMultigraph`](../../Louvain/Bridge.lean#L27), [`totalWeight_ofMultigraph`](../../Louvain/Bridge.lean#L31)).
- **Partitions.** In the first phase a partition is a labelling `c` of the nodes, in Eq. (1) and
  Eq. (2) too. A level of the hierarchy is an equivalence relation (`Setoid`) on the original nodes.
- **The gain.** The gain of a move is the difference of the modularities after and before it
  ([`gain`](../../palomar/Louvain/Challenge.lean#L105)). Eq. (2) is a theorem about it, for a node that is alone in its community and moves to
  another community. A removal moves the node to an unused label ([`removal_gain`](../../Louvain/Modularity.lean#L161)), and a move is a
  removal followed by an insertion ([`gain_eq_removal_add_insertion`](../../Louvain/Modularity.lean#L152)).
- **The first phase.** One step ([`Consider`](../../palomar/Louvain/Challenge.lean#L115)) places the node in the community of a neighbour with the
  largest gain if this gain is positive, any of them in case of a tie: this is the "breaking rule".
  Otherwise the node stays. The nodes are considered in a given order `σ`, again and again, and the
  phase ends at a partition that no move improves ([`FirstPhase`](../../palomar/Louvain/Challenge.lean#L137)). The paper's footnote 5, a threshold
  under which the phase stops early, is not part of it.
- **The second phase.** The nodes of the new network are the communities, and the weight between two
  of them is the sum of `A` over the pairs of their nodes ([`aggregate`](../../palomar/Louvain/Challenge.lean#L150)): the links inside a community
  count twice in its self-loop.
- **Passes.** A pass goes from a partition `P` of the original nodes to a partition `P'` that puts
  communities of `P` together ([`Pass`](../../palomar/Louvain/Challenge.lean#L168), and [`PassInOrder`](../../palomar/Louvain/Challenge.lean#L164) for a given order). The hierarchy is the
  sequence of the levels ([`IsHierarchy`](../../palomar/Louvain/Challenge.lean#L173)), and an output is a level that a pass leaves unchanged
  ([`IsOutput`](../../palomar/Louvain/Challenge.lean#L178)).
- **"By construction, the number of meta-communities decreases at each pass"** is [`pass_cases`](../../palomar/Louvain/Challenge.lean#L326): a
  pass either changes nothing, and is the last one, or gives fewer communities and a larger
  modularity. "The passes are iterated … until there are no more changes" is [`hierarchy_stops`](../../palomar/Louvain/Challenge.lean#L332) and
  [`exists_isOutput`](../../Louvain/Passes.lean#L162).
- **"Communities of communities are built"** is [`isIso_aggregate_aggregate`](../../Louvain/Passes.lean#L330): building the network of
  the communities of the network of the communities is building the network of the coarser partition.
- **"The output of the algorithm depends on the order"** is [`output_depends_on_order`](../../Louvain/Order.lean#L68): a network of
  six nodes and two orders of the first pass, such that whatever the breaking rule and the orders of
  the later passes, the two outputs have modularities `4/81` and `11/162`.
- **Figure 1.** [`figureGraph`](../../palomar/Louvain/Challenge.lean#L223) has the 16 nodes and the links that the figure draws. The figure gives
  the communities and the weights after each pass, and no order; [`figure1`](../../Louvain/Figure1.lean#L90) proves them, for every
  breaking rule, with the nodes in the order of their numbers in the first pass and in any order in
  the second. In a computation outside Lean, other orders of the first pass can give other
  communities.
- **The ring.** [`IsRingOfCliques`](../../palomar/Louvain/Challenge.lean#L203) leaves free which nodes the single links between cliques are
  attached to, and the theorems hold for every choice. [`exists_ringOfCliques`](../../palomar/Louvain/Challenge.lean#L386) shows that such a graph
  exists.
- **The Karate Club.** [`karate_passes`](../../Louvain/Karate.lean#L77) takes the nodes in their order in Zachary's paper in the first
  pass. The first pass has the same result for every breaking rule, and the second and the third for
  every order and breaking rule.

## 7. Departures from the paper's proofs

None. The paper gives no formal proof; where it gives a reason, the proof follows it: the number of
communities decreases "by construction" because a pass puts communities together, and the cliques are
distinct after the first pass and merged in the final partition because of what the two passes find.
The claims that it asserts from a run of the program (Figure 1, the Karate Club) are proved by
carrying out the runs in Lean's kernel, for every breaking rule.

## 8. What each result depends on

No result of the library uses a result from prior work through [`Louvain/External/`](../../Louvain/External); those that the
paper cites are the theorems of Section 2. The route check ([`scripts/route_check.py`](../../scripts/route_check.py)) compares the
earlier claims that each proof uses with those that the paper's argument uses. The differences, each
with its reason, are in [`route_differences.tsv`](route_differences.tsv): the modularity of the
network of the communities and the end of the first phase, which the paper uses without saying so.

| Result | Lean |
| --- | --- |
| Section 1, the range of the modularity | [`modularity_mem_Icc`](../../Louvain/Modularity.lean#L212) |
| Section 2, the first phase | [`isLocalMax_of_sweeps`](../../Louvain/FirstPhase.lean#L109), [`exists_firstPhase`](../../Louvain/FirstPhase.lean#L145), [`IsLocalMax.gain_nonpos`](../../Louvain/FirstPhase.lean#L154) |
| Section 2, Eq. (2), a removal, a move | [`equation2`](../../Louvain/Modularity.lean#L123), [`removal_gain`](../../Louvain/Modularity.lean#L161), [`gain_eq_removal_add_insertion`](../../Louvain/Modularity.lean#L152) |
| Section 2, the order of the nodes | [`output_depends_on_order`](../../Louvain/Order.lean#L68) |
| Section 2, the second phase | [`modularity_aggregate`](../../Louvain/Aggregation.lean#L77) |
| Section 2, the passes and the hierarchy | [`Pass.cases`](../../Louvain/Passes.lean#L117), [`isIso_aggregate_aggregate`](../../Louvain/Passes.lean#L330), [`IsHierarchy.eventually_const`](../../Louvain/Passes.lean#L131), [`exists_isOutput`](../../Louvain/Passes.lean#L162), [`IsOutput.merge_le`](../../Louvain/Passes.lean#L233) |
| Figure 1 | [`figure1`](../../Louvain/Figure1.lean#L90) |
| Section 2, the ring of cliques | [`IsRingOfCliques.firstPass`](../../Louvain/Ring/FirstPass.lean#L229), [`IsRingOfCliques.modularity_le`](../../Louvain/Ring/GlobalMax.lean#L267), [`IsRingOfCliques.modularity_eq_iff`](../../Louvain/Ring/Output.lean#L92), [`IsRingOfCliques.secondPass`](../../Louvain/Ring/SecondPass.lean#L88), [`IsRingOfCliques.exists_isOutput_isPairing`](../../Louvain/Ring/Output.lean#L112), [`IsRingOfCliques.exists_isOutput_lt`](../../Louvain/Ring/Output.lean#L137) |
| Section 3, the Karate Club | [`karate_passes`](../../Louvain/Karate.lean#L77) |
| Section 4, the intermediate partitions | [`Pass.isLocalMax`](../../Louvain/Passes.lean#L173) |

## 9. Not formalized

- The experiments: the other columns of Table 1, the benchmarks with known communities, the mobile
  phone network, the web networks, and the average and the deviation of the modularity over random
  orders.
- The running times, and "its complexity is linear on typical and sparse data", which the paper
  presents as suggested by simulations.
- The hardness of modularity maximization [14] and the resolution limit in general [22], cited for
  context. The case that the paper uses, the ring of cliques, is formalized.
- The variant with a threshold of footnote 5, with which the numbers of Table 1 were obtained, and
  the heuristics of Section 4 (a threshold, removing the leaves).
- Statements without precise content:
  - the probability that two communities merge by moves of single nodes is "very low";
  - the resolution limit "seems to be circumvented";
  - the order of the nodes "does not have a significant influence" on the modularity;
  - the number of passes is "usually very small", and the height of the hierarchy "generally a small
    number";
  - the algorithm applied to one community of the last pass is expected to find its sub-communities.

## 10. The paper in the literature

Searched on 2026-12-21: web search, arXiv, GitHub, and the full texts of the works below where a
statement is quoted from them. The works are those closest to the claims formalized here; most
of the works that cite the paper use the algorithm on data.

### Before the paper

- Modularity: M. E. J. Newman, M. Girvan, Phys. Rev. E 69, 026113 (2004),
  <https://doi.org/10.1103/PhysRevE.69.026113>. Greedy maximization by merging communities:
  M. E. J. Newman, Phys. Rev. E 69, 066133 (2004), <https://doi.org/10.1103/PhysRevE.69.066133>, and
  A. Clauset, M. E. J. Newman, C. Moore, Phys. Rev. E 70, 066111 (2004),
  <https://doi.org/10.1103/PhysRevE.70.066111>.
- The network of the communities: A. Arenas, J. Duch, A. Fernández, S. Gómez, New J. Phys. 9, 176
  (2007), [arXiv:physics/0702015](https://arxiv.org/abs/physics/0702015). They reduce a network by
  grouping nodes, with the weights of the second phase, and prove that the modularity is kept.
- The ring of cliques and the resolution limit: S. Fortunato, M. Barthélemy, Proc. Natl. Acad. Sci.
  USA 104, 36 (2007), <https://doi.org/10.1073/pnas.0605965104>.
- The complexity and the range of modularity: U. Brandes et al., IEEE Trans. Knowl. Data Eng. 20, 172
  (2008), <https://doi.org/10.1109/TKDE.2007.190689>, the published version of the paper's [14].
- Moves of single nodes: P. Schuetz, A. Caflisch, Phys. Rev. E 77, 046112 (2008),
  [arXiv:0712.1163](https://arxiv.org/abs/0712.1163), first posted in December 2007, three months
  before the paper. After a greedy phase that merges several pairs of communities at a time, their
  "vertex mover" reassigns single nodes to neighbouring communities. The paper does not cite it.

### Concurrent work

Z. Ye, S. Hu, J. Yu, *Adaptive clustering algorithm for community detection in complex networks*,
Phys. Rev. E 78, 046115 (2008), <https://doi.org/10.1103/PhysRevE.78.046115>, published in the same
month: according to Noack and Rotta (below), it refines on several levels by moving the original
nodes only. No work that introduces the paper's algorithm independently was found.

### Since the paper

- V. Blondel, J.-L. Guillaume, R. Lambiotte, *Fast unfolding of communities in large networks: 15
  years later*, J. Stat. Mech. (2024) 10R001, [arXiv:2311.06047](https://arxiv.org/abs/2311.06047),
  three of the authors' review of the method and its variants. It reports no error in the paper.
- V. A. Traag, L. Waltman, N. J. van Eck, *From Louvain to Leiden*, Sci. Rep. 9, 5233 (2019),
  [arXiv:1810.08473](https://arxiv.org/abs/1810.08473): the communities that the method finds can be
  badly connected, or not connected, and what it guarantees at its end is that no communities can be
  merged, which is [`output_merge_le`](../../palomar/Louvain/Challenge.lean#L341). The Leiden algorithm guarantees connected communities. That the
  output is locally optimal for the merging of communities, and not for the moves of nodes, is in
  L. Waltman, N. J. van Eck, Eur. Phys. J. B 86, 471 (2013),
  [arXiv:1308.6604](https://arxiv.org/abs/1308.6604), whose variant moves nodes again inside each
  community between the passes.
- A. Noack, R. Rotta, *Multi-level algorithms for modularity clustering*, SEA 2009,
  [arXiv:0812.4073](https://arxiv.org/abs/0812.4073), compare the method with other heuristics that
  coarsen a network and refine the result by moving nodes.
- V. Cohen-Addad, A. Kosowski, F. Mallmann-Trenn, D. Saulpic, *On the power of Louvain in the
  stochastic block model*, NeurIPS 2020,
  [proceedings](https://papers.nips.cc/paper/2020/file/29a6aa8af3c942a277478a90aa4cae21-Paper.pdf): a
  local algorithm close to the first phase, started from a random bisection, recovers two communities
  of the stochastic block model under conditions on its parameters. They state a worst-case time of
  `Ω(n²)` for the method. V. Cohen-Addad, F. Mallmann-Trenn, D. Saulpic, PODC 2022,
  <https://doi.org/10.1145/3519270.3538449>, treat more communities.
- The number of moves: A. Kappes, *Engineering graph clustering algorithms*, PhD thesis, Karlsruhe
  Institute of Technology (2015), <https://doi.org/10.5445/IR/1000049269>, Section 3.3.2, bounds the
  moves of the first phase by `O(m²)` on graphs without weights, gives graphs that need `Ω(n)` sweeps
  (Proposition 3.1), and knows no subexponential bound with weights.
- S. Bhamidi et al., *The stochastic block model has the overlap graph property for modularity*,
  ICALP 2026, [proceedings](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/LIPIcs.ICALP.2026.28/LIPIcs.ICALP.2026.28.pdf),
  [arXiv:2605.10911](https://arxiv.org/abs/2605.10911): with three communities or more, the partitions
  whose modularity exceeds some threshold below the maximum are either close to the planted one or far
  from it, so that local updates can be trapped.
- The order of the nodes: T. Chakraborty et al., *Constant communities in complex networks*, Sci.
  Rep. 3, 1825 (2013), [arXiv:1302.5794](https://arxiv.org/abs/1302.5794), study the groups of nodes
  that stay together in all the orders that they try.
- The heuristics of Section 4: H. Lu, M. Halappanavar, A. Kalyanaraman, *Parallel heuristics for
  scalable community detection*, Parallel Comput. 47, 19 (2015),
  [arXiv:1410.1237](https://arxiv.org/abs/1410.1237), prove that a node with one link ends in the
  community of its neighbour (Lemma 3) when the phase runs until no node moves.
- A variant of the first phase: V. A. Traag, Phys. Rev. E 92, 032801 (2015),
  [arXiv:1503.01322](https://arxiv.org/abs/1503.01322), moves a node to the community of a random
  neighbour.

### Formalizations

- [andreswebs/meso](https://github.com/andreswebs/meso), in its directory `verification/lean` (Lean 4,
  GPL-3.0, 2026), models Louvain and Leiden, for the modularity and for the constant Potts model: the
  aggregation keeps the quality, the quality grows, the loops end, and Leiden has its guarantees for
  the constant Potts model. It proves the gain of a move in closed form for the directed modularity
  only, and does not treat the ring of cliques, Figure 1, the Karate Club or the order of the nodes.
- [google-deepmind/formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023), in its
  file on arXiv:2311.05196, proves the range `-1/2 ≤ Q < 1` of the weighted modularity.
- Neither was consulted for the statements or the proofs here. No earlier formalization of the paper
  was found.

## 11. What's next

### Open directions

- **The orders of the ring.** Every order of the second pass reaches the global maximum for some
  breaking rule (E4). Which orders reach it for every breaking rule? In simulations with random
  breaking, few random orders do.
- **Rings of other sizes.** The theorems are for 30 cliques of 5 nodes. For `n` cliques of `m` nodes,
  B. H. Good, Y.-A. de Montjoye, A. Clauset, Phys. Rev. E 81, 046106 (2010),
  [arXiv:0910.0165](https://arxiv.org/abs/0910.0165), give the size of the best groups and their
  modularity, for groups of whole cliques of equal sizes. The bound of Section 2 on each community
  should prove that no other partition does better, for `m ≥ 3` and `n` a multiple of the best size.
  For cliques of 2 nodes it is false: on the ring of 4 of them, a cycle of 8 nodes, communities of 3,
  3 and 2 nodes have modularity `0.28125`, and no grouping of whole cliques exceeds `0.25`.
- **The number of sweeps.** [`firstPhase_stops`](../../palomar/Louvain/Challenge.lean#L296) bounds the number of sweeps by the number of
  labellings. Kappes's bounds for graphs without weights (Section 10) could be formalized with the
  definitions here. For real weights the largest number of sweeps is open.
- **The order of the nodes.** The paper observes that the modularity hardly depends on the order, and
  the time does (Sections 2 and 3). [`output_depends_on_order`](../../Louvain/Order.lean#L68) shows that the modularity can depend on
  it; a theorem that it seldom does, for a class of networks, would explain the observation.
- **The heuristics of Section 4.** The effect of the threshold on the final partition, and Lemma 3 of
  Lu et al. on the leaves, could be stated with the relation [`FirstPhase`](../../palomar/Louvain/Challenge.lean#L137).

### Simpler proofs

None: the paper's arguments are a sentence long.

### The formalization

- The modularity, its range, the gain of a move and the network of the communities concern every
  method that maximizes modularity. They could serve the other papers of the collection from its
  library on community detection.
- Traag, Waltman and van Eck's Leiden algorithm adds a refinement between the two phases, and its
  guarantees are statements about the relations defined here.
- `Compute` carries out the first phase in Lean's kernel for every breaking rule, on networks given
  by integer weights, and can check other examples.
