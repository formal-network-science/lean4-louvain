# Blondel, Guillaume, Lambiotte, Lefebvre 2008 (the Louvain method), in Lean

[![Lean Action CI](https://github.com/formal-network-science/lean4-louvain/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-louvain/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Vincent D. Blondel, Jean-Loup Guillaume, Renaud Lambiotte and Etienne
Lefebvre (2008), "Fast unfolding of communities in large networks", Journal of Statistical Mechanics:
Theory and Experiment, P10008, <https://doi.org/10.1088/1742-5468/2008/10/P10008>
(arXiv:0803.0476). It belongs to the hub
[lean4-netsci-community-detection](https://github.com/formal-network-science/lean4-netsci-community-detection)
(Community detection), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

The paper introduces the Louvain method, which looks for a partition of the nodes of a weighted
network with a large modularity. Each pass has two phases: nodes move one at a time to the
neighbouring community that increases the modularity most, until no move does; then the communities
become the nodes of a new network. The passes are repeated until nothing changes.

The mathematical claims of the paper about the algorithm are formalized and proved: the gain formula,
Eq. (2); that both loops stop, and at what kind of maximum; that the second phase keeps the
modularity; that the output depends on the order of the nodes; the example of Figure 1; the ring of 30
cliques; and the passes on Zachary's Karate Club. The definitions allow every way of breaking ties and
every order of the nodes. The experiments and the running times are not formalized
([`REPORT.md`](docs/Louvain/REPORT.md), Section 9).

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 1: the modularity, Eq. (1), and its range | proved |
| Section 2: the first phase, Eq. (2), the order of the nodes | proved; "no individual move" read for moves to a neighbouring community (E1) |
| Section 2: the second phase, the passes, the hierarchy, Figure 1 | proved; the maximum that is attained is a local one (E3) |
| Section 2: the ring of 30 cliques | proved; the second pass finds the global maximum in the order of the ring, and can miss it in others (E4) |
| Section 3: the Karate Club | proved |
| Section 3: the other networks, the benchmarks, the running times | not formalized (empirical) |
| Section 4: the intermediate partitions are local maxima | proved |

## Main results

The theorems are in the Challenge, [`palomar/Louvain/Challenge.lean`](palomar/Louvain/Challenge.lean),
with the definitions of the algorithm: [`Consider`](palomar/Louvain/Challenge.lean#L115), [`FirstPhase`](palomar/Louvain/Challenge.lean#L137), [`aggregate`](palomar/Louvain/Challenge.lean#L150), [`Pass`](palomar/Louvain/Challenge.lean#L168), [`IsHierarchy`](palomar/Louvain/Challenge.lean#L173)
and [`IsOutput`](palomar/Louvain/Challenge.lean#L178).

| Paper | Lean | Statement |
| --- | --- | --- |
| Section 1 | [`modularity_mem_Icc`](Louvain/Modularity.lean#L212) | the modularity lies between −1 and 1 |
| Eq. (2) | [`equation2`](Louvain/Modularity.lean#L123), [`removal_gain`](Louvain/Modularity.lean#L161) | the gain of modularity when an isolated node joins a community, and when a node leaves its own |
| Section 2, first phase | [`firstPhase_stops`](palomar/Louvain/Challenge.lean#L296) | for every order of the nodes, after some number of sweeps no move improves the modularity, whichever breaking rule is used |
| Section 2, first phase | [`firstPhase_gain_nonpos`](palomar/Louvain/Challenge.lean#L305), [`exists_pass_isolate_lt`](Louvain/SelfLoops.lean#L54) | without self-loops no move at all improves it; after the first pass, where nodes have self-loops, isolating one can |
| Section 2, the order | [`output_depends_on_order`](Louvain/Order.lean#L68) | on a network of six nodes, two orders lead to outputs of different modularity, whatever the breaking rule |
| Section 2, second phase | [`modularity_aggregate`](Louvain/Aggregation.lean#L77) | a partition of the network of the communities has the modularity of the partition it induces |
| Section 2, passes | [`pass_cases`](palomar/Louvain/Challenge.lean#L326), [`hierarchy_stops`](palomar/Louvain/Challenge.lean#L332) | a pass changes nothing, or gives fewer communities and a larger modularity; the passes stop |
| Section 2, passes | [`output_merge_le`](palomar/Louvain/Challenge.lean#L341) | merging two communities of the output does not improve the modularity |
| Figure 1 | [`figure1`](Louvain/Figure1.lean#L90) | the communities and the weights of the figure, after each pass, with the nodes in the order of their numbers in the first |
| Section 2, the ring | [`ring_firstPass`](palomar/Louvain/Challenge.lean#L391), [`ring_globalMax`](palomar/Louvain/Challenge.lean#L397), [`ring_secondPass`](palomar/Louvain/Challenge.lean#L405), [`ring_output_lt`](palomar/Louvain/Challenge.lean#L418) | the first pass finds the cliques; the maximum of the modularity is `293/330`, reached by the groups of 2 only; the second pass finds it in the order of the ring, and can miss it in another |
| Section 3 | [`karate_passes`](Louvain/Karate.lean#L77) | with the nodes in their order in the first pass, 6 communities, then 4, then no change, with modularity 0.42, whatever the breaking rule |
| Section 4 | [`pass_isLocalMax`](palomar/Louvain/Challenge.lean#L349) | each level is a local maximum for the moves of the communities of the level before |

## What the audit found

| | Finding |
| --- | --- |
| E4 | The second pass on the ring of cliques finds the global maximum when the cliques are considered in the order of the ring. In another order the algorithm can stop at modularity `175/198`, below `293/330` |
| E1 | "No individual move can improve the modularity" is about moves to a neighbouring community. On the networks of communities, which have self-loops, isolating a node can improve it |
| E3 | The "maximum of modularity" at the end of the passes is a local one |
| E2 | The arXiv version of Eq. (2) lacks the factor 2 of `k_{i,in}`, and is wrong; the published one is right |
| E5 | Table 1 gives 77 links for the Karate Club; the usual network, with 78, gives the numbers of the paper too |

Details are in [`REPORT.md`](docs/Louvain/REPORT.md), Section 3. The paper gives no formal proof; where
it gives a reason, the proof follows it (Section 7 there).

## Trust

- `lake build` succeeds; the only `sorry`s are the Challenge's, by design. There is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound). The runs of the algorithm on given networks are computed by
  Lean's kernel (`decide +kernel`), without `native_decide`.
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the claims that the paper's argument uses; the
  differences, with their reasons, are in [`route_differences.tsv`](docs/Louvain/route_differences.tsv).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and NanoDa.
- The statements and the report were checked against the paper by AI agents independent of their
  writer. No person has reviewed the proofs.

## Palomar

The submission is in [`palomar/Louvain/`](palomar/Louvain): [`Challenge.lean`](palomar/Louvain/Challenge.lean), [`Solution.lean`](palomar/Louvain/Solution.lean),
[`comparator.json`](palomar/Louvain/comparator.json) and [`formalization.yaml`](palomar/Louvain/formalization.yaml). To run Comparator:

```sh
lake env lake comparator --config=palomar/Louvain/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Contents |
| --- | --- |
| [`Louvain/`](Louvain) | the paper's library: [`Louvain.Defs`](Louvain/Defs.lean) (the definitions of the Challenge), [`Louvain.Modularity`](Louvain/Modularity.lean), [`Louvain.FirstPhase`](Louvain/FirstPhase.lean), [`Louvain.Aggregation`](Louvain/Aggregation.lean), [`Louvain.Passes`](Louvain/Passes.lean), [`Louvain.SelfLoops`](Louvain/SelfLoops.lean), [`Louvain.Order`](Louvain/Order.lean), [`Louvain.Figure1`](Louvain/Figure1.lean), [`Louvain/Ring/`](Louvain/Ring), [`Louvain.Karate`](Louvain/Karate.lean), [`Louvain.Compute`](Louvain/Compute.lean) (runs of the first phase in the kernel) and [`Louvain.Bridge`](Louvain/Bridge.lean) (the graphs of Mathlib and the multigraphs of `NetworkScience` as weighted networks) |
| [`palomar/Louvain/`](palomar/Louvain) | the Palomar submission |
| [`docs/Louvain/`](docs/Louvain) | the report, the credits, the routes |
| [`scripts/`](scripts) | the audit of the axioms, the route check, the checks of the documents |

## Related work and credits

- The paper in the literature, and other formalizations of modularity and of the Louvain and Leiden
  algorithms, among them [andreswebs/meso](https://github.com/andreswebs/meso):
  [`REPORT.md`](docs/Louvain/REPORT.md), Section 10.
- Written by Claude Code (Claude Opus 5.6) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of
  The-Anh Vu-Le, who maintains it. Details in [`CREDITS.md`](docs/Louvain/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
