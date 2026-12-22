# The results the paper cites

This directory is for results of other works, one directory per source, in the source's terms. It
holds no module: each cited result that the paper's claims rest on is a statement about the paper's
own objects, and is proved in the paper's library.

| Source | What the paper takes from it | Theorem | Argument |
| --- | --- | --- | --- |
| M. E. J. Newman, M. Girvan, Phys. Rev. E 69, 026113 (2004), and M. E. J. Newman, Proc. Natl. Acad. Sci. USA 103, 8577 (2006), the paper's [5] and [11] | the modularity lies between `-1` and `1` | `Louvain.modularity_mem_Icc` | `Q` is the fraction of the weight inside the communities, in `[0, 1]`, minus a sum of squares, in `[0, 1]` |
| A. Arenas, J. Duch, A. Fernández, S. Gómez, New J. Phys. 9, 176 (2007), the paper's [20] | the network of the communities, with self-loops, keeps the modularity | `Louvain.modularity_aggregate` | the source's: the sums over the nodes are regrouped by communities |
| S. Fortunato, M. Barthélemy, Proc. Natl. Acad. Sci. USA 104, 36 (2007), the paper's [22] | on the ring of 30 cliques of 5 nodes, groups of 2 cliques have the maximum modularity | `Louvain.IsRingOfCliques.modularity_le`, `Louvain.IsRingOfCliques.modularity_eq_iff` | the source compares the groups of 2 with the single cliques; the maximum over all partitions is proved here by a bound on each community |
