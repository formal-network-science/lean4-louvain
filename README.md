# Louvain (Blondel, Guillaume, Lambiotte, Lefebvre 2008), in Lean

A Lean 4 formalization, in progress, of Blondel, Guillaume, Lambiotte, Lefebvre (2008), "Fast unfolding of communities in large networks", <https://doi.org/10.1088/1742-5468/2008/10/P10008>.

This paper belongs to the hub [lean4-netsci-community-detection](https://github.com/formal-network-science/lean4-netsci-community-detection) (Community detection), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

This page is rewritten when the formalization is done.

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## License

Apache-2.0: [LICENSE](LICENSE).
