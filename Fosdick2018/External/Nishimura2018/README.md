# Nishimura 2018

J. Nishimura, *The connectivity of graphs of graphs with self-loops and a given degree sequence*, Journal of Complex
Networks 6 (2018), 927-947, <https://arxiv.org/abs/1701.04888> (the paper's [nishimura2016sampling], under the title of
an earlier version).

[`Defs.lean`](Defs.lean) defines loopy graphs as finite sets of unordered pairs of vertices, with their degrees, their
double edge swaps and their triangle-loop swaps.

- **Double edge swaps and triangle-loop swaps**, [`TripleSwaps.lean`](TripleSwaps.lean),
  `External.Nishimura2018.connected_tripleSwaps`: for every degree sequence, any loopy graph is transformed into any
  other by double edge swaps and triangle-loop swaps.
- **Double edge swaps**, [`DoubleSwaps.lean`](DoubleSwaps.lean), `External.Nishimura2018.connected_doubleSwaps`: when
  the degrees are those of a simple graph, and the positive degrees are neither all `2` nor all `n - 1`, for `n` the
  number of positive degrees, double edge swaps are enough. The corollary of the source does not set aside the vertices
  of degree zero; its algorithm does.
- **Use in the paper**: Section 3.2, loopy graphs without multiedges.
- **Argument**: arguments of this formalization. The source classifies the graphs with the most self-loops that double
  edge swaps can reach. Here, the first theorem is an induction on the size of the symmetric difference of the two
  graphs, which uses Taylor's theorem once their self-loops agree. For the second, each triangle-loop swap is replaced by
  a sequence of double edge swaps that uses a suitable edge near the triangle
  ([`Emulation.lean`](Emulation.lean)). Such an edge exists by an inequality of Erdős–Gallai type
  when the degrees are those of a simple graph.
