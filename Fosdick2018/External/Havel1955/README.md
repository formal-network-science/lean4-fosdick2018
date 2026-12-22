# Havel 1955 and Hakimi 1962

V. Havel, *A remark on the existence of finite graphs* (Czech), Časopis pro pěstování matematiky 80 (1955), 477-480
(the paper's [havel1955remark]); S. L. Hakimi, *On realizability of a set of integers as degrees of the vertices of a
linear graph. I*, Journal of the Society for Industrial and Applied Mathematics 10 (1962), 496-506 (the paper's
[hakimi1962realizability]).

- **Statement**, [`Basic.lean`](Basic.lean), `External.Havel1955.graphical_iff_reduce`: the degrees `k` are those of a
  simple graph if and only if, for a vertex `v` and `k_v` other vertices of the largest degrees, these have positive
  degrees, and the degrees that remain after `v` is joined to them are those of a simple graph.
  `External.Havel1955.Graphical.exists_run`: from the degrees of a simple graph, the algorithm runs to its end.
- **Use in the paper**: Section 3.1, where the algorithm provides the initial graph of a Markov chain.
- **Argument**: the exchange argument, which is Havel's (his Theorem 3). Among the simple graphs with the degrees `k`,
  one in which `v` has the most neighbours among the chosen vertices has them all. The vertex `v` is arbitrary here, a form
  usually credited to D. J. Kleitman and D. L. Wang (1973). Havel (Theorem 4) takes a vertex of the smallest degree, and
  Hakimi (Theorem 5) one of the largest. Hakimi's proof of necessity leaves out the exchange.
