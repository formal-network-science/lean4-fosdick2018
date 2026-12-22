# Fosdick, Larremore, Nishimura and Ugander 2018, in Lean

[![Lean Action CI](https://github.com/formal-network-science/lean4-fosdick2018/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-fosdick2018/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Bailey K. Fosdick, Daniel B. Larremore, Joel Nishimura and Johan Ugander (2018),
"Configuring Random Graph Models with Fixed Degree Sequences", SIAM Review 60, 315-355,
<https://doi.org/10.1137/16M1087175>, [arXiv:1608.00607](https://arxiv.org/abs/1608.00607). It belongs to the hub
[lean4-netsci-network-generation](https://github.com/formal-network-science/lean4-netsci-network-generation)
(Network generation), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

The configuration model is the uniform distribution over the graphs with given degrees. The paper shows that the name covers
several distributions: the graphs may or may not have self-loops and multiedges, and either the vertices are labeled or
the stubs, the ends of the edges. It proves that Markov chains of double edge swaps sample these spaces uniformly, and it
compares the spaces.

Every mathematical claim that the paper makes itself is stated and proved, and so are the results from the literature that it
uses. The numbered results are correct, up to graphs with fewer than two edges. Several claims in running text are false as printed;
each is proved in its closest correct form, with a counterexample to the printed one. The applications to data, the remarks on
computation, the results that the paper only quotes and the open questions are not formalized ([`REPORT.md`](docs/Fosdick2018/REPORT.md), Section 9).

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 1: the graph spaces, their labelings, Figure 1, stub matching | proved; three claims on self-loops and multiedges corrected (E1, E2) |
| Sections 2.1 to 2.3: stub-labeled spaces, Lemmas 2.3 to 2.11, Theorems 2.6 and 2.12, Algorithm 1 | proved; a footnote corrected (E3) |
| Section 2.4 and the supplement: vertex-labeled spaces, Lemmas 2.14 to 2.16, Theorem 2.17, Algorithms 2 and SM1 | proved; an example and labels of Figure 5 corrected (E4) |
| Section 2.5: mixing times | the comparison of the diameters, corrected (E5); the bounds that the paper quotes are not formalized |
| Section 3: rejection sampling, the Havel-Hakimi algorithm, loopy, connected and directed graphs, other models | proved; the exceptions for loopy graphs and the flipper chain corrected (E6, E7) |
| Section 4: the numbers of labelings, equations (1) to (4) | proved; two descriptions corrected (E9, E10); the remark on complexity is not formalized (E11) |
| Section 5: assortativity and modularity, equations (5) to (7) | the mathematical claims proved, the expected numbers of edges corrected (E12, E13); the data are not part of the formalization |

## Main results

All of these theorems are in the Challenge, [`palomar/Fosdick2018/Challenge.lean`](palomar/Fosdick2018/Challenge.lean).

| Paper | Lean | Statement |
| --- | --- | --- |
| Section 2.1 | [`isUniformSampler_of_doublyStochastic`](palomar/Fosdick2018/Challenge.lean#L502) | an irreducible and aperiodic chain with a doubly stochastic transition matrix converges to the uniform distribution, from every initial state |
| Theorem 2.6 | [`theorem2_6`](palomar/Fosdick2018/Challenge.lean#L540) | Algorithm 1 samples uniformly from the stub-labeled loopy multigraphs with given degrees |
| Theorem 2.12 | [`theorem2_12`](palomar/Fosdick2018/Challenge.lean#L579) | it samples uniformly from the stub-labeled simple graphs, and from the stub-labeled multigraphs |
| Lemma 2.16 | [`lemma2_16`](palomar/Fosdick2018/Challenge.lean#L649), [`swapsTo_mul_accept2`](palomar/Fosdick2018/Challenge.lean#L633) | the acceptance probabilities of Algorithm 2 make its transition matrix doubly stochastic |
| Theorem 2.17 | [`theorem2_17`](palomar/Fosdick2018/Challenge.lean#L658) | Algorithm 2 samples uniformly from the vertex-labeled simple graphs, multigraphs and loopy multigraphs |
| Algorithm SM1 | [`isUniformSampler_algorithm3_vertexSpace`](palomar/Fosdick2018/Challenge.lean#L681) | so does the algorithm of the supplement |
| Remarks in Sections 2.3 and 2.4 | [`isUniformSampler_algorithm1`](palomar/Fosdick2018/Challenge.lean#L587), [`isUniformSampler_algorithm2`](palomar/Fosdick2018/Challenge.lean#L672), [`isUniformSampler_algorithm3`](palomar/Fosdick2018/Challenge.lean#L689) | the algorithms sample uniformly from every subspace that the swaps connect |
| Section 3.2 | [`loopy_connected`](palomar/Fosdick2018/Challenge.lean#L755), [`loopy_disconnected_iff`](palomar/Fosdick2018/Challenge.lean#L764) | the degree sequences of simple graphs for which double edge swaps connect the loopy graphs without multiedges |
| Section 3.2 | [`isUniformSampler_triangleLoop_vertex`](palomar/Fosdick2018/Challenge.lean#L796), [`isUniformSampler_triangleLoop_stub`](palomar/Fosdick2018/Challenge.lean#L807) | with swaps of triangles and self-loops the algorithms sample these graphs uniformly for all degrees |
| Section 3.2 | [`connectedSpace_connected`](palomar/Fosdick2018/Challenge.lean#L817), [`isUniformSampler_connected`](palomar/Fosdick2018/Challenge.lean#L838) | the same for the connected simple graphs, multigraphs and loopy multigraphs, by double edge swaps |
| Equations (1) to (4) | [`equation1`](palomar/Fosdick2018/Challenge.lean#L850), [`equation2`](palomar/Fosdick2018/Challenge.lean#L855), [`equation3`](palomar/Fosdick2018/Challenge.lean#L861), [`equation4`](palomar/Fosdick2018/Challenge.lean#L868) | the number of stub labelings of a vertex-labeled graph |
| Section 1.2 | [`nonsimple_more_common`](palomar/Fosdick2018/Challenge.lean#L892), [`nonsimple_vastly_more_common`](palomar/Fosdick2018/Challenge.lean#L911) | graphs with self-loops or multiedges are more common among the vertex-labeled graphs, for some degree sequences by any factor |
| Section 5.2 | [`mean_assortativity`](palomar/Fosdick2018/Challenge.lean#L949) | the mean assortativity over the stub-labeled loopy multigraphs is `-1/(2M-1)` |
| Section 5.3 | [`stubExpectation_adjacency`](palomar/Fosdick2018/Challenge.lean#L970), [`mean_weight_simple`](palomar/Fosdick2018/Challenge.lean#L979) | the expected number of edges between two vertices is `k_i k_j / (2M - 1)` over the stub-labeled loopy multigraphs, and `k_i k_j / 2M` up to `O(1/M²)` over the simple graphs with bounded degrees |

All claims, those in running text included, are listed with their labels in
[`docs/Fosdick2018/paper_routes.tsv`](docs/Fosdick2018/paper_routes.tsv).

## What the audit found

| | Finding |
| --- | --- |
| E3 | Swaps that would create self-loops cannot be skipped in spaces of multigraphs: their number depends on the graph. The current graph must be sampled again, as Algorithm 1 does |
| E4 | The acceptance ratio quoted in the text for Algorithm SM1 lacks the added ones, `(w_uy + 1)(w_xv + 1)`, that the algorithm itself has |
| E12 | The expected number of edges between two vertices is `k_i k_j / (2M - 1)`, not `k_i k_j / 2M`, over the stub-labeled loopy multigraphs |
| E13 | The generic modularity (7) has the wrong expected value for two vertices of the same degree, and does not reduce to the modularity (6) |
| E6 | Loopy graphs without multiedges: the exceptions to connectivity must be read on the positive degrees, and double edge swaps do not always connect the connected ones |
| E7 | The flipper chain, as the text describes it, need not have a uniform stationary distribution; it has one when every path is proposed with the same probability in every graph |
| E2 | Bounded degrees do not make the stub-labeled graphs with self-loops or multiedges asymptotically few: that holds if and only if `∑ k_i (k_i - 1) = o(M)` |
| E1 | Self-loops alone, or multiedges alone, can be less common in the vertex-labeled space |

The full list is in [`REPORT.md`](docs/Fosdick2018/REPORT.md), Section 3. The proofs of the numbered results follow the paper's;
how they are organized differently is in Section 7 there.

## Trust

- `lake build` succeeds; the only `sorry`s are the Challenge's, by design. There is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library depends only on
  [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's proof cites; the
  differences, with their reasons, are in [`route_differences.tsv`](docs/Fosdick2018/route_differences.tsv).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and NanoDa, and the kernel checker con-ron
  accepts it too.
- The statements, the proofs and the findings were checked against the LaTeX source of the paper by AI agents independent of
  their writers. No person has reviewed the proofs.

## Dependencies

- [Mathlib](https://github.com/leanprover-community/mathlib4) `v4.37.0-rc1`.
- [lean4-markov-chains](https://github.com/vltanh/lean4-markov-chains), for the convergence of an irreducible and aperiodic
  chain to its stationary distribution.
- [lean4-peixoto2012](https://github.com/formal-network-science/lean4-peixoto2012), for the theorem that double edge swaps
  connect the simple graphs with given degrees.
- [lean4-netsci](https://github.com/formal-network-science/lean4-netsci) and
  [lean4-netsci-network-generation](https://github.com/formal-network-science/lean4-netsci-network-generation), the shared
  libraries of the collection.

## Palomar

The submission is in [`palomar/Fosdick2018/`](palomar/Fosdick2018):
[`Challenge.lean`](palomar/Fosdick2018/Challenge.lean), [`Solution.lean`](palomar/Fosdick2018/Solution.lean),
[`comparator.json`](palomar/Fosdick2018/comparator.json) and
[`formalization.yaml`](palomar/Fosdick2018/formalization.yaml). To run Comparator:

```sh
lake env lake comparator --config=palomar/Fosdick2018/comparator.json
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
| [`Fosdick2018/`](Fosdick2018) | the paper's library: `Defs` (the definitions of the Challenge), `Graph/` (loopy multigraphs, double edge swaps, stub labelings, paths of swaps), and `Section1/` to `Section5/` |
| [`Fosdick2018/Basic/`](Fosdick2018/Basic) | general mathematics: positive entries of matrix powers, sums over subsets |
| [`Fosdick2018/External/`](Fosdick2018/External) | the results that the paper cites, by source |
| [`palomar/Fosdick2018/`](palomar/Fosdick2018) | the Palomar submission |
| [`docs/Fosdick2018/`](docs/Fosdick2018) | the report, the credits, the routes of the proofs and their differences |
| [`scripts/`](scripts) | the audit of the axioms, the route check, the checks of the documents |

## Related work and credits

- The paper in the literature, with the earlier and later work on its questions:
  [`REPORT.md`](docs/Fosdick2018/REPORT.md), Section 10.
- Written by Claude Code (Claude Opus 5.6) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of
  The-Anh Vu-Le, who maintains it. Details in [`CREDITS.md`](docs/Fosdick2018/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
