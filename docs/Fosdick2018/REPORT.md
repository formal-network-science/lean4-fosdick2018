# Audit of the paper and the formalization

Paper: B. K. Fosdick, D. B. Larremore, J. Nishimura and J. Ugander, *Configuring random graph models with fixed
degree sequences*, SIAM Review 60 (2018), 315-355, <https://doi.org/10.1137/16M1087175>,
[arXiv:1608.00607v3](https://arxiv.org/abs/1608.00607v3). The audit was made against the LaTeX source of that arXiv
version, whose appendix is the supplementary material of the published paper. Section, result, equation and
figure numbers are the paper's. "l. 263" is a line of the main LaTeX file. Claims without a number are named by the
labels of [`paper_routes.tsv`](paper_routes.tsv).

Status of the formalization:

- Every mathematical claim that the paper makes itself is stated and proved: the numbered results, the displayed formulas, the
  algorithms, the figures that show graphs and swaps, and the claims in running text, footnotes and the supplementary
  material. Section 9 lists what is left out, the results that the paper only quotes included.
- The numbered results and the three algorithms are correct, up to graphs with fewer than two edges (Section 4) and a missing
  "continue" in Algorithm SM1 (E15). Several claims in running text are false as
  printed. Each is proved in its closest correct form, with a counterexample to the printed one (Section 3).
- The results of other works that the paper uses are proved (Section 2).
- The proofs of the numbered results follow the paper's (Section 7).
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of the
  library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The Challenge, [`palomar/Fosdick2018/Challenge.lean`](../../palomar/Fosdick2018/Challenge.lean), restates the main results in Mathlib's vocabulary. Comparator
  accepts the Solution.

## 1. Summary

| Kind | Findings |
| --- | --- |
| False claims in running text | E1: self-loops and multiedges "always more common" in vertex-labeled graphs. E2: nonsimple graphs asymptotically few for degrees of bounded growth. E3: the number of swaps that create self-loops. E5: the diameter "always smaller". E6: which spaces of loopy graphs, and of connected loopy graphs, are connected. E7: the stationary distribution of the flipper chain |
| Wrong formulas | E4: the acceptance ratio quoted in Section 2.4 and labels of Figure 5. E12: the expected number of edges, printed `k_i k_j / 2M`, correct `k_i k_j / (2M - 1)`. E13: equation (7) for two vertices of the same degree |
| Imprecise claims | E8: what a degree-degree matrix determines. E9: "only for simple graphs". E10: the description of `\|Aut(G)\|`. E14: "the eight graph spaces" of the conclusions |
| Gap | E11: the complexity of sampling unlabeled graphs |
| Missing hypotheses | Section 4: vertices of degree zero in E6 and E8; at least two edges in Theorems 2.6 and 2.12 for the random walk |
| Redundant hypotheses | Section 5 |
| Use of cited results | correct, except the consequence drawn from Bollobás (E2), the theorem on the exceptions for loopy graphs and the one on connected graphs when it is read for loopy graphs (E6), the reconstruction of the degrees from a degree-degree matrix, which misses the vertices of degree zero (E8), and the flipper chain (E7) (Section 2) |
| Typos | E15 |

The main line of the paper stands: the three conditions of Section 2.1, all the lemmas and theorems of Section 2,
the three algorithms, and the enumerations of Section 4. The findings that change a number that a reader may use are
E12 and E13: they matter for modularity on small networks, and on networks in which many vertices have the same
degree. Whoever implements the chains should also note E3 (swaps that would create self-loops must keep the current
graph, not be skipped, when multiedges are allowed) and E4 (the acceptance ratio).

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem | Argument |
| --- | --- | --- | --- | --- |
| double edge swaps connect the simple graphs with given degrees | Lemma 2.11 | Taylor 1981, and the other works that the lemma names | [`External.Taylor1981.switching_connected`](https://github.com/formal-network-science/lean4-peixoto2012/blob/3cc24a9f07591f6a3145a044a63b229dfe99e604/Peixoto2012/External/Taylor1981/Basic.lean#L315) | the theorem of [lean4-peixoto2012](https://github.com/formal-network-science/lean4-peixoto2012), by an exchange argument |
| they connect the connected simple graphs with given degrees | Section 3.2 | Taylor 1981; Bienstock and Günlük 1994 | [`External.Taylor1981.connected_switching_connected`](../../Fosdick2018/External/Taylor1981/Connected.lean#L635) | an argument of this formalization: induction on the number of vertices, at a vertex of the smallest degree |
| they connect the simple directed graphs with given in- and out-degrees, together with the reversals of directed triangles | Section 3.2 | Rao, Jana and Bandyopadhyay 1996; Kleitman and Wang 1973; LaMar 2011 | [`External.Rao1996.switching_reversal_connected`](../../Fosdick2018/External/Rao1996/Directed.lean#L389) | an argument of this formalization: closed walks in the difference of the adjacency matrices |
| the Havel-Hakimi algorithm | Section 3.1 | Havel 1955; Hakimi 1962 | [`External.Havel1955.graphical_iff_reduce`](../../Fosdick2018/External/Havel1955/Basic.lean#L228), [`External.Havel1955.Graphical.exists_run`](../../Fosdick2018/External/Havel1955/Basic.lean#L266) | Havel's exchange argument, at an arbitrary vertex |
| double edge swaps connect the loopy graphs whose degrees are those of a simple graph, apart from two exceptions | Section 3.2 | Nishimura 2018 | [`External.Nishimura2018.connected_doubleSwaps`](../../Fosdick2018/External/Nishimura2018/DoubleSwaps.lean#L279) | an argument of this formalization: each triangle-loop swap is replaced by double edge swaps, with an inequality of Erdős-Gallai type |
| double edge swaps and triangle-loop swaps connect the loopy graphs | Section 3.2 | Nishimura 2018 | [`External.Nishimura2018.connected_tripleSwaps`](../../Fosdick2018/External/Nishimura2018/TripleSwaps.lean#L260) | an argument of this formalization: induction on the size of the symmetric difference |

The statements were compared with those of Havel (Theorem 4, at a vertex of the smallest degree), of Hakimi (Theorem 5,
at one of the largest) and of Nishimura ([arXiv:1701.04888](https://arxiv.org/abs/1701.04888)). Taylor's work was read in its
abstract only, which states the connectivity "in the context of simple graphs, multigraphs and pseudographs". Those of Bienstock and
Günlük, of Rao and coauthors, of Kleitman and Wang and of LaMar were not consulted: the statements are those that the paper uses.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| an irreducible and aperiodic Markov chain on a finite set converges to its unique stationary distribution | Section 2.1 | [`existsUnique_isStationary`](../../Fosdick2018/Section2/GraphOfGraphs.lean#L194), from [`MarkovChain.exists_isStationary`](https://github.com/vltanh/lean4-markov-chains/blob/0b2fef5ed2b7a675eba63ae77f493dd18f78d25d/MarkovChains/Stationary/Basic.lean#L43), [`MarkovChain.tendsto_pow_apply`](https://github.com/vltanh/lean4-markov-chains/blob/0b2fef5ed2b7a675eba63ae77f493dd18f78d25d/MarkovChains/Convergence/Basic.lean#L44) and [`MarkovChain.IsStationary.eq_of_isIrreducible`](https://github.com/vltanh/lean4-markov-chains/blob/0b2fef5ed2b7a675eba63ae77f493dd18f78d25d/MarkovChains/Stationary/Basic.lean#L75) of [lean4-markov-chains](https://github.com/vltanh/lean4-markov-chains) |
| the orbit and stabilizer count behind `n! / \|Aut(G)\|` | Section 4 | [`card_iso`](../../Fosdick2018/Section4/Unlabeled.lean#L62) |

### Claims that the paper takes from other works, proved in the paper's library

| Claim | Where | Source named by the paper | Theorem | Argument |
| --- | --- | --- | --- | --- |
| double edge swaps connect the connected multigraphs, with or without self-loops | Section 3.2 | Taylor 1981; Bienstock and Günlük 1994 | [`swapsWithin_connected_multigraph`](../../Fosdick2018/Section3/ConnectedMultigraphs.lean#L517) | an argument of this formalization: a common connected set of edges grows until it reaches every vertex |
| the space with at most one self-loop at each vertex is connected, the one with single edges between distinct vertices is not, for some degree sequences | Section 2.4, footnote | Nishimura | [`swapsWithin_singleLoops`](../../Fosdick2018/Section2/Remarks.lean#L371), [`not_swapsWithin_singleEdges`](../../Fosdick2018/Section2/Remarks.lean#L467) | arguments of this formalization |
| graphs with a fixed number of triangles can be disconnected for swaps of three or four edges | Section 3.4 | Nishimura 2017 | [`triangles_disconnected`](../../Fosdick2018/Section3/OtherModels.lean#L665) | the example of the source, with eight vertices and four triangles, with a proof in place of its enumeration |
| for bounded degrees the erased model deletes `O(1)` edges | Section 3.4 | Molloy and Reed 1995 | [`expected_deletions_le`](../../Fosdick2018/Section3/OtherModels.lean#L287) | the mean numbers of self-loops and of pairs of parallel edges |
| for simple graphs with bounded degrees, `E[A_ij] ≈ k_i k_j / 2M` | Section 5.3 | Newman 2010 | [`mean_weight_simple`](../../Fosdick2018/Section5/Modularity.lean#L467) | switchings, with an error of order `1/M²` |
| the expected degrees of the Chung-Lu model | Section 3.4 | Chung and Lu 2002 | [`chungLu_expected_degree`](../../Fosdick2018/Section3/OtherModels.lean#L119) | direct computation |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Bollobás 1980, the enumeration of simple graphs | Section 1.3 | the consequence that the paper states, few nonsimple graphs for degrees of bounded growth, does not hold (E2) |
| Taylor 1981 and others, simple graphs | Lemma 2.11 | correct |
| Taylor 1981; Bienstock and Günlük 1994, connected graphs | Section 3.2 | correct for simple graphs, multigraphs and loopy multigraphs; "any connected graph" does not include the loopy graphs without multiedges (E6) |
| Kleitman and Wang 1973; Rao et al. 1996; LaMar 2011, directed graphs | Section 3.2 | correct for simple directed graphs: the reversal is needed ([`directed_triangle`](../../Fosdick2018/Section3/OtherModels.lean#L55)) and is enough ([`directed_connected`](../../Fosdick2018/Section3/OtherModels.lean#L75)) |
| Havel 1955; Hakimi 1962 | Section 3.1 | correct |
| Nishimura 2018, loopy graphs | Section 3.2 | the exceptions are stated for all degrees, and fail with vertices of degree zero; the corollary of the source has the same omission (E6) |
| Nishimura 2018, a modification of Algorithms 1 and 2 with triangle-loop swaps | Section 3.2 | correct with symmetric proposals ([`IsTriangleLoopSwap`](../../palomar/Fosdick2018/Challenge.lean#L308)), as formalized. In the stub-labeled algorithm of the arXiv version of the source, three self-loops become one of eight triangles and a triangle becomes three self-loops in one way, so that the step is not symmetric. The algorithm there serves both labelings, and applies the factor `1/2` for a swap with a self-loop to the stub-labeled graphs, which do not need it, instead of the vertex-labeled ones, which do |
| Feder et al. 2006, the flipper chain | Section 3.2 | does not hold for the chain as the paper describes it (E7) |
| Molloy and Reed 1995, the erased model | Section 3.4 | correct; the conclusions also cite the work for "widely known asymptotic conditions" under which nonsimple graphs are few (E2) |
| Nishimura 2017, graphs with a fixed number of triangles | Section 3.4 | correct |
| Chung and Lu 2002 | Section 3.4 | correct |
| Stanton and Pinar 2012, degree-degree matrices | Section 3.4 | the matrix determines the positive degrees only (E8) |
| Newman 2010, the expected number of edges in simple graphs | Section 5.3 | correct as an approximation, with a relative error of order `1/M` (E12) |

The other citations give context: the history of the models, the applications, the software, the mixing times,
the direct samplers with importance weights, and the data.

## 3. Errors and gaps in the paper

Each item quotes the LaTeX source. The numbers were computed by enumeration of all matchings of the stubs, and most of
them are also theorems of the library, as the items say. `V` and `S` stand for the vertex-labeled and the
stub-labeled loopy multigraphs with the degree sequence in question.

### E1. Self-loops and multiedges in vertex-labeled graphs (Section 1.2, l. 79)

"As we will show in Section 4, self-loops and multiedges are always more common in vertex-labeled graphs." This
is true for the two together: the proportion of graphs that are not simple is at least as large in `V` as in `S`, and
larger when the degree sequence has both simple graphs and others ([`nonsimple_more_common`](../../Fosdick2018/Section4/Enumeration.lean#L504)). For the degrees `{n,1,…,1}` with `n` ones
the odds against a simple graph in `V` exceed those in `S` by any factor when `n` is even and large ([`nonsimple_vastly_more_common`](../../Fosdick2018/Section4/Odds.lean#L121)), which is
the sense in which the sentence goes on: "for many degree sequences they are vastly more common". The comparison is of the odds: for these
degrees the proportion of nonsimple graphs tends to one in both spaces. The first claim is false for each of the two
alone.

| Degrees | Graphs with | in `V` | in `S` | Lean |
| --- | --- | --- | --- | --- |
| `{3,3}` | a self-loop | 1/2 | 9/15 | [`loops_less_common`](../../Fosdick2018/Section4/Enumeration.lean#L602) |
| `{2,2}` | a multiedge | 1/2 | 2/3 | [`multiedges_less_common`](../../Fosdick2018/Section4/Enumeration.lean#L622) |

The reason is that a self-loop divides the number of stub labelings by `2`, and a multiedge of multiplicity `w` by `w!`: either kind of
graph may have more labelings than the other. For `{3,3}` they are 9 for the graph with self-loops and 6 for the one with a triple edge, and for `{2,2}` they are
1 and 2. Section 4 of the paper shows only that both
numbers are smaller than for a simple graph.

### E2. Nonsimple graphs for degrees of bounded growth (Section 1.3, ll. 96 and 98; Section 6, l. 683)

The paper says that Bollobás "assumed that the degrees of all vertices did not grow too quickly, relative to the size
of the graph, and then showed that the number of stub-labeled graphs with self-loops and/or multiedges was
asymptotically small relative to the number of stub-labeled simple graphs", and that many analyses assume
"adequately bounded growth" for this purpose. The conclusions refer to "widely known asymptotic conditions" for it. No bound on the
degrees that allows degree two is enough. When all degrees are `2`, at least one stub-labeled graph in three is not simple, whatever the number of
vertices ([`nonsimple_not_small`](../../Fosdick2018/Section1/Asymptotics.lean#L378)). For `k`-regular graphs the proportion of simple graphs tends to `e^{-(k²-1)/4}` (McKay and
Wormald, *Combinatorica* 11 (1991), 369-382, abstract), which is `0.472` for `k = 2`.

The proportion of nonsimple graphs tends to zero if and only if `∑ k_i (k_i - 1) / M` does ([`nonsimple_small_iff`](../../Fosdick2018/Section1/Asymptotics.lean#L358)). Almost all edges then
join two vertices of degree one. The rest of the paper's
sentence, that "for any finite degree sequence the number of non-simple graphs can represent a
substantial fraction of the graph space", also holds in the limit.

### E3. Swaps that create self-loops (Section 2.3, footnote, l. 263)

"In spaces featuring graphs without self-loops, each graph will have exactly `∑ C(k_i, 2)` swaps that could create self-loops;
thus regularity is preserved if swaps that create self-loops either resample the current graph or are all ignored
as possible swaps." This is true for simple graphs ([`ncard_swaps_creating_loops_simple`](../../Fosdick2018/Section2/Remarks.lean#L264),
[`ncard_swaps_without_loops_simple`](../../Fosdick2018/Section2/Remarks.lean#L337)). For multigraphs the number is `∑ C(k_i, 2) - ∑ C(w_ij, 2)`
([`ncard_swaps_creating_loops`](../../Fosdick2018/Section2/Remarks.lean#L243)): the swap of two parallel edges into two self-loops is counted at both ends. With the
degrees `{2,2,1,1}` it is `1` for the multigraph with a double edge and `2` for the others
([`loop_swaps_not_constant`](../../Fosdick2018/Section2/Remarks.lean#L310)), and ignoring these swaps gives a graph of graphs that is not regular
([`not_isRegularDigraph_ignoring_loops`](../../Fosdick2018/Section2/Remarks.lean#L348)). The definition of the graph of graphs in the text, with a self-loop for each swap that leaves
the space, is not affected.

### E4. The rates of Algorithm SM1 (Section 2.4, Figure 5 and l. 424)

The example in the text says that the algorithm of the supplementary material accepts the swap of `(u,v)` and `(x,y)` to `(u,y)` and
`(x,v)` with probability `min(1, w_uy w_xv / (w_uv w_xy))`. With this ratio, a swap to edges that are not there would never be
accepted. The number of reverse swaps is counted after the swap, and in the weights of the original graph it is
`(w_uy + 1)(w_xv + 1)`, as the supplementary material has it ([`accept3_eq`](../../Fosdick2018/Section2/Algorithm3.lean#L87)).

In three parts of Figure 5, in the arXiv version and in the published one (p. 333), labels name vertices that are not in the drawing, or miscount:

| Part of the figure | Printed | Correct |
| --- | --- | --- |
| three vertices `u`, `x`, `v` | `w_ux w_uy`, `2 w_xx w_uy` | `w_ux w_xv`, `2 w_xx w_uv` |
| two vertices `u`, `x` | `w_uv (w_uv - 1) / 2`, `2 w_uu w_vv` | `w_ux (w_ux - 1) / 2`, `2 w_uu w_xx` |
| one vertex | `w_uu w_uu` | `w_uu (w_uu - 1)`, two swaps for each pair of self-loops |

With the corrected labels the figure is right for all positions of the vertices ([`ncard_swaps_at`](../../Fosdick2018/Section2/Algorithm2.lean#L45)). The supplementary algorithm itself has the correct numbers ([`swapsTo_swap`](../../Fosdick2018/Section2/Algorithm3.lean#L49), [`algorithm3_apply`](../../Fosdick2018/Section2/Algorithm3.lean#L250)).

### E5. The diameters of the graphs of graphs (Section 2.5, l. 464)

The diameter of the vertex-labeled graph of graphs "is necessarily always smaller than the corresponding stub-labeled graph of
graphs". It is at most as large ([`ediam_swapGraph_le`](../../Fosdick2018/Section2/Remarks.lean#L496)), and the two can be equal: both are `1` for the degrees
`{2,1,1}`, with two vertex-labeled and three stub-labeled graphs ([`ediam_swapGraph_eq`](../../Fosdick2018/Section2/Remarks.lean#L513)).

### E6. Connectivity of the spaces of loopy graphs (Section 3.2, ll. 495 and 497)

"[T]he space of loopy graphs is connected for any degree sequence that can wire a simple graph and is neither the
degree sequence of a path, `{2,2,...,2}`, nor that of a clique, `{n-1,n-1,...,n-1}`."

- The vertices of degree zero must be set aside. The degrees `{2,2,2,0}` are those of a simple graph and are not constant, and the
  space is not connected ([`loopy_disconnected_zero`](../../Fosdick2018/Section3/Loopy.lean#L348)). The corresponding corollary of Nishimura (2018) has the same omission,
  and so has its algorithm, which counts only the vertices of positive degree but compares all the degrees.
- The degree sequence `{2,2,...,2}` is that of a cycle, not of a path.

With `n` the number of positive degrees, the statement holds ([`loopy_connected`](../../Fosdick2018/Section3/Loopy.lean#L111)), and for `n ≥ 3` the two exceptions are
exactly the degree sequences of simple graphs for which the space is not connected, with either labeling ([`loopy_disconnected_iff`](../../Fosdick2018/Section3/Loopy.lean#L334)).
The restriction to the degrees of simple graphs is needed: no simple graph has the degrees `{5,3,3,3}`, and their space of loopy graphs is not
connected either ([`loopy_disconnected_nongraphical`](../../Fosdick2018/Section3/Loopy.lean#L362)).

The next paragraph of the paper says that "double edge swaps can rewire any connected graph to any other with the same degree
sequence", and concludes that the algorithms sample uniformly from "connected graphs with a prescribed degree sequence". This holds for simple graphs,
multigraphs and loopy multigraphs ([`connectedSpace_connected`](../../Fosdick2018/Section3/ConnectedGraphs.lean#L54), [`isUniformSampler_connected`](../../Fosdick2018/Section3/ConnectedGraphs.lean#L99)). It is false for loopy graphs without
multiedges: with the degrees `{3,3,1,1}` there are two connected ones, with the edges `{01,02,03,11}` and
`{00,01,12,13}`, and no double edge swap leads from one to the other ([`connectedSpace_loopy_eq`](../../Fosdick2018/Section3/ConnectedGraphs.lean#L67), [`connected_loopy_disconnected`](../../Fosdick2018/Section3/ConnectedGraphs.lean#L78)).

### E7. The stationary distribution of the flipper chain (Section 3.2, l. 507)

The paper defines the `k`-Flipper chain as one that "selects length-`k` paths uniformly at random" and swaps the ends,
and says of the chain that also uses an occasional bowtie swap: "This chain has a uniform stationary distribution". The
number of paths of three edges depends on the graph, so a uniform choice among them does not give symmetric transitions. On the
six connected simple graphs with the degrees `{3,2,2,2,1}` these numbers are `4` for three graphs and `6` for the others, and the
uniform distribution is not stationary ([`flipper_not_uniform`](../../Fosdick2018/Section3/ConnectedGraphs.lean#L291)). The paper does not define the bowtie swap. Read as a swap in two triangles that share a vertex, it does not apply to
these graphs, which have five edges; and the failure for the 3-Flipper swaps alone does not depend on this reading.
The transitions are symmetric when every path is proposed with the same probability in every graph, for
example when four vertices are drawn at random and the graph is kept if they are not, in this order, a path, or if the swap leaves the space. The uniform distribution is then
stationary, also with occasional steps of another chain that has a doubly stochastic matrix ([`flipper_uniform`](../../Fosdick2018/Section3/ConnectedGraphs.lean#L362)).

### E8. Degree-degree matrices (Section 3.4, footnote and l. 531)

"A graph with a given degree-degree matrix also has a fixed degree sequence, which can be easily reconstructed from the
degree-degree matrix." This holds for the positive degrees ([`degreeMatrix_row`](../../Fosdick2018/Section3/OtherModels.lean#L440)). The number of vertices of degree zero is not
determined ([`degreeMatrix_zero`](../../Fosdick2018/Section3/OtherModels.lean#L471)). The same paragraph says that in a connected graph of more than three vertices no edge joins two vertices of degree one. This is true, and already holds for more than two vertices ([`degreeMatrix_one_one`](../../Fosdick2018/Section3/OtherModels.lean#L483)).

### E9. "Only for simple graphs" (Section 4, l. 550)

The paper says that for simple graphs, "and only for simple graphs", "the relative sizes of the isomorphism classes are the same in the
vertex-labeled and stub-labeled spaces". Among the kinds of graphs this is right: a graph that is not simple has fewer labelings than a simple
graph ([`numLabelings_le`](../../Fosdick2018/Section4/Enumeration.lean#L387)). It is not right for each degree sequence: none of the three multigraphs with the degrees
`{4,2,2,2}` is simple, and each has `96` stub labelings ([`numLabelings_constant_not_simple`](../../Fosdick2018/Section4/Enumeration.lean#L643)).

### E10. The automorphism group (Section 4, l. 569)

"`p_simple(G) = n!/|Aut(G)|`, where `|Aut(G)|` is the size of the automorphism group of `G`, i.e. the number of distinguishable vertex
graph labelings." The formula is right ([`card_iso`](../../Fosdick2018/Section4/Unlabeled.lean#L62)). The number of distinguishable labelings is `n!/|Aut(G)|`, not `|Aut(G)|`. In a space with a fixed degree sequence, where
the vertices are labeled with their degrees, the number of vertex-labeled graphs of a class is `∏ n_d! / |Aut(G)|`, with `n_d`
the number of vertices of degree `d` ([`card_iso_degrees`](../../Fosdick2018/Section4/Unlabeled.lean#L75)). For the simple graph in Figure 1, a path on four vertices, `n!/|Aut(G)|` is `12`, and `2` of these graphs have the
degrees `{2,2,1,1}`.

### E11. The complexity of sampling unlabeled graphs (Section 4, l. 571)

A uniform sampler of unlabeled graphs "would furnish a way to count `|Aut(G)|`, and thus must take at least
quasipolynomial time (unless graph isomorphism is in the complexity class P)". The conclusion does not follow. That the best known
algorithm for graph isomorphism is quasipolynomial is an upper bound; if the problem is not in P, no lower bound beyond
"not polynomial" is implied. How a sampler would give the number `|Aut(G)|` for a prescribed graph `G` is not shown either. This is a remark on
complexity, and it is not formalized (Section 9).

### E12. The expected number of edges (Section 5.3, l. 634)

"[T]he expected number of edges between any two vertices `i` and `j` [...] would be `E[A_ij | k] = k_i k_j / 2M`." Over the stub-labeled loopy
multigraphs it is `k_i k_j / (2M - 1)` for `i ≠ j`, and `E[A_ii] = k_i (k_i - 1) / (2M - 1)`, with a self-loop counted twice in `A_ii`
([`stubExpectation_adjacency`](../../Fosdick2018/Section5/Modularity.lean#L22)). The value of the paper is the usual approximation, with the relative error `1/2M` for `i ≠ j`
([`stubExpectation_adjacency_sub`](../../Fosdick2018/Section5/Modularity.lean#L63)). The footnote says that the expectations over the Chung-Lu model and over the stub-labeled loopy
multigraphs "are identical under a mild assumption on the skew of the degree distribution", although it calls `k_i k_j / 2M` an estimate. They are not identical: in the Chung-Lu model the expected number is exactly
`k_i k_j / 2M` ([`chungLu_expected_edge`](../../Fosdick2018/Section3/OtherModels.lean#L157)). The assumption that the footnote names is the one under which that model is defined.

The end of the footnote is right: for other spaces the Chung-Lu value cannot be used. For the two vertices of degree one of `{2,2,1,1}`
it is `1/6`, and the expected numbers are `1/5` in `S`, `1/3` in `V`, and `0` for simple graphs ([`chungLu_other_spaces`](../../Fosdick2018/Section5/SimpleModularity.lean#L136)).

### E13. The generic modularity (Section 5.3, equation (7), l. 646)

The paper rewrites "the expected number of edges between two vertices of degree `k` and `k'` as `E[C_{k,k'}] / n_k n_k'`", where
`E[C_{k,k'}]` is "the expected number of edges between all vertices of degrees `k` and `k'`". This is right for `k ≠ k'` ([`mean_weight_eq_degreeClassEdges`](../../Fosdick2018/Section5/Modularity.lean#L248),
[`mean_weight_eq_degreeClassEdges_stub`](../../Fosdick2018/Section5/Modularity.lean#L264)). For `k = k'` there are `n_k (n_k - 1)/2` pairs of vertices, not `n_k²`, and in a space without self-loops the expected number of edges
between two vertices is `E[C_{k,k}]` divided by this number ([`mean_weight_eq_degreeClassEdges_self`](../../Fosdick2018/Section5/Modularity.lean#L281)). The printed term is less than
half of it.

As a consequence, equation (7) does not reduce to equation (6). With all vertices in one group, the modularity (6) is zero,
as it should be, and (7) is the expected number of the edges between vertices of equal degrees, divided by `2M`
([`modularityGeneric_const`](../../Fosdick2018/Section5/Modularity.lean#L318)). For a regular graph this is `1/2`. When `C_{k,k}` counts each edge twice, as the sum of the entries of `A`
over the pairs of vertices of degree `k` does ([`sum_adjacency_class`](../../Fosdick2018/Section5/Modularity.lean#L307)), one group has modularity zero again, but (7) still differs from (6): it spreads the expected
self-loops of a degree over all pairs of vertices of that degree. For the degrees `{3,3,2,2}`, the graph with the edge `01` and a self-loop at each vertex, and the
groups `{0,1}` and `{2,3}`, equation (6) gives `12/25`, and (7) over the stub-labeled loopy multigraphs gives `23/30`, or `8/15` with the
double count ([`modularityGeneric_double`](../../Fosdick2018/Section5/Modularity.lean#L417)). The
paper does not say which convention the computations of Figure 9 use.

### E14. "The eight graph spaces" (Section 6, l. 685)

The conclusions say that the three algorithms "can be used to generate graphs uniformly from the eight graph spaces
discussed". For the two spaces of loopy graphs without multiedges this contradicts Section 3.2, by which double edge swaps do not connect
them for some degree sequences. It holds for the degree sequences of simple graphs, with the exceptions of E6 ([`isUniformSampler_loopy`](../../Fosdick2018/Section3/Loopy.lean#L398)), and for every degree sequence with
triangle-loop swaps ([`isUniformSampler_triangleLoop_vertex`](../../Fosdick2018/Section3/Loopy.lean#L551), [`isUniformSampler_triangleLoop_stub`](../../Fosdick2018/Section3/Loopy.lean#L592)).

### E15. Small gaps in proofs, and typos

| Proof | Gap | Repair |
| --- | --- | --- |
| Lemma 2.4, l. 231 | when the edge `(u,v)` to create is a self-loop, `u = v`, there must be two different edges `(u,x)` and `(u,y)` to swap | the degree of `u` gives two ends of edges, and none of these edges is a self-loop ([`exists_pair_le_sub`](../../Fosdick2018/Graph/Paths.lean#L87)) |
| Lemma 2.9, l. 280 | a graph of graphs without rejected swaps "has the exact same structure" as that of the loopy multigraphs | it is the same graph because the latter is connected, by Lemma 2.4 ([`eq_stubSpace_of_no_rejected`](../../Fosdick2018/Section2/Aperiodic.lean#L75)); for degrees less than two, the paper's example, the spaces are equal ([`stubSpace_eq_of_degree_lt_two`](../../Fosdick2018/Section2/Aperiodic.lean#L184)) |

| Place | Printed | Correct |
| --- | --- | --- |
| l. 72 | "each vertex is distinctly labeled by the set of labeled stubs attached to it" | vertices of degree zero have no stubs |
| l. 329, proof of Lemma 2.14 | "from `𝒢^stub_{l,m}`, `𝒢^vert_m`, and `𝒢^stub_s`" | `𝒢^stub_m` |
| l. 483 | "until a simple an admissible graph is returned" | "until an admissible graph is returned" |
| Algorithm SM1, l. 714 | "resample current graph", with no "continue" | the rest of the step is skipped, as in the other cases |

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Theorems 2.6 and 2.12, for the random walk on the graph of graphs | the graphs have at least two edges | `{1,1}`: one graph, no swap, and no step for the walk | `2 ≤ numEdges k` for the walk in [`theorem2_6`](../../Fosdick2018/Section2/Algorithm1.lean#L131) and [`theorem2_12`](../../Fosdick2018/Section2/Algorithm1.lean#L152); [`algorithm1`](../../palomar/Fosdick2018/Challenge.lean#L232) stays at a graph with fewer than two edges, and has the property for all degrees that have such graphs |
| Section 3.2, loopy graphs | the exceptions are read on the positive degrees | `{2,2,2,0}` (E6) | in [`loopy_connected`](../../Fosdick2018/Section3/Loopy.lean#L111) |
| Section 3.4, footnote on degree-degree matrices | no vertex has degree zero | the graph with one edge, on two and on three vertices (E8) | [`degreeMatrix_row`](../../Fosdick2018/Section3/OtherModels.lean#L440) is about each degree `d ≥ 1` |
| Section 5.1, equation (5) | the degrees at the stubs are not all equal | a regular graph: the variance is zero | in [`mean_assortativity`](../../Fosdick2018/Section5/Assortativity.lean#L200); the identity [`assortativity_eq_pearson`](../../Fosdick2018/Section5/Assortativity.lean#L101) holds in every case, with the convention that a quotient by zero is zero |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Lemmas 2.9 and 2.15 | the kind of the graphs: simple graphs, multigraphs or loopy multigraphs | left out in the library, where the lemmas hold for loopy graphs too; kept in the Challenge |
| Section 5.3, `E[A_ij] ≈ k_i k_j / 2M` for simple graphs that are "sufficiently large, sufficiently sparse" | sparsity beyond a bound on the degrees: with the bound the error is at most `C/M²`, for every number of edges `M` | [`mean_weight_simple`](../../Fosdick2018/Section5/Modularity.lean#L467) assumes only the bound |
| Section 5.3, footnote | `max k_i k_j / ∑ k_l ≤ 1`, for the formula of the expected number of edges in the Chung-Lu model | left out in [`chungLu_expected_edge`](../../Fosdick2018/Section3/OtherModels.lean#L157); it is needed for the weights to be probabilities, in [`chungLu_expected_degree`](../../Fosdick2018/Section3/OtherModels.lean#L119) |
| Section 3.4 | "more than three vertices", for the edges between vertices of degree one | more than two in [`degreeMatrix_one_one`](../../Fosdick2018/Section3/OtherModels.lean#L483) |

## 6. How the formalization reads the paper

- **Graphs.** A loopy multigraph on the vertices `V` is a finite multiset of unordered pairs of elements of `V`, a self-loop
  being a pair of equal elements ([`LoopyMultigraph`](../../palomar/Fosdick2018/Challenge.lean#L48)). [`Kind`](../../palomar/Fosdick2018/Challenge.lean#L61) lists the four kinds: simple graphs, loopy graphs, multigraphs
  and loopy multigraphs. `weight G i j` is `w_ij`, so that a self-loop counts once in `w_ii`, and the adjacency
  matrix has `A_ii = 2 w_ii`, the convention of modularity. Section 1.1 of the paper leaves this choice open.
- **Stubs.** `Stub k` has `k i` stubs at each vertex `i`. A stub-labeled graph is a perfect matching of the stubs, that is, a
  loopy multigraph on `Stub k` in which every degree is one; [`unlabel`](../../palomar/Fosdick2018/Challenge.lean#L105) forgets the labels. The degree sequence `k` is a function on
  the vertices: in `vertexSpace κ k`, vertex `i` has degree `k i`.
- **Double edge swaps.** `IsSwap G H` says that `H` arises from `G` when two edges `(u,v)` and `(x,y)` are replaced by
  `(u,x)` and `(v,y)`. On stub-labeled graphs each graph has `M (M - 1)` swaps, with different results ([`ncard_isSwap`](../../Fosdick2018/Section2/Regular.lean#L17)).
- **The graph of graphs** is a matrix of natural numbers, the numbers of directed edges. Its self-loops count the swaps
  that would leave the space. It is regular when all its row sums and column sums are equal, strongly connected and
  aperiodic as usual, the period being the greatest common divisor of the lengths of all its closed walks. In the graph of vertex-labeled
  graphs the number of edges from `G` to `H` is the number of swaps from the stub-labeled graphs of `G` to those of `H`, so that its self-loops
  also count the swaps within a stub-isomorphism class.
- **Nonempty spaces.** The lemmas on aperiodicity and the theorems on the samplers suppose that some graph of the kind has the given degrees.
- **"Trivially aperiodic".** A space whose graphs have a single edge has one element and no swap. Lemmas 2.5, 2.9 and
  2.15 are stated as a pair: the graph of graphs is aperiodic when there are at least two edges, and otherwise the space
  has one element.
- **"Ergodic, with a uniform stationary distribution"** is [`IsUniformSampler`](../../palomar/Fosdick2018/Challenge.lean#L182): the uniform distribution is the unique
  stationary distribution, and the distribution of the `t`-th sample tends to it from every initial graph.
- **Algorithms 1, 2 and SM1** are the transition matrices of one step of the pseudocode: two different edges chosen uniformly,
  each written in one of its two ways by a fair coin, and the acceptance. The paper's single coin gives the same distribution. [`algorithm1_eq_randomWalk`](../../Fosdick2018/Section2/Algorithm1.lean#L83) identifies the first with the random walk on the graph of
  graphs.
- **"Any subspace".** The remarks after Lemmas 2.9 and 2.16 are proved for every set of stub-labeled, or of vertex-labeled, graphs with
  the given degrees.
- **Asymptotic statements.** A sequence of degree sequences, with any numbers of vertices, and limits of proportions; or
  a constant that depends only on the largest degree.
- **Connected graphs.** `connectedSpace κ k` is the set of the graphs of the kind `κ` with the degrees `k` in which every two vertices are
  joined by a path.
- **Directed graphs** are simple: finite sets of ordered pairs of different vertices. A swap and a reversal of a directed triangle
  must not create an arc that is there already.
- **The Havel-Hakimi algorithm** takes at each step an arbitrary vertex and joins it to vertices of the largest degrees, with ties broken arbitrarily.
  "Guaranteed" means that no choice fails on the degrees of a simple graph.
- **"Can take exponential time"** (rejection sampling): the degrees `{n,1,…,1}`, for which the expected number of samples
  is at least `(3/2)^(n-1)`.
- **"Can be enormous"** (conversion factors): unbounded, already on two vertices.
- **The erased model** keeps one edge for each pair of different vertices that are joined.

Corrections of statements that are false as printed, with the closest correct version in the library:

| Paper | Corrected statement | E-item |
| --- | --- | --- |
| Section 1.2 | self-loops and multiedges together are more common in vertex-labeled graphs | E1 |
| Section 1.3 | nonsimple graphs are few if and only if `∑ k_i (k_i - 1) = o(M)` | E2 |
| Section 2.3, footnote | `∑ C(k_i, 2) - ∑ C(w_ij, 2)` swaps create self-loops; regularity for simple graphs | E3 |
| Section 2.4 | the acceptance ratio with `w + 1` | E4 |
| Section 2.5 | the diameter is at most as large | E5 |
| Section 3.2 | loopy graphs: the exceptions on the positive degrees | E6 |
| Section 3.2 | connected graphs: simple graphs, multigraphs and loopy multigraphs | E6 |
| Section 3.2 | the flipper chain with every path proposed with the same probability in every graph | E7 |
| Section 3.4 | the degree-degree matrix determines the positive degrees | E8 |
| Section 5.3 | `k_i k_j / (2M - 1)`, and the diagonal entries | E12 |
| Section 5.3 | the expected number of edges between two vertices of the same degree | E13 |

## 7. Departures from the paper's proofs

There is none in the numbered results: each lemma and theorem of Section 2 for which the paper gives a proof, and each formula of Section 4, is proved by the paper's
argument. For Lemma 2.11 the paper refers to other works (Section 2). The proofs differ in their organization only:

- The paper proves regularity and aperiodicity for one space after another, and then remarks that the proofs apply "easily
  and directly" to any subspace. The formalization proves regularity once for every subspace, with
  the lemmas as special cases. For aperiodicity it proves Lemma 2.5 first, deduces the statement for every subspace from it by the
  argument of Lemma 2.9, and has Lemma 2.9 as a special case.
- Lemma 2.10 adjusts the argument of Lemma 2.4 to swaps that create self-loops. Both use the same lemmas on one swap that
  brings two graphs closer.
- Lemma 2.15 applies the proofs of Lemmas 2.5 and 2.9 in the paper. The self-loops and cycles of those proofs are a separate lemma of the formalization
  ([`exists_cycles`](../../Fosdick2018/Section2/Aperiodic.lean#L118)), which the vertex-labeled case uses.
- For Theorem 2.17 the paper leaves implicit that the chain of Algorithm 2 inherits the connectivity and the aperiodicity of the graph of graphs.
  The formalization goes through the chain that makes every swap within the space ([`randomWalk_vertexGraphOfGraphs`](../../Fosdick2018/Section2/Algorithm2.lean#L130)).
- In Lemma 2.16, Algorithm 2 draws its edges from the vertex-labeled graph. The number of its choices is computed there, and
  [`ncard_isSwap_unlabel`](../../Fosdick2018/Section2/Algorithm2.lean#L22) identifies it with the number of stub-labeled swaps in the paper's table.
- The paper derives equation (1) and divides it by the numbers of identical configurations for (2), (3) and (4). The formalization
  counts once, for a loopy multigraph, with these numbers as factors: equation (4). The others are its special cases.

For most claims in running text the paper gives no argument, and the proofs are the formalization's own.

## 8. What each result depends on

The results that use a cited result of Section 2, by [`scripts/Audit.lean`](../../scripts/Audit.lean), which prints this table for every result of
the paper. The others use none. "Markov chains" stands for the convergence of an irreducible and aperiodic chain and the uniqueness of
its stationary distribution.

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| Section 2.1, the three conditions | [`existsUnique_isStationary`](../../Fosdick2018/Section2/GraphOfGraphs.lean#L194), [`isUniformSampler_of_doublyStochastic`](../../Fosdick2018/Section2/GraphOfGraphs.lean#L210), [`isUniformSampler_randomWalk`](../../Fosdick2018/Section2/Algorithm1.lean#L46) | Markov chains |
| Theorem 2.6 | [`theorem2_6`](../../Fosdick2018/Section2/Algorithm1.lean#L131) | Markov chains |
| Lemma 2.11 | [`lemma2_11`](../../Fosdick2018/Section2/Connected.lean#L369) | Taylor, simple graphs |
| Theorem 2.12 | [`theorem2_12`](../../Fosdick2018/Section2/Algorithm1.lean#L152) | Markov chains; Taylor, simple graphs |
| Section 2.3, any subspace | [`isUniformSampler_algorithm1`](../../Fosdick2018/Section2/Algorithm1.lean#L114) | Markov chains |
| Lemma 2.14 | [`lemma2_14`](../../Fosdick2018/Section2/Connected.lean#L401) | Taylor, simple graphs |
| Section 2.4, any subspace | [`isUniformSampler_algorithm2`](../../Fosdick2018/Section2/Algorithm2.lean#L317) | Markov chains |
| Theorem 2.17 | [`theorem2_17`](../../Fosdick2018/Section2/Algorithm2.lean#L328) | Markov chains; Taylor, simple graphs |
| Algorithm SM1, any subspace | [`isUniformSampler_algorithm3`](../../Fosdick2018/Section2/Algorithm3.lean#L282) | Markov chains |
| Algorithm SM1 | [`isUniformSampler_algorithm3_vertexSpace`](../../Fosdick2018/Section2/Algorithm3.lean#L299) | Markov chains; Taylor, simple graphs |
| Section 3.1, the Havel-Hakimi algorithm | [`havelHakimi`](../../Fosdick2018/Section3/HavelHakimi.lean#L22) | Havel, Hakimi |
| Section 3.2, loopy graphs | [`loopy_connected`](../../Fosdick2018/Section3/Loopy.lean#L111), [`loopy_disconnected_iff`](../../Fosdick2018/Section3/Loopy.lean#L334), [`loopy_disconnected_zero`](../../Fosdick2018/Section3/Loopy.lean#L348) | Nishimura, double edge swaps |
| Section 3.2, triangle-loop swaps | [`triangleLoop_connected`](../../Fosdick2018/Section3/Loopy.lean#L413) | Nishimura, triangle-loop swaps |
| Section 3.2, their samplers | [`isUniformSampler_triangleLoop_vertex`](../../Fosdick2018/Section3/Loopy.lean#L551), [`isUniformSampler_triangleLoop_stub`](../../Fosdick2018/Section3/Loopy.lean#L592) | Markov chains; Nishimura, triangle-loop swaps |
| Section 3.2, connected graphs | [`connectedSpace_connected`](../../Fosdick2018/Section3/ConnectedGraphs.lean#L54) | Taylor, connected graphs (for the simple graphs only) |
| Section 3.2, their sampler | [`isUniformSampler_connected`](../../Fosdick2018/Section3/ConnectedGraphs.lean#L99) | Markov chains; Taylor, connected graphs |
| Section 3.2, directed graphs | [`directed_connected`](../../Fosdick2018/Section3/OtherModels.lean#L75) | Rao et al., directed graphs |
| Section 5.1, footnote | [`isUniformSampler_loopy`](../../Fosdick2018/Section3/Loopy.lean#L398) | Markov chains; Nishimura, double edge swaps |

The two theorems of Nishimura use in turn Taylor's theorem on simple graphs, which the table does not repeat.

The route check, [`scripts/route_check.py`](../../scripts/route_check.py), compares the earlier results that each proof uses with those that the paper's proof
uses ([`paper_routes.tsv`](paper_routes.tsv)). Every difference is recorded with its reason in
[`route_differences.tsv`](route_differences.tsv): the definitions and conditions that the paper uses throughout, and the organization
described in Section 7.

## 9. Not formalized

- The applications of Section 5 to data: the networks of geometers, of barn swallows and of the two villages, with their null
  distributions, `p`-values and partitions. The quantities that they use, assortativity and modularity, are formalized with
  the mathematical claims about them.
- Statements about computation: running times, the difficulty of graph isomorphism and of sampling unlabeled graphs (E11), mixing
  times, and the empirical observations on Algorithm SM1.
- Claims without a precise statement: that it is "a useful heuristic solution" to check the connectivity only after a longer sequence of swaps, that
  rewiring self-loops and multiedges "biases the sampling", and the advice on the choice of a graph space.
- The survey of other models and samplers in Sections 1.4, 3.1, 3.3 and 3.4, except these claims: rejection
  sampling, the Havel-Hakimi algorithm, directed triangles, weighted swaps, the Chung-Lu and the erased models, degree-degree matrices and
  triangles.
- Results that the paper quotes in its survey and does not use: the asymptotic number of simple graphs of Bollobás (l. 96), of which Section 3 judges the
  consequence that the paper draws (E2); that shortest paths between simple graphs in the graph of graphs are NP-hard to find and can be approximated
  within a factor of `7/4` (l. 462); the chain on perfect matchings of Jerrum and Sinclair for regular simple graphs (l. 485); and that the
  graphs of the Price model are somewhere dense and those of the erased and Chung-Lu models nowhere dense (l. 529, Demaine and coauthors).
- The asymptotic uniformity of the sequential importance sampling of Bayati, Kim and Saberi (2010), which Section 3.1 (l. 483) quotes for
  largest degrees of order `O(M^{1/4-τ})`, in its survey of samplers that the paper does not use.
- The bowtie swap of Feder et al., which the paper names without defining it, and the claim that it connects the space of
  connected graphs. That 3-flips alone do not is formalized ([`flipper_not_connected`](../../Fosdick2018/Section3/ConnectedGraphs.lean#L235)).
- The open questions of the paper (Section 11).

## 10. The paper in the literature

Searched on December 22, 2026: the web, Crossref, OpenAlex (the works that cite the paper), DataCite and arXiv, GitHub, and the
graph theory section of the Archive of Formal Proofs. From the citing works this section keeps those that prove, correct or answer something about the
paper's statements and questions. A work marked *abstract* was read in its abstract only.

No erratum of the paper was found, and no published criticism that names it.

### Before the paper

The paper's own account is in its Sections 1.4, 2 and 3; the results that its proofs use are in Section 2 above. The following earlier works bear on its claims
of novelty, and the paper does not mention them, or not in this respect:

- **Swap chains on vertex-labeled multigraphs.** The paper says of the chains that are uniform over the vertex-labeled spaces: "These chains have not previously been described, though they are
  closely related to existing methods for sampling the space of contingency tables with fixed marginals" (l. 159).
  J. A. De Loera, B. Sturmfels and R. R. Thomas, *Gröbner bases and triangulations of the second hypersimplex*, Combinatorica 15 (1995),
  409-424 ([doi](https://doi.org/10.1007/BF01299745)), published, Section 6, describe a random walk on the multigraphs without self-loops and with given degrees, for the generation of
  random ones. By their Theorem 2.1 a set of double edge swaps connects this space. They do not discuss the stationary distribution. M. Ogawa, H. Hara and A. Takemura, *Graver basis for an undirected graph and its application to
  testing the beta model of random graphs*, Ann. Inst. Statist. Math. 65 (2013), 191-212 ([doi](https://doi.org/10.1007/s10463-012-0367-8),
  [arXiv:1102.2583](https://arxiv.org/abs/1102.2583)), published, sample the same space uniformly by a Metropolis-Hastings chain whose moves, the Graver basis, include
  double edge swaps. The acceptance probabilities of Algorithm 2, for swaps proposed by a uniform pair of edges, and the treatment of self-loops
  were not found in earlier work.
- **Connected multigraphs.** "Studies of the space of connected graphs have been focused on simple graphs" (l. 507). R. Taylor, *Constrained switchings in graphs* (1981,
  *abstract*, [doi](https://doi.org/10.1007/BFb0091828)), which the paper cites, states the connectivity of the connected graphs with given
  degrees "in the context of simple graphs, multigraphs and pseudographs".
- **A mixing time.** P. Diaconis and S. Holmes, *Random walks on trees and matchings*, Electron. J. Probab. 7 (2002), no. 6
  ([doi](https://doi.org/10.1214/EJP.v7-105)), published, Theorem 1: the walk on the perfect matchings of `2n` points that goes to each matching that
  differs from the current one by a transposition with probability `1/(n(n-1))` is close to uniform after `(1/2) n (log n + c)` steps, and not after `(1/2) n (log n - c)`. With the stubs as
  points and `n = M` this is Algorithm 1 on the stub-labeled loopy multigraphs, so that the mixing time in one of the eight spaces was known. The paper says that
  "rigorous mixing time bounds have not been established" (l. 685).

Also earlier than the paper. It cites only Krivitsky's work among these, and Feder's behind the last:

- S. Janson, D. E. Knuth, T. Łuczak and B. Pittel, *The birth of the giant component*, Random Structures Algorithms 4 (1993), 233-358
  ([arXiv:math/9310236](https://arxiv.org/abs/math/9310236)), published: the factor `1 / ∏ 2^{m_xx} ∏ m_xy!` by which random placements
  weight a multigraph, equation (1.1) there. It is the factor of the paper's equation (4).
- S. Janson, *The probability that a random multigraph is simple*, Combin. Probab. Comput. 18 (2009), 205-225
  ([arXiv:math/0609802](https://arxiv.org/abs/math/0609802)), published: as the number of edges tends to infinity, the probability that a stub matching is simple is bounded away from zero if and only if
  `∑ k_i² = O(∑ k_i)`, with an asymptotic formula for it. With E2 this places the paper's remark: bounded growth in this sense gives a positive proportion of simple graphs, not a proportion that tends to one.
- C. Greenhill and B. D. McKay, *Asymptotic enumeration of sparse multigraphs with given degrees*, SIAM J. Discrete Math. 27 (2013), 2064-2089
  ([doi](https://doi.org/10.1137/130913419), [arXiv:1303.4218](https://arxiv.org/abs/1303.4218)), published, Theorem 1.1: the asymptotic numbers of simple graphs and of multigraphs, with or without self-loops, when the largest degree is
  `o(M^{1/3})`. With `M_2 = ∑ k_i (k_i - 1)` and bounded degrees, the proportion of simple graphs among the vertex-labeled loopy multigraphs is asymptotically `exp(-M_2/2M - M_2²/8M²)`, the
  square of the proportion `exp(-M_2/4M - M_2²/16M²)` among the stub-labeled ones: for the degrees `{2,2,…,2}`, `e^{-3/2}` and `e^{-3/4}`. This makes the comparison of Section 1.2 quantitative for bounded
  degrees, where nonsimple graphs are at most about twice as common in `V` as in `S`. "Vastly more common" needs degrees that grow, as in E1.
- P. N. Krivitsky, *Exponential-family random graph models for valued networks*, Electron. J. Stat. 6 (2012), 1100-1128
  ([doi](https://doi.org/10.1214/12-EJS696)), published, which the paper cites for random graph models on multigraphs without the relation to the labelings: its two reference measures for counts, `1` and
  `∏ 1/y_ij!`, are proportional, on the multigraphs without self-loops with given degrees, to the uniform distributions over the vertex-labeled and over the stub-labeled graphs. Section 3.2 there compares them.
- O. Sagarra, C. J. Pérez Vicente and A. Díaz-Guilera, *Role of adjacency-matrix degeneracy in maximum-entropy-weighted network models*, Phys. Rev. E 92 (2015), 052816 ([doi](https://doi.org/10.1103/PhysRevE.92.052816),
  [arXiv:1509.01383](https://arxiv.org/abs/1509.01383)), published: the same two weights, for distinguishable and for indistinguishable events, in models fitted to data under the same constraints. With Krivitsky's it bears on the paper's open question
  about exponential random graph models in vertex-labeled and stub-labeled spaces (l. 533).
- C. Cooper, M. Dyer, C. Greenhill and A. Handley, *The flip Markov chain for connected regular graphs*, Discrete Appl. Math. 254 (2019), 56-79
  ([arXiv:1701.03856](https://arxiv.org/abs/1701.03856)), published: a polynomial mixing time for the flip chain, the paper's 3-Flipper, on the connected `2r`-regular simple graphs with `r ≥ 2`. An extended
  abstract with a bound that failed for some graphs appeared at PODC 2009 ([doi](https://doi.org/10.1145/1582716.1582742)). The first bound is that of Feder and coauthors (2006), which the paper cites.

### Concurrent work

- C. J. Carstens and K. J. Horadam, *Switching edges to randomize networks: what goes wrong and how to fix it*, J. Complex Netw. 5 (2017),
  337-351 ([doi](https://doi.org/10.1093/comnet/cnw027)), published online in October 2016, *abstract*: conditions under which switching is unbiased, in eight classes of networks. The first version
  of the paper is of August 1, 2016. A footnote of its final version says that this work was published after the paper's submission.
- J. Nishimura, *The connectivity of graphs of graphs with self-loops and a given degree sequence*, J. Complex Netw. 6 (2018), 927-947
  ([arXiv:1701.04888](https://arxiv.org/abs/1701.04888)), published, and *Swap connectivity for two graph spaces between simple and pseudo graphs and
  disconnectivity for triangle constraints* ([arXiv:1704.01951](https://arxiv.org/abs/1704.01951)), preprint. They are by an author of the paper, which quotes their results
  (Section 2).

### Since the paper

Works that bear on a finding of Section 3:

| Finding | Work |
| --- | --- |
| E3 | S. Horvát and C. D. Modes, *Connectedness matters: construction and exact random sampling of connected networks*, J. Phys. Complex. 2 (2021), 015008 ([arXiv:2009.03747](https://arxiv.org/abs/2009.03747)), published, Appendix B: leaving out the pairs of edges that share a vertex keeps the sampling uniform for simple graphs and not for multigraphs without self-loops. They do not mention the paper's footnote |
| E3 | P. S. Chodrow, *Moments of uniform random multigraphs with fixed degree sequences*, SIAM J. Math. Data Sci. 2 (2020), 1034-1065 ([arXiv:1909.09037](https://arxiv.org/abs/1909.09037)), published, read in the second arXiv version, where the text of Algorithm 1, credited to the paper, draws from the pairs of edges with four different ends, as the footnote allows; its pseudocode draws from all pairs, which is correct if a pair that shares a vertex leaves the graph unchanged, a case that it does not describe |
| E4 | U. Dutta, B. K. Fosdick and A. Clauset, *Sampling random graphs with specified degree sequences*, J. Comput. Graph. Statist. 34 (2025), 934-947 ([arXiv:2105.12120](https://arxiv.org/abs/2105.12120)), published, Algorithm 4: the acceptance ratio with the added ones |
| E12, E13 | Chodrow (2020), above: estimates of the expected number of edges between two vertices over the vertex-labeled multigraphs without self-loops, where it differs from `k_i k_j / 2M` |

Extensions of the paper's algorithms, and answers to its questions:

- Y. J. Kraakman and C. Stegehuis, *Uniformly sampling random directed hypergraphs with fixed degrees*, Discrete Math. 349 (2026), 114961
  ([arXiv:2402.06466](https://arxiv.org/abs/2402.06466)), published, Theorem 4: for directed hypergraphs, a chain with acceptance probabilities is uniform over the vertex-labeled
  space exactly when the chain without them is uniform over the stub-labeled one. The authors present it as a generalization of the paper's result.
- P. S. Chodrow, *Configuration models of random hypergraphs*, J. Complex Netw. 8 (2020), cnaa018 ([arXiv:1902.09302](https://arxiv.org/abs/1902.09302)),
  published: both labelings, and chains for them, for hypergraphs. M. Abuissa and M. Riondato, *VaLUH: fast algorithms for the configuration model of vertex-labeled
  undirected hypergraphs*, KDD 2026 ([doi](https://doi.org/10.1145/3770854.3780254)), published, *abstract*: faster chains for the vertex-labeled case.
- G. Preti, M. Riondato, A. Gionis and G. De Francisci Morales, *Polaris: sampling from the multigraph configuration model with prescribed color assortativity*,
  WSDM 2025 ([arXiv:2409.01363](https://arxiv.org/abs/2409.01363)), published: Algorithm SM1 for multigraphs with colored vertices.
- Mixing times (Sections 2.5 and 6). P. L. Erdős, C. Greenhill, T. R. Mezei, I. Miklós, D. Soltész and L. Soukup, *The mixing time of switch Markov chains: A unified
  approach*, European J. Combin. 99 (2022), 103421 ([arXiv:1903.06600](https://arxiv.org/abs/1903.06600)), published, *abstract*: rapid mixing on the simple graphs for every P-stable family of degree
  sequences. W. Fu, Q. Qin and G. Wang, *Spectral gap for the binary fixed-margin swap chain* ([arXiv:2606.22636](https://arxiv.org/abs/2606.22636)), preprint of 2026,
  claim a polynomial bound for every bipartite degree sequence, and *Polynomial mixing of the switch chain for every graphical degree sequence*, a manuscript of September 2026 generated by an AI system of OpenAI
  ([openai/math](https://github.com/openai/math)), claims one for every degree sequence of a simple graph; both come with a formalization in Lean. S. J. Robertson, *Mixing times of switch chains via high-dimensional expansion* ([arXiv:2610.09506](https://arxiv.org/abs/2610.09506)), preprint of October 2026,
  calls the second "pending verification by the mathematical community", and claims `O(n log n)` for bounded degrees. The survey of C. Greenhill, *Generating graphs randomly*, Surveys in Combinatorics 2021, 133-186
  ([arXiv:2201.04888](https://arxiv.org/abs/2201.04888)), published, gives the history; its revision of 2025 adds that rapid mixing for a class of degree sequences is
  already in the work of Feder and coauthors (2006) that the paper cites for connected graphs. All of these are about simple graphs. For the spaces with
  multiedges or self-loops, apart from the stub-labeled loopy multigraphs above, no upper bound was found. T. Windisch, *Rapid mixing and Markov bases*, SIAM J. Discrete Math. 30 (2016), 2130-2145
  ([doi](https://doi.org/10.1137/15M1022045), [arXiv:1505.03018](https://arxiv.org/abs/1505.03018)), published, Theorem 1.1: uniform random walks on the lattice points of a polytope, with a fixed set of moves, do not mix rapidly, under conditions, when the polytope is
  dilated. The vertex-labeled loopy multigraphs with given degrees are the lattice points of such a polytope, whose dilations multiply the degrees; he does not discuss them. The nearest bounds are in the bipartite case. M. Simper, *Random transpositions on contingency tables*,
  J. Theoret. Probab. 37 (2024), 1988-2022 ([doi](https://doi.org/10.1007/s10959-023-01286-1), [arXiv:2208.10700](https://arxiv.org/abs/2208.10700)), published, Section 5.3, compares the relaxation times of the uniform swap chain on contingency tables with those of a Metropolis chain that
  proposes random transpositions, whose own stationary law is that of the stub matchings. Up to the time scale these are the bipartite forms of Algorithms 2 and SM1.
  A. Kortchemski, A. Bušić and L. Massoulié, *Macroscopic cutoff for a constrained switch chain* ([arXiv:2612.19353](https://arxiv.org/abs/2612.19353)), preprint of December 2026, *abstract*: a cutoff for the numbers of matched pairs of each type
  under the switch chain on bipartite matchings, with a fixed set of types. Dutta, Fosdick and Clauset (above) find by experiment that the chains on the vertex-labeled
  multigraphs, with or without self-loops, need much longer sampling gaps when `max k_i² > 2M/3`, and explain it by the rejections of swaps of multiple edges and by swaps that do not change the statistic they follow.
- The bias of rewiring self-loops and multiedges, which "biases the sampling in ways that are not yet described or understood" (l. 485). S. Janson, *Random graphs with given vertex degrees and
  switchings*, Random Structures Algorithms 57 (2020), 3-31 ([arXiv:1901.09744](https://arxiv.org/abs/1901.09744)), published, *abstract*: for one such procedure, and
  under a condition on the second moment of the degrees, the result is asymptotically uniform. J. Sjöstrand, *Making multigraphs simple by a sequence of double edge swaps*, Discrete Math. 344 (2021), 112328
  ([arXiv:1904.06999](https://arxiv.org/abs/1904.06999)), published: such a sequence of swaps always exists when the degrees are those of a simple graph.
- Weighted graphs with given degrees and strengths, "an open problem" (l. 519). G. Glaviano and S. Miccichè, *Unbiased randomization of weighted bipartite networks with exact degree
  and strength sequences*, Phys. Rev. E 114 (2026), 014312 ([doi](https://doi.org/10.1103/rn1f-zsgb)), published: a chain with symmetric transitions for bipartite graphs with integer weights, whose irreducibility the authors leave open. For other
  graphs no chain was found that is uniform over all the graphs with given degrees and strengths. The nearest are F. Milisav and coauthors, *A simulated annealing algorithm for randomizing weighted networks*, Nat. Comput. Sci. 5 (2025), 48-64
  ([doi](https://doi.org/10.1038/s43588-024-00735-z)), published, with exact degrees and approximate strengths, and K. Puolamäki, A. Henelius and A. Ukkonen, *Randomization algorithms for large sparse networks*, Phys. Rev. E 99 (2019), 053311
  ([arXiv:1811.05974](https://arxiv.org/abs/1811.05974)), published, with exact strengths on a fixed set of edges.
- The role of the labeling for connected multigraphs (l. 507): no work was found that compares the two. Horvát and Modes (2021) sample connected
  multigraphs directly, with weights for the vertex-labeled distribution.

### Formalizations

No formalization of the paper was found. The following cover neighbouring results. None was
used, and they were surveyed from their public descriptions.

- Lean, [google-deepmind/formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2610.09506), for Robertson's preprint: the switch chain on simple
  graphs is irreducible, and bounds on its mixing time. By its description it also has the walk on the pairings of the stubs that draws two pairs and pairs their four stubs again, which is
  Algorithm 1 on the stub-labeled loopy multigraphs with a probability of staying, with bounds on its mixing. The description says that it was generated by AI.
- Lean, [guanyangwang/ktv-swap-lean](https://github.com/guanyangwang/ktv-swap-lean) and [openai/math](https://github.com/openai/math): the bounds of the two manuscripts above on the switch chains for bipartite and for all simple graphs, the second with
  the connectivity of the simple graphs under switches.
- Lean, [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers): pairings of the configuration model, with a switch of two pairs, and Ryser's theorem on the
  interchanges of matrices of zeros and ones.
- Lean, [jbaggett/realization_graphs_lean](https://github.com/jbaggett/realization_graphs_lean): cycles through all the simple graphs with given degrees by switchings, with results of Ryser,
  Barrus and Brualdi assumed.
- Lean, [lean4-peixoto2012](https://github.com/formal-network-science/lean4-peixoto2012): the connectivity of the simple graphs with given degrees, used here (Section 2).

## 11. What's next

### Open directions

- **The labeling of connected multigraphs**, the paper's question (l. 507). For the algorithms the labeling makes no difference to the connectivity: both spaces are connected for the same
  kinds of graphs ([`connectedSpace_connected`](../../Fosdick2018/Section3/ConnectedGraphs.lean#L54)), and both have uniform samplers ([`isUniformSampler_connected`](../../Fosdick2018/Section3/ConnectedGraphs.lean#L99)). What remains is how much the two distributions
  differ, for example in the proportion of connected graphs, or in the numbers of self-loops and multiedges given that the graph is connected.
- **Connected loopy graphs without multiedges.** Double edge swaps do not always connect them (E6). Other sequences for which they do not, found by enumeration
  on at most five vertices, include `{3,3,3,1}`, `{3,3,3,3}`, `{5,3,3,3}` and `{4,3,1,1,1}`. Triangle-loop swaps, which are enough without the
  condition ([`triangleLoop_connected`](../../Fosdick2018/Section3/Loopy.lean#L413)), are not enough here: neither of the two graphs with the degrees `{3,3,1,1}` has a
  triangle or three self-loops. The open questions are a characterization of the degree sequences for which double edge swaps are enough, and a set of
  swaps of a bounded number of edges that is enough for all of them.
- **Mixing times with multiedges or self-loops**, the paper's questions (ll. 464 and 685). The stub-labeled loopy multigraphs are settled (Section 10). For the vertex-labeled spaces
  the rejections of Algorithms 2 and SM1 must be taken into account. Whether the proofs of 2026 for simple graphs extend to these spaces was not examined.
- **Exponential random graph models with either labeling**, the paper's question (l. 533). For fixed degrees the two models differ by the factor `∏ 2^{w_ii} w_ii! ∏ w_ij!` of equation (4), whose logarithm is a sum over pairs of
  vertices. Without self-loops the two weights have been compared (Section 10). What remains is a comparison with self-loops, with the further factor `∏ k_i!` when the degrees vary, and of the degeneracy of the models.
- **Weighted graphs with given degrees and strengths** (l. 519): a chain for graphs that are not bipartite, and a proof of irreducibility in the bipartite case.

### Simpler proofs

| Result | The paper's argument | A simpler one | Checked |
| --- | --- | --- | --- |
| Lemmas 2.9, 2.15 | a self-loop somewhere and the connectivity, or no rejected swap at all and the structure of the loopy multigraphs | the argument of Lemma 2.5 in the space itself: take any graph of the space, two of its edges, and the three ways to pair their four stubs. If one of the results is outside the space, the graph has a self-loop; otherwise it is on cycles of length two and three. No connectivity is needed, and the argument is the same for every subspace | in Lean, [`exists_cycles_direct`](../../Fosdick2018/Section2/Aperiodic.lean#L36) |
| Equations (1) to (4) | the count for simple graphs, divided by the numbers of identical configurations | one count for loopy multigraphs: the arrangements of the stubs act transitively on the labelings, and those that fix one number `∏ 2^{w_ii} w_ii! ∏ w_ij!` | in Lean, [`equation4`](../../Fosdick2018/Section4/Enumeration.lean#L340) |
| Double and triple swaps connect the loopy graphs (Nishimura 2018) | a classification of the graphs with the most self-loops that can be reached | induction on the size of the symmetric difference, with Taylor's theorem once the self-loops agree | in Lean, [`External.Nishimura2018.connected_tripleSwaps`](../../Fosdick2018/External/Nishimura2018/TripleSwaps.lean#L260) |

### The formalization

- [`Fosdick2018/Graph/`](../../Fosdick2018/Graph) has the loopy multigraphs with their degrees, double edge swaps, stub labelings and paths of swaps. Other papers on graphs with given degrees and on their
  chains could use it, and it would then move to the library of the hub.
- [`Fosdick2018/Basic/`](../../Fosdick2018/Basic) holds material for Mathlib: the positive entries of powers of a nonnegative matrix and their relation to irreducibility, and sums over the subsets of a finite
  set with a product weight. It depends on Mathlib only.
- [`Fosdick2018/External/`](../../Fosdick2018/External) can serve formalizations that cite Taylor, Havel, Hakimi or Nishimura, and those of chains on directed graphs. The sources of the connectivity for connected and for directed
  graphs could not be consulted, and their own arguments remain to be formalized.
- The mixing time of Diaconis and Holmes is a bound for one of the paper's chains. It needs the representation theory of the symmetric group, part of which is in the formalization of Robertson's preprint (Section 10), or a
  coupling for a bound without the sharp constant.
- The theorem of Greenhill and McKay (2013), for the proportion of simple graphs in the vertex-labeled space.
- The bowtie swap and the connectivity of the chain of Feder and coauthors (Section 9).
