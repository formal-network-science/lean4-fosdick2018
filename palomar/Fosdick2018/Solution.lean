module

public import Fosdick2018.Defs
public import Fosdick2018.Graph.Basic
public import Fosdick2018.Section1.AdjacencyMatrix
public import Fosdick2018.Section1.Asymptotics
public import Fosdick2018.Section1.Figure1
public import Fosdick2018.Section1.StubMatching
public import Fosdick2018.Section2.Algorithm1
public import Fosdick2018.Section2.Algorithm2
public import Fosdick2018.Section2.Algorithm3
public import Fosdick2018.Section2.Aperiodic
public import Fosdick2018.Section2.Connected
public import Fosdick2018.Section2.GraphOfGraphs
public import Fosdick2018.Section2.Regular
public import Fosdick2018.Section2.Remarks
public import Fosdick2018.Section3.ConnectedGraphs
public import Fosdick2018.Section3.Loopy
public import Fosdick2018.Section4.Enumeration
public import Fosdick2018.Section4.Odds
public import Fosdick2018.Section4.Unlabeled
public import Fosdick2018.Section5.Assortativity
public import Fosdick2018.Section5.Modularity

/-! # Fosdick, Larremore, Nishimura, Ugander 2018: the proofs of the statements of record

Restates each theorem of `Fosdick2018.Challenge` word for word, in the namespace
`Fosdick2018Challenge`, and proves it from the library. It is the entry point of the library. -/

@[expose] public section

namespace Fosdick2018Challenge

open Fosdick2018 Filter Finset Topology

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-! ### Section 1. Graphs, adjacency matrices and stub labels -/

/-- **Section 1.2** (`adjacency_bijection`). There is a bijection between vertex-labeled graphs and
adjacency matrices: a matrix of natural numbers is symmetric if and only if it is the adjacency
matrix of a graph, and then of exactly one. -/
theorem isSymm_iff_existsUnique_weight (A : Matrix V V ℕ) :
    A.IsSymm ↔ ∃! G : LoopyMultigraph V, Matrix.of (weight G) = A :=
  Fosdick2018.isSymm_iff_existsUnique_weight A

/-- **Section 1.2** (`degree_row`). The degree of a vertex is the sum of its row of the adjacency
matrix, its self-loops counted twice. -/
theorem degree_eq_sum_weight (G : LoopyMultigraph V) (i : V) :
    degree G i = ∑ j, weight G i j + weight G i i :=
  Fosdick2018.degree_eq_sum_weight G i

omit [Fintype V] in
/-- **Definition 1.3** (`stub_isomorphism`). Two stub-labeled graphs result in the same
vertex-labeled graph upon removal of the stub labels if and only if they are represented by the same
adjacency matrix. -/
theorem unlabel_eq_iff_weight (E F : LoopyMultigraph (Stub k)) :
    unlabel E = unlabel F ↔ ∀ i j, weight (unlabel E) i j = weight (unlabel F) i j :=
  Fosdick2018.unlabel_eq_iff_weight E F

/-! ### The spaces -/

/-- The vertex-labeled space is the set of all the graphs of its kind with the degrees `k_i`. -/
theorem mem_vertexSpace {κ : Kind} {k : V → ℕ} {G : LoopyMultigraph V} :
    G ∈ vertexSpace κ k ↔ (∀ i, degree G i = k i) ∧ κ.Allows G :=
  Fosdick2018.mem_vertexSpace

/-- The stub-labeled space is the set of all the graphs on the stubs in which each stub has degree
one, and which are of its kind upon removal of the stub labels. -/
theorem mem_stubSpace {κ : Kind} {E : LoopyMultigraph (Stub k)} :
    E ∈ stubSpace κ k ↔ (∀ s, degree E s = 1) ∧ κ.Allows (unlabel E) :=
  Fosdick2018.mem_stubSpace

omit [Fintype V] in
/-- **Section 2.1** (`swap_degrees`). A double edge swap preserves the degree sequence. -/
theorem IsSwap.degree_eq {G H : LoopyMultigraph V} (h : IsSwap G H) (i : V) :
    degree H i = degree G i :=
  Fosdick2018.IsSwap.degree_eq h i

/-! ### Figure 1. The degree sequence `{2,2,1,1}` -/

open Classical in
/-- **Section 1.2, Figure 1 (d)** (`fig1_vertex_count`). Of the 6 vertex-labeled graphs, 3 have
self-loops, 2 are simple and 2 are connected. -/
theorem fig1_vertex_count :
    #(vertexSpace .loopyMultigraph ![2, 2, 1, 1]) = 6 ∧
      #{G ∈ vertexSpace .loopyMultigraph ![2, 2, 1, 1] | ∃ i, 0 < weight G i i} = 3 ∧
      #(vertexSpace .simple ![2, 2, 1, 1]) = 2 ∧
      #{G ∈ vertexSpace .loopyMultigraph ![2, 2, 1, 1] | IsConnected G} = 2 :=
  Fosdick2018.fig1_vertex_count

open Classical in
/-- **Section 1.2, Figure 1 (e)** (`fig1_stub_count`). Of the 15 stub-labeled graphs, 8 are simple
and 8 are connected. Each of the two simple graphs corresponds to `∏ k_i! = 4` stub-labeled graphs,
and the four others to 2, 2, 2 and 1. -/
theorem fig1_stub_count :
    #(stubSpace .loopyMultigraph ![2, 2, 1, 1]) = 15 ∧ #(stubSpace .simple ![2, 2, 1, 1]) = 8 ∧
      #{E ∈ stubSpace .loopyMultigraph ![2, 2, 1, 1] | IsConnected (unlabel E)} = 8 ∧
      (∀ G ∈ vertexSpace .simple ![2, 2, 1, 1], numLabelings ![2, 2, 1, 1] G = 4) ∧
      numLabelings ![2, 2, 1, 1] {s(0, 1), s(0, 1), s(2, 3)} = 2 ∧
      numLabelings ![2, 2, 1, 1] {s(0, 0), s(1, 2), s(1, 3)} = 2 ∧
      numLabelings ![2, 2, 1, 1] {s(1, 1), s(0, 2), s(0, 3)} = 2 ∧
      numLabelings ![2, 2, 1, 1] {s(0, 0), s(1, 1), s(2, 3)} = 1 :=
  Fosdick2018.fig1_stub_count

/-! ### Section 1.3. Stub matching -/

/-- **Section 1.3** (`matching_even`). Stub-labeled graphs with the degree sequence `k` exist if and
only if the total number of stubs is even. -/
theorem stubSpace_nonempty_iff : (stubSpace .loopyMultigraph k).Nonempty ↔ Even (∑ i, k i) :=
  Fosdick2018.stubSpace_nonempty_iff

/-- **Sections 1.3 and 3.1** (`stub_matching`). Stub matching requires only that the number of stubs
be even, and samples uniformly from the space of stub-labeled loopy multigraphs. -/
theorem stubMatching_uniform (h : Even (∑ i, k i)) (E : LoopyMultigraph (Stub k)) :
    matchProb (∑ i, k i) univ E =
      if E ∈ stubSpace .loopyMultigraph k then 1 / (#(stubSpace .loopyMultigraph k) : ℝ)
      else 0 :=
  Fosdick2018.stubMatching_uniform h E

/-- **Section 1.3** (`nonsimple_small`). Along a sequence of degree sequences, the proportion of the
stub-labeled graphs with self-loops or multiedges tends to zero if and only if `∑ k_i (k_i - 1)` is
small compared with `M`. The paper states, after Bollobás 1980, that these graphs are asymptotically
few for degrees that do "not grow too quickly", which is not enough (`nonsimple_not_small`). -/
theorem nonsimple_small_iff {n : ℕ → ℕ} (k : ∀ t, Fin (n t) → ℕ)
    (heven : ∀ t, Even (∑ i, k t i)) :
    Tendsto (fun t => nonsimpleProportion (k t)) atTop (𝓝 0) ↔
      Tendsto (fun t => (pairSum (k t) : ℝ) / numEdges (k t)) atTop (𝓝 0) :=
  Fosdick2018.nonsimple_small_iff k heven

/-- **Section 1.3** (`nonsimple_not_small`). The number of stub-labeled graphs with self-loops or
multiedges is not asymptotically small for bounded degrees: when all the degrees are two, at least
one stub-labeled graph in three is not simple, however large the graph. -/
theorem nonsimple_not_small {n : ℕ} (hn : 0 < n) :
    1 / 3 ≤ nonsimpleProportion fun _ : Fin n => 2 :=
  Fosdick2018.nonsimple_not_small hn

/-! ### Section 2. Graphs of graphs -/

open Classical in
/-- **Definition 2.2** (`stub_loopy_graph_of_graphs`). In the graph of stub-labeled loopy
multigraphs there is one directed edge from `E` to `E'` when a double edge swap transforms `E` into
`E'`, and none otherwise. -/
theorem graphOfGraphs_loopyMultigraph (E E' : stubSpace .loopyMultigraph k) :
    graphOfGraphs (stubSpace .loopyMultigraph k) E E' =
      if IsSwap (E : LoopyMultigraph (Stub k)) E' then 1 else 0 :=
  Fosdick2018.graphOfGraphs_loopyMultigraph E E'

open Classical in
/-- **Definition 2.7** (`stub_graph_of_graphs`). Between two distinct graphs of the space there is
one directed edge when a double edge swap transforms the first into the second, and none
otherwise. -/
theorem graphOfGraphs_apply_of_ne {α : Type*} [DecidableEq α] {T : Finset (LoopyMultigraph α)}
    {E E' : T} (h : E ≠ E') :
    graphOfGraphs T E E' = if IsSwap (E : LoopyMultigraph α) E' then 1 else 0 :=
  Fosdick2018.graphOfGraphs_apply_of_ne h

open Classical in
/-- **Definition 2.7** (`stub_graph_of_graphs_loop`). The self-loops at a stub-labeled graph are the
double edge swaps that would leave the space `T`. -/
theorem graphOfGraphs_apply_self {T : Finset (LoopyMultigraph (Stub k))}
    (hT : T ⊆ stubSpace .loopyMultigraph k) (E : T) :
    graphOfGraphs T E E = {F | IsSwap (E : LoopyMultigraph (Stub k)) F ∧ F ∉ T}.ncard :=
  Fosdick2018.graphOfGraphs_apply_self hT E

/-- **Section 2.1** (`three_conditions`). A Markov chain with a doubly stochastic transition matrix
that is irreducible and aperiodic has the uniform distribution as its unique stationary
distribution, and its samples obey the uniform distribution asymptotically. -/
theorem isUniformSampler_of_doublyStochastic {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : Matrix S S ℝ} (hP : P ∈ doublyStochastic ℝ S) (hirr : P.IsIrreducible)
    (haper : Aperiodic P) :
    IsUniformSampler P :=
  Fosdick2018.isUniformSampler_of_doublyStochastic hP hirr haper

/-! ### Sections 2.2 and 2.3. Stub-labeled graphs -/

/-- **Lemma 2.3** (`stub_multi_regular`). The graph of stub-labeled loopy multigraphs is a regular
graph. -/
theorem lemma2_3 (k : V → ℕ) : IsRegularDigraph (graphOfGraphs (stubSpace .loopyMultigraph k)) :=
  Fosdick2018.lemma2_3 k

/-- **Lemma 2.4** (`stub_multi_connected`). The graph of stub-labeled loopy multigraphs is a
strongly connected graph. -/
theorem lemma2_4 (k : V → ℕ) :
    StronglyConnected (graphOfGraphs (stubSpace .loopyMultigraph k)) :=
  Fosdick2018.lemma2_4 k

/-- **Lemma 2.5** (`stub_multi_aperiodic`). The graph of stub-labeled loopy multigraphs is an
aperiodic graph, for every degree sequence that has graphs. When the graphs have a single edge, or
none, it has exactly one vertex, and "is trivially aperiodic". -/
theorem lemma2_5 (h : (stubSpace .loopyMultigraph k).Nonempty) :
    (2 ≤ numEdges k → Aperiodic (graphOfGraphs (stubSpace .loopyMultigraph k))) ∧
      (numEdges k < 2 → #(stubSpace .loopyMultigraph k) = 1) :=
  Fosdick2018.lemma2_5 h

/-- **Algorithm 1** (`alg_stub`). On any space `T` of stub-labeled graphs with at least two edges,
Algorithm 1 is the random walk on the graph of graphs. -/
theorem algorithm1_eq_randomWalk {T : Finset (LoopyMultigraph (Stub k))}
    (hT : T ⊆ stubSpace .loopyMultigraph k) (hM : 2 ≤ numEdges k) :
    algorithm1 T = randomWalk (graphOfGraphs T) :=
  Fosdick2018.algorithm1_eq_randomWalk hT hM

/-- **Theorem 2.6** (`stub_MCMC`). A random walk on the graph of stub-labeled loopy multigraphs is
ergodic and has a uniform stationary distribution, when the graphs have at least two edges.
`algorithm1`, which resamples a graph with fewer than two edges (a case that Algorithm 1 leaves
open), has this property for every degree sequence that has graphs. -/
theorem theorem2_6 (h : (stubSpace .loopyMultigraph k).Nonempty) :
    (2 ≤ numEdges k →
        IsUniformSampler (randomWalk (graphOfGraphs (stubSpace .loopyMultigraph k)))) ∧
      IsUniformSampler (algorithm1 (stubSpace .loopyMultigraph k)) :=
  Fosdick2018.theorem2_6 h

/-- **Lemma 2.8** (`stub_regular`). The graph of stub-labeled simple graphs and the graph of
stub-labeled multigraphs are regular graphs. -/
theorem lemma2_8 (k : V → ℕ) :
    IsRegularDigraph (graphOfGraphs (stubSpace .simple k)) ∧
      IsRegularDigraph (graphOfGraphs (stubSpace .multigraph k)) :=
  Fosdick2018.lemma2_8 k

/-- **Lemma 2.9** (`stub_aperiodic`). The graph of stub-labeled simple graphs and the graph of
stub-labeled multigraphs are aperiodic graphs, when they have vertices (with the convention of
Lemma 2.5 on graphs with a single edge). -/
theorem lemma2_9 {κ : Kind} (_hκ : κ = .simple ∨ κ = .multigraph)
    (h : (stubSpace κ k).Nonempty) :
    (2 ≤ numEdges k → Aperiodic (graphOfGraphs (stubSpace κ k))) ∧
      (numEdges k < 2 → #(stubSpace κ k) = 1) :=
  Fosdick2018.lemma2_9 h

/-- **Lemma 2.10** (`stub_multi_noloops_connected`). The graph of stub-labeled multigraphs is a
strongly connected graph. -/
theorem lemma2_10 (k : V → ℕ) :
    StronglyConnected (graphOfGraphs (stubSpace .multigraph k)) :=
  Fosdick2018.lemma2_10 k

/-- **Lemma 2.11** (`stub_simple_connected`). The graph of stub-labeled simple graphs is a strongly
connected graph (Berge 1962, Eggleton and Holton 1981, Taylor 1981, and others). The paper gives no
proof. The switchings of the vertex-labeled graphs are those of
`External.Taylor1981.switching_connected`, whose proof exchanges neighbours of a vertex. -/
theorem lemma2_11 (k : V → ℕ) :
    StronglyConnected (graphOfGraphs (stubSpace .simple k)) :=
  Fosdick2018.lemma2_11 k

/-- **Theorem 2.12** (`stub_MCMC_all`). A random walk on the graph of stub-labeled multigraphs or on
the graph of stub-labeled simple graphs is ergodic and has a uniform stationary distribution, when
the graphs have at least two edges. Algorithm 1 has this property for every degree sequence that has
such graphs. -/
theorem theorem2_12 {κ : Kind} (hκ : κ = .multigraph ∨ κ = .simple)
    (h : (stubSpace κ k).Nonempty) :
    (2 ≤ numEdges k → IsUniformSampler (randomWalk (graphOfGraphs (stubSpace κ k)))) ∧
      IsUniformSampler (algorithm1 (stubSpace κ k)) :=
  Fosdick2018.theorem2_12 hκ h

/-- **Section 2.3** (`stub_MCMC_any`). For any nonempty space `T` of stub-labeled graphs with degree
sequence `k` whose graph of graphs is strongly connected, Algorithm 1 samples uniformly from `T`. -/
theorem isUniformSampler_algorithm1 {T : Finset (LoopyMultigraph (Stub k))}
    (hT : T ⊆ stubSpace .loopyMultigraph k) (hne : T.Nonempty)
    (hconn : StronglyConnected (graphOfGraphs T)) : IsUniformSampler (algorithm1 T) :=
  Fosdick2018.isUniformSampler_algorithm1 hT hne hconn

/-! ### Section 2.4. Vertex-labeled graphs -/

/-- **Lemma 2.14** (`vertex_conn`). The graphs of vertex-labeled loopy multigraphs, of
vertex-labeled multigraphs and of vertex-labeled simple graphs are strongly connected. -/
theorem lemma2_14 (k : V → ℕ) :
    StronglyConnected (vertexGraphOfGraphs k (vertexSpace .loopyMultigraph k)) ∧
      StronglyConnected (vertexGraphOfGraphs k (vertexSpace .multigraph k)) ∧
      StronglyConnected (vertexGraphOfGraphs k (vertexSpace .simple k)) :=
  Fosdick2018.lemma2_14 k

/-- **Lemma 2.15** (`vertex_aperiodic_s`). The graphs of vertex-labeled simple graphs, of
vertex-labeled multigraphs and of vertex-labeled loopy multigraphs are aperiodic graphs, when they
have vertices (with the convention of Lemma 2.5 on graphs with a single edge). -/
theorem lemma2_15 {κ : Kind}
    (_hκ : κ = .simple ∨ κ = .multigraph ∨ κ = .loopyMultigraph) (h : (vertexSpace κ k).Nonempty) :
    (2 ≤ numEdges k → Aperiodic (vertexGraphOfGraphs k (vertexSpace κ k))) ∧
      (numEdges k < 2 → #(vertexSpace κ k) = 1) :=
  Fosdick2018.lemma2_15 h

/-- **Section 2.4** (`vertex_walk`). The random walk on the graph of the vertex-labeled graphs of a
space is the chain that makes every swap within the space, applied to the vertex-labeled graphs. -/
theorem randomWalk_vertexGraphOfGraphs {S : Finset (LoopyMultigraph V)}
    (hS : S ⊆ vertexSpace .loopyMultigraph k) (hM : 2 ≤ numEdges k) :
    randomWalk (vertexGraphOfGraphs k S) = algorithm1 S :=
  Fosdick2018.randomWalk_vertexGraphOfGraphs hS hM

omit [Fintype V] in
/-- **Lemma 2.16, table** (`swap_table_count`). Of the double edge swaps of a stub-labeled graph `E`
that corresponds to `G`, `swapsTo G u v x y` lead to a stub-labeled graph corresponding to
`G' = swap G u v x y`, when `G' ≠ G`. -/
theorem ncard_isSwap_unlabel {E : LoopyMultigraph (Stub k)} (hE : ∀ s, degree E s = 1)
    {u v x y : V} (h : {s(u, v), s(x, y)} ≤ unlabel E)
    (hne : swap (unlabel E) u v x y ≠ unlabel E) :
    {F | IsSwap E F ∧ unlabel F = swap (unlabel E) u v x y}.ncard =
      swapsTo (unlabel E) u v x y :=
  Fosdick2018.ncard_isSwap_unlabel hE h hne

omit [Fintype V] in
/-- **Lemma 2.16, table** (`swap_table`). For every swap, the number of possible stub-labeled swaps
times the probability with which Algorithm 2 performs the swap is
one. -/
theorem swapsTo_mul_accept2 {G : LoopyMultigraph V} {u v x y : V} (h : {s(u, v), s(x, y)} ≤ G) :
    swapsTo G u v x y * accept2 G u v x y = 1 :=
  Fosdick2018.swapsTo_mul_accept2 h

omit [Fintype V] in
open Classical in
/-- **Section 2.4** (`alg_vertex_basic`). Algorithm 2 gives to all the swaps `G → G'`, `G ≠ G'`,
within any space the probability `1 / (M (M - 1))`. -/
theorem algorithm2_apply_of_ne {S : Finset (LoopyMultigraph V)} {G G' : S} (hne : G ≠ G') :
    algorithm2 S G G' =
      if IsSwap (G : LoopyMultigraph V) G' then 1 / (G.1.card * (G.1.card - 1) : ℝ) else 0 :=
  Fosdick2018.algorithm2_apply_of_ne hne

/-- **Lemma 2.16** (`vertex_regular_s`). A Markov chain on the vertex-labeled loopy multigraphs,
multigraphs or simple graphs with transition probabilities given by Algorithm 2 has a doubly
stochastic transition matrix. -/
theorem lemma2_16 (k : V → ℕ) :
    algorithm2 (vertexSpace .loopyMultigraph k) ∈ doublyStochastic ℝ _ ∧
      algorithm2 (vertexSpace .multigraph k) ∈ doublyStochastic ℝ _ ∧
      algorithm2 (vertexSpace .simple k) ∈ doublyStochastic ℝ _ :=
  Fosdick2018.lemma2_16 k

/-- **Theorem 2.17** (`vertex_MCMC_all`). A Markov chain on the graphs of vertex-labeled loopy
multigraphs, multigraphs or simple graphs with transition probabilities given by Algorithm 2 is
ergodic and has a uniform stationary distribution. -/
theorem theorem2_17 {κ : Kind} (hκ : κ = .loopyMultigraph ∨ κ = .multigraph ∨ κ = .simple)
    (h : (vertexSpace κ k).Nonempty) : IsUniformSampler (algorithm2 (vertexSpace κ k)) :=
  Fosdick2018.theorem2_17 hκ h

omit [Fintype V] in
/-- **Section 2.4** (`vertex_regular_any`). For any space `S` of graphs, Algorithm 2 has a doubly
stochastic transition matrix. -/
theorem algorithm2_mem_doublyStochastic (S : Finset (LoopyMultigraph V)) :
    algorithm2 S ∈ doublyStochastic ℝ S :=
  Fosdick2018.algorithm2_mem_doublyStochastic S

/-- **Section 2.4** (`vertex_MCMC_any`). For any nonempty space `S` of graphs with degree sequence
`k` whose graph of vertex-labeled graphs is strongly connected, Algorithm 2 samples uniformly from
`S`. -/
theorem isUniformSampler_algorithm2 {S : Finset (LoopyMultigraph V)}
    (hS : S ⊆ vertexSpace .loopyMultigraph k) (hne : S.Nonempty)
    (hconn : StronglyConnected (vertexGraphOfGraphs k S)) :
    IsUniformSampler (algorithm2 S) :=
  Fosdick2018.isUniformSampler_algorithm2 hS hne hconn

/-- **Supplementary materials** (`alg_vertex_complex`). The algorithm samples uniformly from the
spaces of vertex-labeled simple graphs, multigraphs and loopy multigraphs, for every degree sequence
that has such graphs. -/
theorem isUniformSampler_algorithm3_vertexSpace {κ : Kind}
    (hκ : κ = .loopyMultigraph ∨ κ = .multigraph ∨ κ = .simple)
    (h : (vertexSpace κ k).Nonempty) : IsUniformSampler (algorithm3 (vertexSpace κ k)) :=
  Fosdick2018.isUniformSampler_algorithm3_vertexSpace hκ h

/-- **Supplementary materials** (`alg_vertex_complex_any`). For any nonempty space `S` of graphs
with degree sequence `k` whose graph of vertex-labeled graphs is strongly connected, the algorithm
of the supplementary materials samples uniformly from `S`. -/
theorem isUniformSampler_algorithm3 {S : Finset (LoopyMultigraph V)}
    (hS : S ⊆ vertexSpace .loopyMultigraph k) (hne : S.Nonempty)
    (hconn : StronglyConnected (vertexGraphOfGraphs k S)) :
    IsUniformSampler (algorithm3 S) :=
  Fosdick2018.isUniformSampler_algorithm3 hS hne hconn

/-! ### Section 2, footnotes, and Section 2.5 -/

/-- **Section 2.3, footnote** (`loop_swaps`). In a stub-labeled multigraph without self-loops, the
number of the double edge swaps that create a self-loop is `∑ C(k_i, 2) - ∑ C(w_ij, 2)`, the second
sum over the pairs of vertices joined by an edge. The paper gives `∑ C(k_i, 2)`, which counts
twice a swap that creates two self-loops from two parallel edges. -/
theorem ncard_swaps_creating_loops {E : LoopyMultigraph (Stub k)}
    (hE : E ∈ stubSpace .multigraph k) :
    {F | IsSwap E F ∧ ∃ i, 0 < weight (unlabel F) i i}.ncard +
      ∑ e ∈ (unlabel E).toFinset, ((unlabel E).count e).choose 2 = ∑ i, (k i).choose 2 :=
  Fosdick2018.ncard_swaps_creating_loops hE

/-- **Section 2.3, footnote** (`loop_swaps_not_constant`). For multigraphs the number of the swaps
that create self-loops depends on the graph: with the degree sequence `{2,2,1,1}` it is `2` for some
stub-labeled multigraphs and `1` for others. -/
theorem loop_swaps_not_constant :
    ∃ E ∈ stubSpace .multigraph ![2, 2, 1, 1], ∃ F ∈ stubSpace .multigraph ![2, 2, 1, 1],
      {E' | IsSwap E E' ∧ ∃ i, 0 < weight (unlabel E') i i}.ncard = 2 ∧
      {F' | IsSwap F F' ∧ ∃ i, 0 < weight (unlabel F') i i}.ncard = 1 :=
  Fosdick2018.loop_swaps_not_constant

/-- **Section 2.4, footnote** (`single_loops_connected`). The space of the graphs that may have
multiedges and at most one self-loop at each vertex is connected under double edge swaps, for every
degree sequence (Nishimura 2017, arXiv:1704.01951). The proof extends the argument of Lemmas 2.4 and
2.10 to this space: each swap brings one graph closer to the other, and Nishimura's removes pairs of
self-loops instead. -/
theorem swapsWithin_singleLoops (k : V → ℕ) :
    let S := {G ∈ vertexSpace .loopyMultigraph k | ∀ i, weight G i i ≤ 1}
    ∀ G ∈ S, ∀ H ∈ S, SwapsWithin S G H :=
  Fosdick2018.swapsWithin_singleLoops k

/-- **Section 2.5** (`diameter_le`). The diameter of a graph of vertex-labeled graphs is at most
that of the corresponding graph of stub-labeled graphs. -/
theorem ediam_swapGraph_le {S : Finset (LoopyMultigraph V)}
    (hS : S ⊆ vertexSpace .loopyMultigraph k) :
    (swapGraph S).ediam ≤ (swapGraph (stubLabeled k S)).ediam :=
  Fosdick2018.ediam_swapGraph_le hS

/-- **Section 2.5** (`diameter_eq`). The two diameters can be equal: they are both `1` for the
degree sequence `{2,1,1}`, which has two vertex-labeled and three stub-labeled graphs. The paper
says that the first is always smaller. -/
theorem ediam_swapGraph_eq :
    (swapGraph (vertexSpace .loopyMultigraph ![2, 1, 1])).ediam = 1 ∧
      (swapGraph (stubSpace .loopyMultigraph ![2, 1, 1])).ediam = 1 :=
  Fosdick2018.ediam_swapGraph_eq

/-! ### Section 3. Other samplers -/

/-- **Section 3.1** (`rejection_exponential`). Rejection sampling for simple graphs can take
exponential time: for the degree sequence `{n, 1, …, 1}` a sample is accepted with probability at
most `(2/3)^(n-1)`, so that the expected number of samples is at least `(3/2)^(n-1)`. -/
theorem rejection_exponential (n : ℕ) :
    0 < #(stubSpace .simple (starDegrees n)) ∧
      (3 / 2 : ℝ) ^ (n - 1) ≤
        #(stubSpace .loopyMultigraph (starDegrees n)) / #(stubSpace .simple (starDegrees n)) :=
  Fosdick2018.rejection_exponential n

/-- **Section 3.2** (`loopy_connected`). The space of loopy graphs is connected for any degree
sequence that can wire a simple graph and whose positive degrees are neither all `2`, the degree
sequence of a cycle, nor all `n - 1`, the degree sequence of a clique, for `n` the number of
positive degrees (Nishimura 2018). The paper does not set aside the vertices of degree zero
(`loopy_disconnected_zero`), and calls the first exception the degree sequence of a path. -/
theorem loopy_connected (hgraph : (vertexSpace .simple k).Nonempty)
    (htwo : ¬ ∀ i, 0 < k i → k i = 2) (hclique : ¬ ∀ i, 0 < k i → k i + 1 = #{j | 0 < k j}) :
    StronglyConnected (graphOfGraphs (stubSpace .loopy k)) ∧
      StronglyConnected (vertexGraphOfGraphs k (vertexSpace .loopy k)) :=
  Fosdick2018.loopy_connected hgraph htwo hclique

/-- **Section 3.2** (`loopy_exceptions`). For at least three positive degrees the two exceptions are
necessary: these are exactly the degree sequences of simple graphs whose space of loopy graphs is
not connected, whether stub- or vertex-labeled. -/
theorem loopy_disconnected_iff (hgraph : (vertexSpace .simple k).Nonempty) :
    (¬ StronglyConnected (graphOfGraphs (stubSpace .loopy k)) ↔
      3 ≤ #{j | 0 < k j} ∧
        ((∀ i, 0 < k i → k i = 2) ∨ ∀ i, 0 < k i → k i + 1 = #{j | 0 < k j})) ∧
    (¬ StronglyConnected (vertexGraphOfGraphs k (vertexSpace .loopy k)) ↔
      3 ≤ #{j | 0 < k j} ∧
        ((∀ i, 0 < k i → k i = 2) ∨ ∀ i, 0 < k i → k i + 1 = #{j | 0 < k j})) :=
  Fosdick2018.loopy_disconnected_iff hgraph

/-- **Section 3.2** (`loopy_disconnected_zero`). The degree sequence `{2,2,2,0}` can wire a simple
graph and is not constant, and its space of loopy graphs is not connected. -/
theorem loopy_disconnected_zero :
    (vertexSpace .simple ![2, 2, 2, 0]).Nonempty ∧
      ¬ StronglyConnected (graphOfGraphs (stubSpace .loopy ![2, 2, 2, 0])) ∧
      ¬ StronglyConnected
        (vertexGraphOfGraphs ![2, 2, 2, 0] (vertexSpace .loopy ![2, 2, 2, 0])) :=
  Fosdick2018.loopy_disconnected_zero

/-- **Section 5.1, footnote** (`loopy_algorithms`). When the space of loopy graphs is connected
under double edge swaps, because the positive degrees are neither all two nor those of a clique, the
algorithms of Section 2 sample uniformly from it. -/
theorem isUniformSampler_loopy (hgraph : (vertexSpace .simple k).Nonempty)
    (htwo : ¬ ∀ i, 0 < k i → k i = 2) (hclique : ¬ ∀ i, 0 < k i → k i + 1 = #{j | 0 < k j}) :
    IsUniformSampler (algorithm1 (stubSpace .loopy k)) ∧
      IsUniformSampler (algorithm2 (vertexSpace .loopy k)) ∧
      IsUniformSampler (algorithm3 (vertexSpace .loopy k)) :=
  Fosdick2018.isUniformSampler_loopy hgraph htwo hclique

/-- **Section 3.2** (`triangle_loop_vertex`). Algorithm 2, modified to make a triangle-loop swap
occasionally, samples uniformly from the vertex-labeled loopy graphs, for every degree sequence. In
the source (Nishimura 2018, arXiv:1701.04888, Algorithm 2) the acceptance factor `1/2` of a swap with
a self-loop, which vertex-labeled graphs need, has the condition of the stub-labeled ones. -/
theorem isUniformSampler_triangleLoop_vertex {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    (hne : (vertexSpace .loopy k).Nonempty) :
    IsUniformSampler ((1 - ε) • algorithm2 (vertexSpace .loopy k) +
      ε • triangleLoopChain id 1 (vertexSpace .loopy k)) :=
  Fosdick2018.isUniformSampler_triangleLoop_vertex h0 h1 hne

/-- **Section 3.2** (`triangle_loop_stub`). Algorithm 1, modified to make a triangle-loop swap
occasionally, samples uniformly from the stub-labeled loopy graphs, for every degree sequence. Three
self-loops become one of eight stub-labeled triangles, and a triangle becomes them in one way, so a
triangle-loop swap is accepted with probability `1/8` here; the source (Nishimura 2018,
arXiv:1701.04888, Algorithm 2) has no such factor. -/
theorem isUniformSampler_triangleLoop_stub {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    (hne : (stubSpace .loopy k).Nonempty) :
    IsUniformSampler ((1 - ε) • algorithm1 (stubSpace .loopy k) +
      ε • triangleLoopChain Sigma.fst 8 (stubSpace .loopy k)) :=
  Fosdick2018.isUniformSampler_triangleLoop_stub h0 h1 hne

/-- **Section 3.2** (`connected_connected`). Double edge swaps can rewire any connected graph to any
other with the same degree sequence, through connected graphs of the same kind: simple graphs
(Taylor 1981), multigraphs or loopy multigraphs. It fails for loopy graphs without multiedges
(`connected_loopy_disconnected`). -/
theorem connectedSpace_connected {κ : Kind}
    (hκ : κ = .loopyMultigraph ∨ κ = .multigraph ∨ κ = .simple) (k : V → ℕ) :
    StronglyConnected (graphOfGraphs (stubLabeled k (connectedSpace κ k))) ∧
      StronglyConnected (vertexGraphOfGraphs k (connectedSpace κ k)) :=
  Fosdick2018.connectedSpace_connected hκ k

/-- **Section 3.2** (`connected_loopy_disconnected`). For connected loopy graphs without multiedges
the space is not connected for some degree sequences, whether stub- or vertex-labeled: with the
degrees `{3,3,1,1}` it has two graphs, and no double edge swap transforms one into the other. The
paper says that double edge swaps can rewire "any connected graph" to any other. -/
theorem connected_loopy_disconnected :
    ¬ StronglyConnected
        (graphOfGraphs (stubLabeled ![3, 3, 1, 1] (connectedSpace .loopy ![3, 3, 1, 1]))) ∧
      ¬ StronglyConnected
        (vertexGraphOfGraphs ![3, 3, 1, 1] (connectedSpace .loopy ![3, 3, 1, 1])) :=
  Fosdick2018.connected_loopy_disconnected

/-- **Section 3.2** (`connected_sampler`). When the swaps that would leave the space of connected
graphs are rejected, the algorithms of Section 2 sample uniformly from the connected simple graphs,
multigraphs or loopy multigraphs with a prescribed degree sequence. -/
theorem isUniformSampler_connected {κ : Kind}
    (hκ : κ = .loopyMultigraph ∨ κ = .multigraph ∨ κ = .simple)
    (h : (connectedSpace κ k).Nonempty) :
    IsUniformSampler (algorithm1 (stubLabeled k (connectedSpace κ k))) ∧
      IsUniformSampler (algorithm2 (connectedSpace κ k)) ∧
      IsUniformSampler (algorithm3 (connectedSpace κ k)) :=
  Fosdick2018.isUniformSampler_connected hκ h

/-! ### Section 4. Graph enumeration -/

/-- **Equation (1)** (`q_simple`). A vertex-labeled simple graph corresponds to `∏ k_i!`
stub-labeled graphs. -/
theorem equation1 {G : LoopyMultigraph V} (hG : G ∈ vertexSpace .simple k) :
    numLabelings k G = ∏ i, (k i).factorial :=
  Fosdick2018.equation1 hG

/-- **Equation (2)** (`q_loopy`). The number of stub-labeled graphs of a loopy graph. -/
theorem equation2 {G : LoopyMultigraph V} (hG : G ∈ vertexSpace .loopy k) :
    (numLabelings k G : ℝ) = (∏ i, ((k i).factorial : ℝ)) *
      (1 / ∏ i, ((weight G i i).factorial * 2 ^ weight G i i : ℝ)) :=
  Fosdick2018.equation2 hG

/-- **Equation (3)** (`q_multi`). The number of stub-labeled graphs of a multigraph. -/
theorem equation3 {G : LoopyMultigraph V} (hG : G ∈ vertexSpace .multigraph k) :
    (numLabelings k G : ℝ) = (∏ i, ((k i).factorial : ℝ)) *
      (1 / ∏ e : Sym2 V with ¬ e.IsDiag, ((G.count e).factorial : ℝ)) :=
  Fosdick2018.equation3 hG

/-- **Equation (4)** (`q_loopy_multi`). The number of stub-labeled graphs that correspond to a loopy
multigraph `G`. The last product is over the pairs `i < j` of different vertices. -/
theorem equation4 {G : LoopyMultigraph V} (hG : G ∈ vertexSpace .loopyMultigraph k) :
    (numLabelings k G : ℝ) = (∏ i, ((k i).factorial : ℝ)) *
      (1 / ∏ i, ((weight G i i).factorial * 2 ^ weight G i i : ℝ)) *
      (1 / ∏ e : Sym2 V with ¬ e.IsDiag, ((G.count e).factorial : ℝ)) :=
  Fosdick2018.equation4 hG

/-- **Sections 1.2 and 4** (`only_simple`). The number of stub-labeled graphs of `G` is at most
`∏ k_i!`, and equal to it only when `G` is simple. -/
theorem numLabelings_le {G : LoopyMultigraph V} (hG : G ∈ vertexSpace .loopyMultigraph k) :
    0 < numLabelings k G ∧ numLabelings k G ≤ ∏ i, (k i).factorial ∧
      (numLabelings k G = ∏ i, (k i).factorial ↔ G ∈ vertexSpace .simple k) :=
  Fosdick2018.numLabelings_le hG

/-- **Sections 1.2 and 4** (`simple_equivalent`). For simple graphs the uniform distributions over
the stub-labeled and over the vertex-labeled space give the same distribution to every function `f`
of the vertex-labeled graph, such as a function of the adjacency matrix. -/
theorem mean_stubSpace_simple (f : LoopyMultigraph V → ℝ) :
    (∑ E ∈ stubSpace .simple k, f (unlabel E)) / #(stubSpace .simple k) =
      (∑ G ∈ vertexSpace .simple k, f G) / #(vertexSpace .simple k) :=
  Fosdick2018.mean_stubSpace_simple f

/-- **Section 1.2** (`more_common`). Graphs with self-loops or multiedges are more common among the
vertex-labeled than among the stub-labeled graphs with a degree sequence `k`: their proportion is at
least as large, and larger when the degree sequence has both simple graphs and others. -/
theorem nonsimple_more_common (hk : (vertexSpace .loopyMultigraph k).Nonempty) :
    (#{E ∈ stubSpace .loopyMultigraph k | ¬ Kind.simple.Allows (unlabel E)} : ℝ) /
        #(stubSpace .loopyMultigraph k) ≤
      (#{G ∈ vertexSpace .loopyMultigraph k | ¬ Kind.simple.Allows G} : ℝ) /
        #(vertexSpace .loopyMultigraph k) ∧
    ((vertexSpace .simple k).Nonempty → vertexSpace .simple k ≠ vertexSpace .loopyMultigraph k →
      (#{E ∈ stubSpace .loopyMultigraph k | ¬ Kind.simple.Allows (unlabel E)} : ℝ) /
          #(stubSpace .loopyMultigraph k) <
        (#{G ∈ vertexSpace .loopyMultigraph k | ¬ Kind.simple.Allows G} : ℝ) /
          #(vertexSpace .loopyMultigraph k)) :=
  Fosdick2018.nonsimple_more_common hk

/-- **Section 1.2** (`vastly_more_common`). For many degree sequences self-loops and multiedges are
vastly more common among the vertex-labeled than among the stub-labeled graphs: whatever the bound
`B`, for every large even `n` the odds of a graph with self-loops or multiedges against a simple
graph, under the degree sequence `{n, 1, …, 1}`, are at least `B` times as large in the uniform
distribution over the vertex-labeled graphs as in the one over the stub-labeled graphs. -/
theorem nonsimple_vastly_more_common (B : ℕ) :
    ∃ N, ∀ n ≥ N, Even n → 0 < #(vertexSpace .simple (starDegrees n)) ∧
      B * ((#{E ∈ stubSpace .loopyMultigraph (starDegrees n) |
            ¬ Kind.simple.Allows (unlabel E)} : ℝ) / #(stubSpace .simple (starDegrees n))) ≤
        (#{G ∈ vertexSpace .loopyMultigraph (starDegrees n) | ¬ Kind.simple.Allows G} : ℝ) /
          #(vertexSpace .simple (starDegrees n)) :=
  Fosdick2018.nonsimple_vastly_more_common B

/-- **Section 1.2** (`loops_not_more_common`). Self-loops alone can be less common among the
vertex-labeled graphs: with the degree sequence `{3,3}` one graph in two has a self-loop, and `9` in
`15` stub-labeled graphs. The paper says that "self-loops and multiedges are always more common in
vertex-labeled graphs". -/
theorem loops_less_common :
    (#{G ∈ vertexSpace .loopyMultigraph ![3, 3] | ∃ i, 0 < weight G i i} : ℝ) /
        #(vertexSpace .loopyMultigraph ![3, 3]) = 1 / 2 ∧
      (#{E ∈ stubSpace .loopyMultigraph ![3, 3] | ∃ i, 0 < weight (unlabel E) i i} : ℝ) /
        #(stubSpace .loopyMultigraph ![3, 3]) = 3 / 5 :=
  Fosdick2018.loops_less_common

omit [DecidableEq V] in
/-- **Section 4** (`p_simple`). The number of vertex-labeled simple graphs that correspond to an
unlabeled graph `G` on `n` vertices is `n! / |Aut(G)|`. This is the number of distinguishable vertex
labelings of `G`, a description that the paper gives of `|Aut(G)|`. -/
theorem card_iso (G : SimpleGraph V) :
    (Nat.card {H : SimpleGraph V // Nonempty (G ≃g H)} : ℚ) =
      (Fintype.card V).factorial / Nat.card (G ≃g G) :=
  Fosdick2018.card_iso G

/-! ### Section 5. Assortativity and modularity -/

/-- **Section 5.1** (`r_range`). The assortativity is between `-1` and `1`. -/
theorem abs_assortativity_le {G : LoopyMultigraph V} (hG : G ∈ vertexSpace .loopyMultigraph k)
    (x : V → ℝ) : |assortativity k x G| ≤ 1 :=
  Fosdick2018.abs_assortativity_le hG x

/-- **Section 5.2** (`r_zero`). Zero is not the expected value of the assortativity for edges placed
at random: it is `-1 / (2M - 1)` over the stub-labeled loopy multigraphs, for every trait that is
not constant on the stubs. -/
theorem mean_assortativity (heven : Even (∑ i, k i)) (hM : 0 < numEdges k) {x : V → ℝ}
    (hx : stubVariance k x ≠ 0) :
    (∑ E ∈ stubSpace .loopyMultigraph k, assortativity k x (unlabel E)) /
        #(stubSpace .loopyMultigraph k) = -1 / (2 * numEdges k - 1) :=
  Fosdick2018.mean_assortativity heven hM hx

/-- **Section 5.1** (`r_sign`). The choice of the graph space can change the sign of the expected
degree assortativity: with the degree sequence `{4,2}` it is `-1/5` over the stub-labeled loopy
multigraphs and `1/4` over the vertex-labeled ones. -/
theorem mean_assortativity_sign :
    (∑ E ∈ stubSpace .loopyMultigraph ![4, 2],
        assortativity ![4, 2] (fun i => (![4, 2] i : ℝ)) (unlabel E)) /
        #(stubSpace .loopyMultigraph ![4, 2]) = -1 / 5 ∧
      (∑ G ∈ vertexSpace .loopyMultigraph ![4, 2],
        assortativity ![4, 2] (fun i => (![4, 2] i : ℝ)) G) /
        #(vertexSpace .loopyMultigraph ![4, 2]) = 1 / 4 :=
  Fosdick2018.mean_assortativity_sign

/-- **Section 5.3** (`expected_edges`). Over the stub-labeled loopy multigraphs the expected number
of edges between two vertices `i ≠ j` is `k_i k_j / (2M - 1)`, and the expected entry `A_ii` is `k_i
(k_i - 1) / (2M - 1)`. The paper gives `k_i k_j / 2M`. -/
theorem stubExpectation_adjacency (heven : Even (∑ i, k i)) (i j : V) :
    stubExpectation k (fun G => adjacency G i j) =
      (if i = j then (k i * (k i - 1) : ℝ) else k i * k j) / (2 * numEdges k - 1) :=
  Fosdick2018.stubExpectation_adjacency heven i j

/-- **Section 5.3** (`simple_expectation`). For bounded degree sequences the expected number of
edges between two vertices in the space of simple graphs is asymptotically `k_i k_j / 2M`: the
difference is at most a constant, which depends only on the largest degree, divided by `M²`. The
paper cites Newman 2010; the proof here counts the switchings between the simple graphs with the
edge `(i,j)` and those without it. -/
theorem mean_weight_simple (Δ : ℕ) :
    ∃ C : ℝ, ∀ (n : ℕ) (k : Fin n → ℕ), (∀ i, k i ≤ Δ) → (vertexSpace .simple k).Nonempty →
      ∀ i j, i ≠ j →
        |(∑ G ∈ vertexSpace .simple k, (weight G i j : ℝ)) / #(vertexSpace .simple k) -
          k i * k j / (2 * numEdges k)| ≤ C / (numEdges k : ℝ) ^ 2 :=
  Fosdick2018.mean_weight_simple Δ

end Fosdick2018Challenge
