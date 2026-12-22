module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of the libraries
-- this repository requires, every module of `Fosdick2018/` (`Basic/`, `External/` and the paper's
-- library) and the paper's Solution in `palomar/`, but no Challenge, which holds a copy of the
-- paper's definitions under the library's names. Generate the lines of this repository with
--   { find Fosdick2018 -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
import all NetworkScience
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic
import all NetSciCommunityDetection
import all NetSciNetworkGeneration
import all NetSciSbm
import all NetSciSbm.Count.Basic
import all NetSciSbm.Count.Configurations
import all NetSciSbm.Count.Directed
import all NetSciSbm.Count.Multigraphs
import all NetSciSbm.Count.SimpleGraphs
import all NetSciSbm.ForMathlib.Algebra.OrderedPairs
import all NetSciSbm.ForMathlib.Analysis.LogFactorial
import all NetSciSbm.ForMathlib.Combinatorics.Compositions
import all NetSciSbm.ForMathlib.Combinatorics.MethodOfTypes
import all NetSciSbm.ForMathlib.Combinatorics.Multichoose
import all NetSciSbm.ForMathlib.MeasureTheory.DirichletFintype
import all NetSciSbm.ForMathlib.MeasureTheory.ExpDensity
import all NetSciSbm.ForMathlib.Topology.HasSumPi
import all NetSciSbm.Likelihood.Microcanonical
import all NetSciSbm.Likelihood.Poisson
import all NetSciSbm.Prior.Partition
import all NetSciSbm.Prior.Simplex
import all MarkovChains
import all MarkovChains.Basic
import all MarkovChains.Convergence.Basic
import all MarkovChains.Convergence.Contraction
import all MarkovChains.LargeNumbers.SecondMoment
import all MarkovChains.LargeNumbers.TransitionCount
import all MarkovChains.Period.Basic
import all MarkovChains.PerronFrobenius.Basic
import all MarkovChains.Reversible.Basic
import all MarkovChains.Stationary.Basic
import all Karrer2011.Basic.Analysis.SpecialFunctions.LogTangent
import all Karrer2011.Basic.Probability.Gamma
import all Karrer2011.Basic.Probability.PoissonPi
import all Karrer2011.Bridge
import all Karrer2011.Conclusions
import all Karrer2011.ConjugatePrior
import all Karrer2011.Defs
import all Karrer2011.DegreeCorrected
import all Karrer2011.Generation
import all Karrer2011.Heuristic
import all Karrer2011.Introduction
import all Karrer2011.Model
import all Karrer2011.Regroup
import all Karrer2011.Results
import all Karrer2011.StandardSBM
import all Karrer2011.VertexMove
import all Peixoto2012.Basic.Analysis.SpecialFunctions.BinaryEntropy
import all Peixoto2012.Canonical
import all Peixoto2012.Defs
import all Peixoto2012.Detection.Bias
import all Peixoto2012.Detection.Greedy
import all Peixoto2012.Detection.LogLikelihood
import all Peixoto2012.Detection.Sampler
import all Peixoto2012.External.BickelChen2009.Basic
import all Peixoto2012.External.King2004.Basic
import all Peixoto2012.External.Taylor1981.Basic
import all Peixoto2012.External.TrevesPanzeri1995.Basic
import all Peixoto2012.HardConstraints.Configurations
import all Peixoto2012.HardConstraints.Expansions
import all Peixoto2012.HardConstraints.Heuristic
import all Peixoto2012.HardConstraints.Probabilities
import all Peixoto2012.KarrerNewman
import all Peixoto2012.Multigraphs.Count
import all Peixoto2012.Multigraphs.SoftDegree
import all Peixoto2012.Multigraphs.SoftMaximum
import all Peixoto2012.Multigraphs.Standard
import all Peixoto2012.SimpleGraphs.Count
import all Peixoto2012.SimpleGraphs.SoftDegree
import all Peixoto2012.SimpleGraphs.SoftMaximum
import all Peixoto2012.SimpleGraphs.Standard
import all Fosdick2018.Basic.Algebra.BigOperators
import all Fosdick2018.Basic.LinearAlgebra.MatrixPositive
import all Fosdick2018.Defs
import all Fosdick2018.External.Havel1955.Basic
import all Fosdick2018.External.Nishimura2018.Basic
import all Fosdick2018.External.Nishimura2018.Defs
import all Fosdick2018.External.Nishimura2018.DoubleSwaps
import all Fosdick2018.External.Nishimura2018.Emulation
import all Fosdick2018.External.Nishimura2018.TripleSwaps
import all Fosdick2018.External.Rao1996.Directed
import all Fosdick2018.External.Taylor1981.Connected
import all Fosdick2018.Graph.Adjacency
import all Fosdick2018.Graph.Basic
import all Fosdick2018.Graph.Enumerate
import all Fosdick2018.Graph.LoopSwaps
import all Fosdick2018.Graph.Matchings
import all Fosdick2018.Graph.Paths
import all Fosdick2018.Graph.SimpleGraph
import all Fosdick2018.Graph.Stubs
import all Fosdick2018.Graph.Swaps
import all Fosdick2018.Graph.Switching
import all Fosdick2018.Section1.AdjacencyMatrix
import all Fosdick2018.Section1.Asymptotics
import all Fosdick2018.Section1.Figure1
import all Fosdick2018.Section1.StubMatching
import all Fosdick2018.Section2.Algorithm1
import all Fosdick2018.Section2.Algorithm2
import all Fosdick2018.Section2.Algorithm3
import all Fosdick2018.Section2.Aperiodic
import all Fosdick2018.Section2.Connected
import all Fosdick2018.Section2.GraphOfGraphs
import all Fosdick2018.Section2.Regular
import all Fosdick2018.Section2.Remarks
import all Fosdick2018.Section2.SwapChain
import all Fosdick2018.Section3.ConnectedGraphs
import all Fosdick2018.Section3.ConnectedMultigraphs
import all Fosdick2018.Section3.HavelHakimi
import all Fosdick2018.Section3.Loopy
import all Fosdick2018.Section3.LoopyGraph
import all Fosdick2018.Section3.OtherModels
import all Fosdick2018.Section3.TriangleLoop
import all Fosdick2018.Section3.TriangleSearch
import all Fosdick2018.Section4.Enumeration
import all Fosdick2018.Section4.Odds
import all Fosdick2018.Section4.Unlabeled
import all Fosdick2018.Section5.Assortativity
import all Fosdick2018.Section5.Modularity
import all Fosdick2018.Section5.SimpleModularity
import all Fosdick2018.Solution

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/`, here or in
a library this repository requires. The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("Markov chains, uniqueness", ``MarkovChain.IsStationary.eq_of_isIrreducible),
   ("Markov chains, convergence", ``MarkovChain.tendsto_pow_apply),
   ("Taylor 1981, switchings of simple graphs", ``External.Taylor1981.switching_connected),
   ("Taylor 1981, connected graphs", ``External.Taylor1981.connected_switching_connected),
   ("Rao et al. 1996, directed graphs", ``External.Rao1996.switching_reversal_connected),
   ("Markov chains, existence", ``MarkovChain.exists_isStationary),
   ("Havel 1955, Hakimi 1962", ``External.Havel1955.graphical_iff_reduce),
   ("Havel 1955, Hakimi 1962, construction", ``External.Havel1955.Graphical.exists_run),
   ("Nishimura 2018, triangle-loop swaps", ``External.Nishimura2018.connected_tripleSwaps),
   ("Nishimura 2018, double edge swaps", ``External.Nishimura2018.connected_doubleSwaps)]

/-- The claims of the paper, in the order of the paper: its numbered results under their numbers,
the others under their labels in `docs/Fosdick2018/paper_routes.tsv`. -/
meta def paperResults : List (String × Name) :=
  [("simple_iff", ``Fosdick2018.allows_simple_iff_weight),
   ("degree_row", ``Fosdick2018.degree_eq_sum_weight),
   ("adjacency_bijection", ``Fosdick2018.isSymm_iff_existsUnique_weight),
   ("stub_isomorphism", ``Fosdick2018.unlabel_eq_iff_weight),
   ("stub_not_bijection", ``Fosdick2018.exists_unlabel_eq),
   ("spaces_nested", ``Fosdick2018.vertexSpace_simple_eq_inter),
   ("fig1_vertex", ``Fosdick2018.fig1_vertexSpace),
   ("fig1_vertex_count", ``Fosdick2018.fig1_vertex_count),
   ("fig1_stub_count", ``Fosdick2018.fig1_stub_count),
   ("fig1_classes", ``Fosdick2018.fig1_classes),
   ("fig2", ``Fosdick2018.fig2),
   ("more_common", ``Fosdick2018.nonsimple_more_common),
   ("loops_not_more_common", ``Fosdick2018.loops_less_common),
   ("multiedges_not_more_common", ``Fosdick2018.multiedges_less_common),
   ("vastly_more_common", ``Fosdick2018.nonsimple_vastly_more_common),
   ("matching_uniform", ``Fosdick2018.matchProb_eq),
   ("matching_even", ``Fosdick2018.stubSpace_nonempty_iff),
   ("stub_matching", ``Fosdick2018.stubMatching_uniform),
   ("matching_degrees", ``Fosdick2018.degree_of_matchProb_pos),
   ("nonsimple_small", ``Fosdick2018.nonsimple_small_iff),
   ("nonsimple_not_small", ``Fosdick2018.nonsimple_not_small),
   ("crossing", ``Fosdick2018.crossing),
   ("swap_degrees", ``Fosdick2018.IsSwap.degree_eq),
   ("swap_creates_loop", ``Fosdick2018.swap_creates_loop),
   ("swap_creates_multiedge", ``Fosdick2018.swap_creates_multiedge),
   ("condition_regular", ``Fosdick2018.randomWalk_mem_doublyStochastic),
   ("condition_connected", ``Fosdick2018.isIrreducible_randomWalk_iff),
   ("condition_aperiodic", ``Fosdick2018.aperiodic_randomWalk_iff),
   ("regular_uniform", ``Fosdick2018.vecMul_uniform_of_mem_doublyStochastic),
   ("ergodic", ``Fosdick2018.existsUnique_isStationary),
   ("three_conditions", ``Fosdick2018.isUniformSampler_of_doublyStochastic),
   ("regular_connected_aperiodic", ``Fosdick2018.isUniformSampler_randomWalk),
   ("stub_loopy_graph_of_graphs", ``Fosdick2018.graphOfGraphs_loopyMultigraph),
   ("reciprocal_swap", ``Fosdick2018.swap_swap),
   ("reciprocated", ``Fosdick2018.graphOfGraphs_symm),
   ("stub_swaps_count", ``Fosdick2018.ncard_isSwap),
   ("Lemma 2.3", ``Fosdick2018.lemma2_3),
   ("stub_permute", ``Fosdick2018.swapsWithin_of_unlabel_eq),
   ("stub_lift", ``Fosdick2018.stronglyConnected_stubLabeled_iff),
   ("Lemma 2.4", ``Fosdick2018.lemma2_4),
   ("stub_single_edge", ``Fosdick2018.card_stubSpace_le_one),
   ("Lemma 2.5", ``Fosdick2018.lemma2_5),
   ("Theorem 2.6", ``Fosdick2018.theorem2_6),
   ("stub_graph_of_graphs", ``Fosdick2018.graphOfGraphs_apply_of_ne),
   ("stub_graph_of_graphs_loop", ``Fosdick2018.graphOfGraphs_apply_self),
   ("loop_swaps", ``Fosdick2018.ncard_swaps_creating_loops),
   ("loop_swaps_simple", ``Fosdick2018.ncard_swaps_creating_loops_simple),
   ("loop_swaps_not_constant", ``Fosdick2018.loop_swaps_not_constant),
   ("ignore_loops_simple", ``Fosdick2018.ncard_swaps_without_loops_simple),
   ("ignore_loops", ``Fosdick2018.not_isRegularDigraph_ignoring_loops),
   ("stub_regular_any", ``Fosdick2018.regular_of_subset),
   ("stub_aperiodic_any", ``Fosdick2018.aperiodic_of_subset),
   ("stub_MCMC_any", ``Fosdick2018.isUniformSampler_algorithm1),
   ("Lemma 2.8", ``Fosdick2018.lemma2_8),
   ("no_rejected_swaps", ``Fosdick2018.stubSpace_eq_of_degree_lt_two),
   ("no_rejected_whole_space", ``Fosdick2018.eq_stubSpace_of_no_rejected),
   ("Lemma 2.9", ``Fosdick2018.lemma2_9),
   ("Lemma 2.10", ``Fosdick2018.lemma2_10),
   ("Lemma 2.11", ``Fosdick2018.lemma2_11),
   ("Theorem 2.12", ``Fosdick2018.theorem2_12),
   ("Algorithm 1", ``Fosdick2018.algorithm1_eq_randomWalk),
   ("swap_unlabel", ``Fosdick2018.isSwap_unlabel_iff),
   ("vertex_conn_any", ``Fosdick2018.stronglyConnected_vertexGraphOfGraphs),
   ("Lemma 2.14", ``Fosdick2018.lemma2_14),
   ("single_loops_connected", ``Fosdick2018.swapsWithin_singleLoops),
   ("single_edges_disconnected", ``Fosdick2018.not_swapsWithin_singleEdges),
   ("vertex_aperiodic_any", ``Fosdick2018.aperiodic_vertexGraphOfGraphs),
   ("Lemma 2.15", ``Fosdick2018.lemma2_15),
   ("vertex_example_space", ``Fosdick2018.fig4_space),
   ("vertex_example", ``Fosdick2018.fig4a),
   ("vertex_example_stationary", ``Fosdick2018.fig4_stationary),
   ("vertex_example_not_regular", ``Fosdick2018.fig4_not_regular),
   ("vertex_example_b", ``Fosdick2018.fig4b),
   ("vertex_walk", ``Fosdick2018.randomWalk_vertexGraphOfGraphs),
   ("Lemma 2.16, table", ``Fosdick2018.ncard_isSwap_unlabel),
   ("loop_pair_rewire", ``Fosdick2018.pair_rewire_iff),
   ("Lemma 2.16, table", ``Fosdick2018.swapsTo_mul_accept2),
   ("alg_vertex_basic", ``Fosdick2018.algorithm2_apply_of_ne),
   ("vertex_regular_any", ``Fosdick2018.algorithm2_mem_doublyStochastic),
   ("Lemma 2.16", ``Fosdick2018.lemma2_16),
   ("vertex_MCMC_any", ``Fosdick2018.isUniformSampler_algorithm2),
   ("Theorem 2.17", ``Fosdick2018.theorem2_17),
   ("EdgeSwapCounts", ``Fosdick2018.ncard_swaps_at),
   ("EdgeSwapCases", ``Fosdick2018.swapsTo_swap),
   ("accept3_eq", ``Fosdick2018.accept3_eq),
   ("alg_vertex_complex_apply", ``Fosdick2018.algorithm3_apply),
   ("alg_vertex_complex_symm", ``Fosdick2018.algorithm3_mem_doublyStochastic),
   ("alg_vertex_complex_any", ``Fosdick2018.isUniformSampler_algorithm3),
   ("alg_vertex_complex", ``Fosdick2018.isUniformSampler_algorithm3_vertexSpace),
   ("alg3_ge_alg2", ``Fosdick2018.algorithm2_le_algorithm3),
   ("diameter_le", ``Fosdick2018.ediam_swapGraph_le),
   ("diameter_eq", ``Fosdick2018.ediam_swapGraph_eq),
   ("rejection_uniform", ``Fosdick2018.rejection_uniform),
   ("rejection_star", ``Fosdick2018.star_proportion),
   ("rejection_exponential", ``Fosdick2018.rejection_exponential),
   ("havel_hakimi", ``Fosdick2018.havelHakimi),
   ("havel_hakimi_not_uniform", ``Fosdick2018.havelHakimi_not_uniform),
   ("loopy_two_two_two", ``Fosdick2018.loopy_two_two_two),
   ("loopy_two_two_two_multiedge", ``Fosdick2018.not_stronglyConnected_two_two_two),
   ("loopy_connected", ``Fosdick2018.loopy_connected),
   ("loopy_exceptions", ``Fosdick2018.loopy_disconnected_iff),
   ("loopy_disconnected_zero", ``Fosdick2018.loopy_disconnected_zero),
   ("loopy_disconnected_nongraphical", ``Fosdick2018.loopy_disconnected_nongraphical),
   ("triangle_loop_connected", ``Fosdick2018.triangleLoop_connected),
   ("triangle_loop_vertex", ``Fosdick2018.isUniformSampler_triangleLoop_vertex),
   ("triangle_loop_stub", ``Fosdick2018.isUniformSampler_triangleLoop_stub),
   ("connected_connected", ``Fosdick2018.connectedSpace_connected),
   ("connected_loopy_disconnected", ``Fosdick2018.connected_loopy_disconnected),
   ("connected_sampler", ``Fosdick2018.isUniformSampler_connected),
   ("flipper_connectivity", ``Fosdick2018.IsFlip.joined_iff),
   ("flipper_degree", ``Fosdick2018.IsFlip.isSwap),
   ("flipper_no_loops", ``Fosdick2018.IsFlip.weight_self),
   ("flipper_not_connected", ``Fosdick2018.flipper_not_connected),
   ("flipper_not_uniform", ``Fosdick2018.flipper_not_uniform),
   ("flipper_uniform", ``Fosdick2018.flipper_uniform),
   ("directed_sums", ``Fosdick2018.sum_inDegree_eq_sum_outDegree),
   ("directed_triangle", ``Fosdick2018.directed_triangle),
   ("directed_connected", ``Fosdick2018.directed_connected),
   ("weighted_swap", ``Fosdick2018.weighted_swap),
   ("chung_lu", ``Fosdick2018.chungLu_expected_degree),
   ("erased_simple", ``Fosdick2018.allows_erased),
   ("erased_degrees", ``Fosdick2018.degree_erased_eq_iff),
   ("erased_deletions", ``Fosdick2018.expected_deletions_le),
   ("degree_matrix", ``Fosdick2018.degreeMatrix_row),
   ("degree_matrix_zero", ``Fosdick2018.degreeMatrix_zero),
   ("degree_one", ``Fosdick2018.degreeMatrix_one_one),
   ("triangles_disconnected", ``Fosdick2018.triangles_disconnected),
   ("stub_arrangements", ``Fosdick2018.unlabel_eq_iff_exists_relabel),
   ("identical_configurations", ``Fosdick2018.card_relabel_eq_self),
   ("card_stub", ``Fosdick2018.card_stubSpace_loopyMultigraph),
   ("Equation (1)", ``Fosdick2018.equation1),
   ("Equation (2)", ``Fosdick2018.equation2),
   ("Equation (3)", ``Fosdick2018.equation3),
   ("Equation (4)", ``Fosdick2018.equation4),
   ("only_simple", ``Fosdick2018.numLabelings_le),
   ("only_simple_spaces", ``Fosdick2018.numLabelings_constant_not_simple),
   ("simple_equivalent", ``Fosdick2018.mean_stubSpace_simple),
   ("simple_assign_labels", ``Fosdick2018.simple_assign_labels),
   ("reweighting", ``Fosdick2018.reweighting),
   ("conversion_enormous", ``Fosdick2018.conversion_unbounded),
   ("p_simple", ``Fosdick2018.card_iso),
   ("p_simple_degrees", ``Fosdick2018.card_iso_degrees),
   ("Equation (5)", ``Fosdick2018.assortativity_eq_pearson),
   ("r_range", ``Fosdick2018.abs_assortativity_le),
   ("clique_edges", ``Fosdick2018.card_clique),
   ("loopy_algorithms", ``Fosdick2018.isUniformSampler_loopy),
   ("r_zero", ``Fosdick2018.mean_assortativity),
   ("r_sign", ``Fosdick2018.mean_assortativity_sign),
   ("expected_edges", ``Fosdick2018.stubExpectation_adjacency),
   ("expected_edges_error", ``Fosdick2018.stubExpectation_adjacency_sub),
   ("chung_lu_edge", ``Fosdick2018.chungLu_expected_edge),
   ("chung_lu_other_spaces", ``Fosdick2018.chungLu_other_spaces),
   ("Equation (6)", ``Fosdick2018.modularity),
   ("Equation (7)", ``Fosdick2018.modularityGeneric),
   ("q_ckk_const", ``Fosdick2018.modularityGeneric_const),
   ("q_ckk_double", ``Fosdick2018.modularityGeneric_double),
   ("class_sums", ``Fosdick2018.sum_adjacency_class),
   ("expected_edges_generic", ``Fosdick2018.mean_weight_eq_degreeClassEdges),
   ("expected_edges_generic_stub", ``Fosdick2018.mean_weight_eq_degreeClassEdges_stub),
   ("expected_edges_generic_diag", ``Fosdick2018.mean_weight_eq_degreeClassEdges_self),
   ("expected_edges_generic_diag_stub", ``Fosdick2018.mean_weight_eq_degreeClassEdges_self_stub),
   ("simple_expectation", ``Fosdick2018.mean_weight_simple),
   ("simple_modularity", ``Fosdick2018.modularity_simple_asymptotic)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Fosdick2018/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Fosdick2018Challenge.isSymm_iff_existsUnique_weight,
   ``Fosdick2018Challenge.degree_eq_sum_weight,
   ``Fosdick2018Challenge.unlabel_eq_iff_weight,
   ``Fosdick2018Challenge.mem_vertexSpace,
   ``Fosdick2018Challenge.mem_stubSpace,
   ``Fosdick2018Challenge.IsSwap.degree_eq,
   ``Fosdick2018Challenge.fig1_vertex_count,
   ``Fosdick2018Challenge.fig1_stub_count,
   ``Fosdick2018Challenge.stubSpace_nonempty_iff,
   ``Fosdick2018Challenge.stubMatching_uniform,
   ``Fosdick2018Challenge.nonsimple_small_iff,
   ``Fosdick2018Challenge.nonsimple_not_small,
   ``Fosdick2018Challenge.graphOfGraphs_loopyMultigraph,
   ``Fosdick2018Challenge.graphOfGraphs_apply_of_ne,
   ``Fosdick2018Challenge.graphOfGraphs_apply_self,
   ``Fosdick2018Challenge.isUniformSampler_of_doublyStochastic,
   ``Fosdick2018Challenge.lemma2_3,
   ``Fosdick2018Challenge.lemma2_4,
   ``Fosdick2018Challenge.lemma2_5,
   ``Fosdick2018Challenge.algorithm1_eq_randomWalk,
   ``Fosdick2018Challenge.theorem2_6,
   ``Fosdick2018Challenge.lemma2_8,
   ``Fosdick2018Challenge.lemma2_9,
   ``Fosdick2018Challenge.lemma2_10,
   ``Fosdick2018Challenge.lemma2_11,
   ``Fosdick2018Challenge.theorem2_12,
   ``Fosdick2018Challenge.isUniformSampler_algorithm1,
   ``Fosdick2018Challenge.lemma2_14,
   ``Fosdick2018Challenge.lemma2_15,
   ``Fosdick2018Challenge.randomWalk_vertexGraphOfGraphs,
   ``Fosdick2018Challenge.ncard_isSwap_unlabel,
   ``Fosdick2018Challenge.swapsTo_mul_accept2,
   ``Fosdick2018Challenge.algorithm2_apply_of_ne,
   ``Fosdick2018Challenge.lemma2_16,
   ``Fosdick2018Challenge.theorem2_17,
   ``Fosdick2018Challenge.algorithm2_mem_doublyStochastic,
   ``Fosdick2018Challenge.isUniformSampler_algorithm2,
   ``Fosdick2018Challenge.isUniformSampler_algorithm3_vertexSpace,
   ``Fosdick2018Challenge.isUniformSampler_algorithm3,
   ``Fosdick2018Challenge.ncard_swaps_creating_loops,
   ``Fosdick2018Challenge.loop_swaps_not_constant,
   ``Fosdick2018Challenge.swapsWithin_singleLoops,
   ``Fosdick2018Challenge.ediam_swapGraph_le,
   ``Fosdick2018Challenge.ediam_swapGraph_eq,
   ``Fosdick2018Challenge.rejection_exponential,
   ``Fosdick2018Challenge.loopy_connected,
   ``Fosdick2018Challenge.loopy_disconnected_iff,
   ``Fosdick2018Challenge.loopy_disconnected_zero,
   ``Fosdick2018Challenge.isUniformSampler_loopy,
   ``Fosdick2018Challenge.isUniformSampler_triangleLoop_vertex,
   ``Fosdick2018Challenge.isUniformSampler_triangleLoop_stub,
   ``Fosdick2018Challenge.connectedSpace_connected,
   ``Fosdick2018Challenge.connected_loopy_disconnected,
   ``Fosdick2018Challenge.isUniformSampler_connected,
   ``Fosdick2018Challenge.equation1,
   ``Fosdick2018Challenge.equation2,
   ``Fosdick2018Challenge.equation3,
   ``Fosdick2018Challenge.equation4,
   ``Fosdick2018Challenge.numLabelings_le,
   ``Fosdick2018Challenge.mean_stubSpace_simple,
   ``Fosdick2018Challenge.nonsimple_more_common,
   ``Fosdick2018Challenge.nonsimple_vastly_more_common,
   ``Fosdick2018Challenge.loops_less_common,
   ``Fosdick2018Challenge.card_iso,
   ``Fosdick2018Challenge.abs_assortativity_le,
   ``Fosdick2018Challenge.mean_assortativity,
   ``Fosdick2018Challenge.mean_assortativity_sign,
   ``Fosdick2018Challenge.stubExpectation_adjacency,
   ``Fosdick2018Challenge.mean_weight_simple]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The roots of the modules that the audit covers: this repository's and those of the libraries it
requires. -/
meta def libraryRoots : List Name :=
  [`NetworkScience, `NetSciCommunityDetection, `NetSciNetworkGeneration, `NetSciSbm,
   `MarkovChains, `Karrer2011, `Peixoto2012, `Fosdick2018]

/-- Whether `m` is a module of the libraries: under one of `libraryRoots`, but not a Challenge. -/
meta def isLibraryModule (m : Name) : Bool :=
  libraryRoots.any (·.isPrefixOf m) && m.getString! != "Challenge"

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
