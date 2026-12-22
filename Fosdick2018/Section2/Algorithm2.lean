module

public import Fosdick2018.Section2.Connected
public import Fosdick2018.Section2.Aperiodic
public import Fosdick2018.Section2.SwapChain
public import Fosdick2018.Section2.Algorithm1

/-! # Algorithm 2, Lemma 2.16 and Theorem 2.17: sampling vertex-labeled graphs -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-- **Section 2.4** (`vertex_walk`). The random walk on the graph of the vertex-labeled graphs of a
space is the chain that makes every swap within the space, applied to the vertex-labeled graphs. -/
theorem randomWalk_vertexGraphOfGraphs {S : Finset (LoopyMultigraph V)}
    (hS : S ⊆ vertexSpace .loopyMultigraph k) (hM : 2 ≤ numEdges k) :
    randomWalk (vertexGraphOfGraphs k S) = algorithm1 S := by
  sorry

/-- **Lemma 2.16, table** (`swap_table_count`). Of the double edge swaps of a stub-labeled graph `E`
that corresponds to `G`, the number that lead to a stub-labeled graph corresponding to
`G' = swap G u v x y`, when `G' ≠ G`. -/
theorem ncard_isSwap_unlabel {E : LoopyMultigraph (Stub k)} (hE : ∀ s, degree E s = 1)
    {u v x y : V} (h : {s(u, v), s(x, y)} ≤ unlabel E)
    (hne : swap (unlabel E) u v x y ≠ unlabel E) :
    {F | IsSwap E F ∧ unlabel F = swap (unlabel E) u v x y}.ncard =
      swapsTo (unlabel E) u v x y := by
  sorry

/-- **Lemma 2.16, table** (`swap_table`). For every swap, the number of possible stub-labeled swaps
times the probability with which Algorithm 2 performs the swap is
one. -/
theorem swapsTo_mul_accept2 {G : LoopyMultigraph V} {u v x y : V} (h : {s(u, v), s(x, y)} ≤ G) :
    swapsTo G u v x y * accept2 G u v x y = 1 := by
  sorry

open Classical in
/-- **Section 2.4** (`alg_vertex_basic`). Algorithm 2 gives to all the swaps `G → G'`, `G ≠ G'`,
within any space the probability `1 / (M (M - 1))`. -/
theorem algorithm2_apply_of_ne {S : Finset (LoopyMultigraph V)} {G G' : S} (hne : G ≠ G') :
    algorithm2 S G G' =
      if IsSwap (G : LoopyMultigraph V) G' then 1 / (G.1.card * (G.1.card - 1) : ℝ) else 0 := by
  sorry

/-- **Section 2.4** (`vertex_regular_any`). For any space `S` of graphs, Algorithm 2 has a doubly
stochastic transition matrix. -/
theorem algorithm2_mem_doublyStochastic (S : Finset (LoopyMultigraph V)) :
    algorithm2 S ∈ doublyStochastic ℝ S := by
  sorry

/-- **Lemma 2.16** (`vertex_regular_s`). A Markov chain on the vertex-labeled loopy multigraphs,
multigraphs or simple graphs with transition probabilities given by Algorithm 2 has a doubly
stochastic transition matrix. -/
theorem lemma2_16 (k : V → ℕ) :
    algorithm2 (vertexSpace .loopyMultigraph k) ∈ doublyStochastic ℝ _ ∧
      algorithm2 (vertexSpace .multigraph k) ∈ doublyStochastic ℝ _ ∧
      algorithm2 (vertexSpace .simple k) ∈ doublyStochastic ℝ _ := by
  sorry

/-- **Section 2.4** (`vertex_MCMC_any`). For any nonempty space `S` of graphs with degree sequence `k`
whose graph of vertex-labeled graphs is strongly connected, Algorithm 2 samples uniformly from
`S`. -/
theorem isUniformSampler_algorithm2 {S : Finset (LoopyMultigraph V)}
    (hS : S ⊆ vertexSpace .loopyMultigraph k) (hne : S.Nonempty)
    (hconn : StronglyConnected (vertexGraphOfGraphs k S)) :
    IsUniformSampler (algorithm2 S) := by
  sorry

/-- **Theorem 2.17** (`vertex_MCMC_all`). A Markov chain on the graphs of vertex-labeled loopy
multigraphs, multigraphs or simple graphs with transition probabilities given by Algorithm 2 is
ergodic and has a uniform stationary distribution. -/
theorem theorem2_17 {κ : Kind} (hκ : κ = .loopyMultigraph ∨ κ = .multigraph ∨ κ = .simple)
    (h : (vertexSpace κ k).Nonempty) : IsUniformSampler (algorithm2 (vertexSpace κ k)) := by
  sorry

end Fosdick2018
