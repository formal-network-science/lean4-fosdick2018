module

public import Fosdick2018.Section2.Regular
public import Fosdick2018.Section2.Connected
public import Fosdick2018.Section2.Aperiodic
public import Fosdick2018.Section2.SwapChain

/-! # Algorithm 1 and Theorems 2.6 and 2.12: sampling stub-labeled graphs -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-- **Algorithm 1** (`alg_stub`). On any space `T` of stub-labeled graphs with at least two edges,
Algorithm 1 is the random walk on the graph of graphs. -/
theorem algorithm1_eq_randomWalk {T : Finset (LoopyMultigraph (Stub k))}
    (hT : T ⊆ stubSpace .loopyMultigraph k) (hM : 2 ≤ numEdges k) :
    algorithm1 T = randomWalk (graphOfGraphs T) := by
  sorry

/-- **Section 2.3** (`stub_MCMC_any`). For any nonempty space `T` of stub-labeled graphs with degree
sequence `k` whose graph of graphs is strongly connected, Algorithm 1 samples uniformly from `T`. -/
theorem isUniformSampler_algorithm1 {T : Finset (LoopyMultigraph (Stub k))}
    (hT : T ⊆ stubSpace .loopyMultigraph k) (hne : T.Nonempty)
    (hconn : StronglyConnected (graphOfGraphs T)) : IsUniformSampler (algorithm1 T) := by
  sorry

/-- **Theorem 2.6** (`stub_MCMC`). A random walk on the graph of stub-labeled loopy multigraphs is
ergodic and has a uniform stationary distribution, when the graphs have at least two edges.
`algorithm1`, which resamples a graph with fewer than two edges (a case that Algorithm 1 leaves
open), has this property for every degree sequence. -/
theorem theorem2_6 (h : (stubSpace .loopyMultigraph k).Nonempty) :
    (2 ≤ numEdges k →
        IsUniformSampler (randomWalk (graphOfGraphs (stubSpace .loopyMultigraph k)))) ∧
      IsUniformSampler (algorithm1 (stubSpace .loopyMultigraph k)) := by
  sorry

/-- **Theorem 2.12** (`stub_MCMC_all`). A random walk on the graph of stub-labeled multigraphs or on
the graph of stub-labeled simple graphs is ergodic and has a uniform stationary distribution, when
the graphs have at least two edges. Algorithm 1 has this property for every degree sequence. -/
theorem theorem2_12 {κ : Kind} (hκ : κ = .multigraph ∨ κ = .simple)
    (h : (stubSpace κ k).Nonempty) :
    (2 ≤ numEdges k → IsUniformSampler (randomWalk (graphOfGraphs (stubSpace κ k)))) ∧
      IsUniformSampler (algorithm1 (stubSpace κ k)) := by
  sorry

end Fosdick2018
