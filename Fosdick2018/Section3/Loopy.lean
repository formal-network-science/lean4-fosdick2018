module

public import Fosdick2018.Section2.Algorithm3
public import Fosdick2018.External.Nishimura2018.DoubleSwaps

/-! # Section 3.2: loopy graphs -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-- **Section 3.2** (`loopy_two_two_two`). The loopy graphs with the degree sequence `{2,2,2}` are
the triangle and the graph of three self-loops. -/
theorem loopy_two_two_two :
    vertexSpace .loopy ![2, 2, 2] =
      {{s(0, 1), s(1, 2), s(2, 0)}, {s(0, 0), s(1, 1), s(2, 2)}} := by
  sorry

/-- **Section 3.2** (`loopy_two_two_two_multiedge`). On both graphs every double edge swap creates a
multiedge, so that the space of loopy graphs is not connected, whether stub- or vertex-labeled. -/
theorem not_stronglyConnected_two_two_two :
    (∀ G ∈ vertexSpace .loopy ![2, 2, 2], ∀ H, IsSwap G H → G = H ∨ ¬ H.Nodup) ∧
      ¬ StronglyConnected (vertexGraphOfGraphs ![2, 2, 2] (vertexSpace .loopy ![2, 2, 2])) ∧
      ¬ StronglyConnected (graphOfGraphs (stubSpace .loopy ![2, 2, 2])) := by
  sorry

/-- **Section 3.2** (`loopy_connected`). The space of loopy graphs is connected for any degree
sequence that can wire a simple graph and whose positive degrees are neither all `2`, the degree
sequence of a cycle, nor all `n - 1`, the degree sequence of a clique, for `n` the number of
positive degrees (Nishimura 2018). The paper does not set aside the vertices of degree zero
(`loopy_disconnected_zero`), and calls the first exception the degree sequence of a path. -/
theorem loopy_connected (hgraph : (vertexSpace .simple k).Nonempty)
    (htwo : ¬ ∀ i, 0 < k i → k i = 2) (hclique : ¬ ∀ i, 0 < k i → k i + 1 = #{j | 0 < k j}) :
    StronglyConnected (graphOfGraphs (stubSpace .loopy k)) ∧
      StronglyConnected (vertexGraphOfGraphs k (vertexSpace .loopy k)) := by
  sorry

/-- **Section 3.2** (`loopy_exceptions`). For at least three positive degrees the two exceptions are
necessary: these are exactly the degree sequences of simple graphs whose space of loopy graphs is
not connected. -/
theorem loopy_disconnected_iff (hgraph : (vertexSpace .simple k).Nonempty) :
    ¬ StronglyConnected (vertexGraphOfGraphs k (vertexSpace .loopy k)) ↔
      3 ≤ #{j | 0 < k j} ∧
        ((∀ i, 0 < k i → k i = 2) ∨ ∀ i, 0 < k i → k i + 1 = #{j | 0 < k j}) := by
  sorry

/-- **Section 3.2** (`loopy_disconnected_zero`). The degree sequence `{2,2,2,0}` can wire a simple
graph and is not constant, and its space of loopy graphs is not connected. -/
theorem loopy_disconnected_zero :
    (vertexSpace .simple ![2, 2, 2, 0]).Nonempty ∧
      ¬ StronglyConnected
        (vertexGraphOfGraphs ![2, 2, 2, 0] (vertexSpace .loopy ![2, 2, 2, 0])) := by
  sorry

/-- **Section 5.1, footnote** (`loopy_algorithms`). When the space of loopy graphs is connected
under double edge swaps, the algorithms of Section 2 sample uniformly from it. -/
theorem isUniformSampler_loopy (hgraph : (vertexSpace .simple k).Nonempty)
    (htwo : ¬ ∀ i, 0 < k i → k i = 2) (hclique : ¬ ∀ i, 0 < k i → k i + 1 = #{j | 0 < k j}) :
    IsUniformSampler (algorithm1 (stubSpace .loopy k)) ∧
      IsUniformSampler (algorithm2 (vertexSpace .loopy k)) ∧
      IsUniformSampler (algorithm3 (vertexSpace .loopy k)) := by
  sorry

/-! ### Triangle-loop swaps -/

/-- **Section 3.2** (`triangle_loop_connected`). Double edge swaps and triangle-loop swaps together
connect the space of loopy graphs, for every degree sequence (Nishimura 2018). -/
theorem triangleLoop_connected {G H : LoopyMultigraph V} (hG : G ∈ vertexSpace .loopy k)
    (hH : H ∈ vertexSpace .loopy k) :
    Relation.ReflTransGen (fun G H => (IsSwap G H ∨ IsTriangleLoopSwap id G H) ∧
      H ∈ vertexSpace .loopy k) G H := by
  sorry

/-- **Section 3.2** (`triangle_loop_vertex`). Algorithm 2, modified to make a triangle-loop swap
occasionally, samples uniformly from the vertex-labeled loopy graphs, for every degree sequence. -/
theorem isUniformSampler_triangleLoop_vertex {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    (hne : (vertexSpace .loopy k).Nonempty) :
    IsUniformSampler ((1 - ε) • algorithm2 (vertexSpace .loopy k) +
      ε • triangleLoopChain id 1 (vertexSpace .loopy k)) := by
  sorry

/-- **Section 3.2** (`triangle_loop_stub`). Algorithm 1, modified to make a triangle-loop swap
occasionally, samples uniformly from the stub-labeled loopy graphs, for every degree sequence. -/
theorem isUniformSampler_triangleLoop_stub {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    (hne : (stubSpace .loopy k).Nonempty) :
    IsUniformSampler ((1 - ε) • algorithm1 (stubSpace .loopy k) +
      ε • triangleLoopChain Sigma.fst 8 (stubSpace .loopy k)) := by
  sorry

end Fosdick2018
