module

public import Fosdick2018.Section2.Algorithm2
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-! # Further claims of Section 2

The effect of single swaps, the chain of Figure 4, the footnotes on swaps that create self-loops and
on graphs with single self-loops, and the diameters of the graphs of graphs. -/

@[expose] public section

open Finset

namespace Fosdick2018

section Swap

variable {α : Type*} [DecidableEq α]

/-- **Section 2.1** (`swap_creates_loop`). The swap `(u,x), (u,y) ⇝ (u,u), (x,y)` of two edges that
share the vertex `u` creates a self-loop. -/
theorem swap_creates_loop {G : LoopyMultigraph α} {u x y : α} :
    0 < weight (swap G u x u y) u u := by
  sorry

/-- **Section 2.1** (`swap_creates_multiedge`). A swap that produces an edge that is there already,
and that it does not remove, creates a multiedge. -/
theorem swap_creates_multiedge {G : LoopyMultigraph α} {u v x y : α}
    (h : s(u, x) ∈ G - {s(u, v), s(x, y)}) : 2 ≤ weight (swap G u v x y) u x := by
  sorry

end Swap

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-! ### Figure 4 -/

/-- The graph `G₁` of Figure 4, with the self-loop `(x,x)` and the edge `(u,v)`, for `x = 0`,
`u = 1`, `v = 2`. -/
def fig4G₁ : LoopyMultigraph (Fin 3) := {s(0, 0), s(1, 2)}

/-- The graph `G₂` of Figure 4, with the edges `(u,x)` and `(v,x)`. -/
def fig4G₂ : LoopyMultigraph (Fin 3) := {s(1, 0), s(2, 0)}

/-- **Figure 4** (`vertex_example_space`). The vertex-labeled loopy multigraphs with the degree
sequence `{2,1,1}` are `G₁` and `G₂`. -/
theorem fig4_space : vertexSpace .loopyMultigraph ![2, 1, 1] = {fig4G₁, fig4G₂} := by
  sorry

theorem fig4G₁_mem : fig4G₁ ∈ vertexSpace .loopyMultigraph ![2, 1, 1] := by
  simp [fig4_space]

theorem fig4G₂_mem : fig4G₂ ∈ vertexSpace .loopyMultigraph ![2, 1, 1] := by
  simp [fig4_space]

/-- **Figure 4 (a)** (`vertex_example`). The random walk on the graph of vertex-labeled loopy
multigraphs with the degree sequence `{2,1,1}` goes from `G₁` to `G₂` with probability `1`, and from
`G₂` to `G₁` with probability `1/2`. -/
theorem fig4a :
    randomWalk (vertexGraphOfGraphs ![2, 1, 1] (vertexSpace .loopyMultigraph ![2, 1, 1]))
        ⟨fig4G₁, fig4G₁_mem⟩ ⟨fig4G₂, fig4G₂_mem⟩ = 1 ∧
      randomWalk (vertexGraphOfGraphs ![2, 1, 1] (vertexSpace .loopyMultigraph ![2, 1, 1]))
        ⟨fig4G₂, fig4G₂_mem⟩ ⟨fig4G₁, fig4G₁_mem⟩ = 1 / 2 := by
  sorry

/-- **Section 2.4** (`vertex_example_stationary`). The unique stationary distribution of this random
walk is not uniform: it is `(1/3, 2/3)`. -/
theorem fig4_stationary (π : vertexSpace .loopyMultigraph ![2, 1, 1] → ℝ) (hπ : ∑ G, π G = 1) :
    Matrix.vecMul π (randomWalk
        (vertexGraphOfGraphs ![2, 1, 1] (vertexSpace .loopyMultigraph ![2, 1, 1]))) = π ↔
      π ⟨fig4G₁, fig4G₁_mem⟩ = 1 / 3 ∧ π ⟨fig4G₂, fig4G₂_mem⟩ = 2 / 3 := by
  sorry

/-- **Figure 4** (`vertex_example_not_regular`). The graph of vertex-labeled loopy multigraphs with
the degree sequence `{2,1,1}` is not regular. -/
theorem fig4_not_regular :
    ¬ IsRegularDigraph
      (vertexGraphOfGraphs ![2, 1, 1] (vertexSpace .loopyMultigraph ![2, 1, 1])) := by
  sorry

/-- **Figure 4 (b)** (`vertex_example_b`). Algorithm 2 rejects the swap from `G₁` to `G₂` with
probability `1/2`: both transitions have probability `1/2`. -/
theorem fig4b :
    algorithm2 (vertexSpace .loopyMultigraph ![2, 1, 1])
        ⟨fig4G₁, fig4G₁_mem⟩ ⟨fig4G₂, fig4G₂_mem⟩ = 1 / 2 ∧
      algorithm2 (vertexSpace .loopyMultigraph ![2, 1, 1])
        ⟨fig4G₂, fig4G₂_mem⟩ ⟨fig4G₁, fig4G₁_mem⟩ = 1 / 2 := by
  sorry

/-! ### Swaps that create self-loops -/

/-- **Section 2.3, footnote** (`loop_swaps`). In a stub-labeled multigraph without self-loops, the
number of the double edge swaps that create a self-loop is `∑ C(k_i, 2) - ∑ C(w_ij, 2)`, the second
sum over the pairs of vertices joined by an edge. The paper gives `∑ C(k_i, 2)`, which counts
twice a swap that creates two self-loops from two parallel edges. -/
theorem ncard_swaps_creating_loops {E : LoopyMultigraph (Stub k)}
    (hE : E ∈ stubSpace .multigraph k) :
    {F | IsSwap E F ∧ ∃ i, 0 < weight (unlabel F) i i}.ncard +
      ∑ e ∈ (unlabel E).toFinset, ((unlabel E).count e).choose 2 = ∑ i, (k i).choose 2 := by
  sorry

/-- **Section 2.3, footnote** (`loop_swaps_simple`). In a stub-labeled simple graph exactly
`∑ C(k_i, 2)` double edge swaps create self-loops. -/
theorem ncard_swaps_creating_loops_simple {E : LoopyMultigraph (Stub k)}
    (hE : E ∈ stubSpace .simple k) :
    {F | IsSwap E F ∧ ∃ i, 0 < weight (unlabel F) i i}.ncard = ∑ i, (k i).choose 2 := by
  sorry

/-- **Section 2.3, footnote** (`loop_swaps_not_constant`). For multigraphs the number of the swaps
that create self-loops depends on the graph: with the degree sequence `{2,2,1,1}` it is `2` for some
stub-labeled multigraphs and `1` for others. -/
theorem loop_swaps_not_constant :
    ∃ E ∈ stubSpace .multigraph ![2, 2, 1, 1], ∃ F ∈ stubSpace .multigraph ![2, 2, 1, 1],
      {E' | IsSwap E E' ∧ ∃ i, 0 < weight (unlabel E') i i}.ncard = 2 ∧
      {F' | IsSwap F F' ∧ ∃ i, 0 < weight (unlabel F') i i}.ncard = 1 := by
  sorry

/-- **Section 2.3, footnote** (`ignore_loops_simple`). For simple graphs, regularity is preserved
when the swaps that create self-loops are ignored: the number of the other swaps does not depend on
the graph. -/
theorem ncard_swaps_without_loops_simple {E : LoopyMultigraph (Stub k)}
    (hE : E ∈ stubSpace .simple k) :
    {F | IsSwap E F ∧ ∀ i, weight (unlabel F) i i = 0}.ncard + ∑ i, (k i).choose 2 =
      numEdges k * (numEdges k - 1) := by
  sorry

open Classical in
/-- **Section 2.3, footnote** (`ignore_loops`). For multigraphs, regularity is not preserved when
the swaps that create self-loops are ignored, with the degree sequence `{2,2,1,1}`. The paper says
that it is, in all spaces of graphs without self-loops. -/
theorem not_isRegularDigraph_ignoring_loops :
    ¬ IsRegularDigraph fun E E' : stubSpace .multigraph ![2, 2, 1, 1] =>
      if IsSwap (E : LoopyMultigraph (Stub ![2, 2, 1, 1])) E' then 1 else 0 := by
  sorry

/-! ### Graphs with single self-loops or single edges -/

/-- **Section 2.4, footnote** (`single_loops_connected`). The space of the graphs that may have
multiedges and at most one self-loop at each vertex is connected under double edge swaps, for every
degree sequence (Nishimura 2017, arXiv:1704.01951). -/
theorem swapsWithin_singleLoops (k : V → ℕ) :
    let S := {G ∈ vertexSpace .loopyMultigraph k | ∀ i, weight G i i ≤ 1}
    ∀ G ∈ S, ∀ H ∈ S, SwapsWithin S G H := by
  sorry

/-- **Section 2.4, footnote** (`single_edges_disconnected`). The space of the graphs that may have
several self-loops at a vertex but only single edges between distinct vertices is disconnected under
double edge swaps for some degree sequences, such as `{2,2,2}` (Nishimura 2017,
arXiv:1704.01951). -/
theorem not_swapsWithin_singleEdges :
    let S := {G ∈ vertexSpace .loopyMultigraph ![2, 2, 2] | ∀ i j, i ≠ j → weight G i j ≤ 1}
    ∃ G ∈ S, ∃ H ∈ S, ¬ SwapsWithin S G H := by
  sorry

/-! ### Diameters -/

/-- **Section 2.5** (`diameter_le`). The diameter of a graph of vertex-labeled graphs is at most
that of the corresponding graph of stub-labeled graphs. -/
theorem ediam_swapGraph_le {S : Finset (LoopyMultigraph V)}
    (hS : S ⊆ vertexSpace .loopyMultigraph k) :
    (swapGraph S).ediam ≤ (swapGraph (stubLabeled k S)).ediam := by
  sorry

/-- **Section 2.5** (`diameter_eq`). The two diameters can be equal: they are both `1` for the
degree sequence `{2,1,1}`, which has two vertex-labeled and three stub-labeled graphs. The paper
says that the first is always smaller. -/
theorem ediam_swapGraph_eq :
    (swapGraph (vertexSpace .loopyMultigraph ![2, 1, 1])).ediam = 1 ∧
      (swapGraph (stubSpace .loopyMultigraph ![2, 1, 1])).ediam = 1 := by
  sorry

end Fosdick2018
