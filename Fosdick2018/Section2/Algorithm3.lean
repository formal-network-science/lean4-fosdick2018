module

public import Fosdick2018.Section2.Algorithm2

/-! # The algorithm of the supplementary materials (Algorithm SM1) -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-- **Figure 5** (`EdgeSwapCases`), the reverse swaps. For a swap that changes the graph, the number
of the possible swaps that undo it is computed in the originating graph as `SwapsFrom`: with
`a = w_ux` and `b = w_vy`, it is `(a + 1) (b + 1)` for two different edges `(u,x)` and `(v,y)`, and
`(a + 2) (a + 1) / 2` when they are the same, times two when one of them is a self-loop. -/
theorem swapsTo_swap {G : LoopyMultigraph V} {u v x y : V} (h : {s(u, v), s(x, y)} ≤ G)
    (hne : swap G u v x y ≠ G) :
    swapsTo (swap G u v x y) u x v y =
      (if s(u, x) = s(v, y) then (weight G u x + 2) * (weight G u x + 1) / 2
        else (weight G u x + 1) * (weight G v y + 1)) * if u = x ∨ v = y then 2 else 1 := by
  sorry

/-- **Supplementary materials** (`accept3_eq`). The algorithm makes a swap that changes the graph
with probability `min(1, SwapsFrom / SwapsTo)`, the numbers of reverse and of forward swaps. On four
distinct vertices the numbers of edges after the swap are `w_ux + 1` and `w_vy + 1`; the example in
Section 2.4 prints the ratio without the `+ 1`. -/
theorem accept3_eq {G : LoopyMultigraph V} {u v x y : V} (h : {s(u, v), s(x, y)} ≤ G)
    (hne : swap G u v x y ≠ G) :
    accept3 G u v x y =
      min 1 ((swapsTo (swap G u v x y) u x v y : ℝ) / swapsTo G u v x y) := by
  sorry

/-- **Supplementary materials** (`alg_vertex_complex_apply`). The probability of a transition `G →
G'`, `G ≠ G'`, is that of the less frequent of the swap and its reverse. -/
theorem algorithm3_apply {S : Finset (LoopyMultigraph V)} {G G' : S} (hne : G ≠ G') {u v x y : V}
    (h : {s(u, v), s(x, y)} ≤ (G : LoopyMultigraph V))
    (h' : (G' : LoopyMultigraph V) = swap G u v x y) :
    algorithm3 S G G' =
      min (swapsTo G.1 u v x y) (swapsTo G'.1 u x v y) / (G.1.card * (G.1.card - 1) : ℝ) := by
  sorry

/-- The algorithm of the supplementary materials makes every transition to another graph with at
least the probability of Algorithm 2 (`alg3_ge_alg2`). The paper calls it more efficient. -/
theorem algorithm2_le_algorithm3 {S : Finset (LoopyMultigraph V)} {G G' : S} (hne : G ≠ G') :
    algorithm2 S G G' ≤ algorithm3 S G G' := by
  sorry

/-- **Supplementary materials** (`alg_vertex_complex_any`). For any nonempty space `S` of graphs
with degree sequence `k` whose graph of vertex-labeled graphs is strongly connected, the algorithm
of the supplementary materials samples uniformly from `S`. -/
theorem isUniformSampler_algorithm3 {S : Finset (LoopyMultigraph V)}
    (hS : S ⊆ vertexSpace .loopyMultigraph k) (hne : S.Nonempty)
    (hconn : StronglyConnected (vertexGraphOfGraphs k S)) :
    IsUniformSampler (algorithm3 S) := by
  sorry

/-- **Supplementary materials** (`alg_vertex_complex`). The algorithm samples uniformly from the
spaces of vertex-labeled simple graphs, multigraphs and loopy multigraphs. -/
theorem isUniformSampler_algorithm3_vertexSpace {κ : Kind}
    (hκ : κ = .loopyMultigraph ∨ κ = .multigraph ∨ κ = .simple)
    (h : (vertexSpace κ k).Nonempty) : IsUniformSampler (algorithm3 (vertexSpace κ k)) := by
  sorry

end Fosdick2018
