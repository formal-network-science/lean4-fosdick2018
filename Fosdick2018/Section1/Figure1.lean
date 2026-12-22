module

public import Fosdick2018.Section4.Enumeration

/-! # Figure 1: the graph spaces of the degree sequence `{2,2,1,1}` -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The isomorphism class of `G` among the graphs of `S`: the graphs that differ from `G` by a
permutation of the vertices. -/
def isoClass (S : Finset (LoopyMultigraph V)) (G : LoopyMultigraph V) :
    Finset (LoopyMultigraph V) :=
  {H ∈ S | ∃ σ : Equiv.Perm V, G.map (Sym2.map σ) = H}

/-- **Figure 1 (d)** (`fig1_vertex`). The six vertex-labeled loopy multigraphs with the degree
sequence `{2,2,1,1}`. -/
theorem fig1_vertexSpace :
    vertexSpace .loopyMultigraph ![2, 2, 1, 1] =
      {{s(0, 1), s(0, 2), s(1, 3)}, {s(0, 1), s(0, 3), s(1, 2)}, {s(0, 1), s(0, 1), s(2, 3)},
        {s(0, 0), s(1, 2), s(1, 3)}, {s(1, 1), s(0, 2), s(0, 3)}, {s(0, 0), s(1, 1), s(2, 3)}} := by
  sorry

open Classical in
/-- **Section 1.2, Figure 1 (d)** (`fig1_vertex_count`). Of the 6 vertex-labeled graphs, 3 have
self-loops, 2 are simple and 2 are connected. -/
theorem fig1_vertex_count :
    #(vertexSpace .loopyMultigraph ![2, 2, 1, 1]) = 6 ∧
      #{G ∈ vertexSpace .loopyMultigraph ![2, 2, 1, 1] | ∃ i, 0 < weight G i i} = 3 ∧
      #(vertexSpace .simple ![2, 2, 1, 1]) = 2 ∧
      #{G ∈ vertexSpace .loopyMultigraph ![2, 2, 1, 1] | IsConnected G} = 2 := by
  sorry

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
      numLabelings ![2, 2, 1, 1] {s(0, 0), s(1, 1), s(2, 3)} = 1 := by
  sorry

/-! ### Figure 2 -/

/-- **Figure 2** (`fig2`). The vertex-labeled graph with two parallel edges and the degree sequence
`{2,2}` corresponds to two stub-labeled graphs, and the one with a self-loop and an edge and the
degree sequence `{3,1}` to three. -/
theorem fig2 :
    numLabelings ![2, 2] {s(0, 1), s(0, 1)} = 2 ∧ numLabelings ![3, 1] {s(0, 0), s(0, 1)} = 3 := by
  sorry

/-- **Section 1.5** (`crossing`). Two parallel edges between `u` and `v` can be crossed: this makes
a different stub-labeled graph, with the same vertex-labeled graph. -/
theorem crossing {k : V → ℕ} {E : LoopyMultigraph (Stub k)} (hE : ∀ s, degree E s = 1) {u v : V}
    {i j : Fin (k u)} {p q : Fin (k v)}
    (h : {s(⟨u, i⟩, ⟨v, p⟩), s(⟨v, q⟩, ⟨u, j⟩)} ≤ E) :
    swap E ⟨u, i⟩ ⟨v, p⟩ ⟨v, q⟩ ⟨u, j⟩ ≠ E ∧
      unlabel (swap E ⟨u, i⟩ ⟨v, p⟩ ⟨v, q⟩ ⟨u, j⟩) = unlabel E := by
  sorry

open Classical in
/-- **Section 1.2, Figure 1 (c)** (`fig1_classes`). There are 4 isomorphism classes, one of which
consists of connected graphs. -/
theorem fig1_classes :
    #((vertexSpace .loopyMultigraph ![2, 2, 1, 1]).image
        (isoClass (vertexSpace .loopyMultigraph ![2, 2, 1, 1]))) = 4 ∧
      #({G ∈ vertexSpace .loopyMultigraph ![2, 2, 1, 1] | IsConnected G}.image
        (isoClass (vertexSpace .loopyMultigraph ![2, 2, 1, 1]))) = 1 := by
  sorry

end Fosdick2018
