module

public import Fosdick2018.Section4.Enumeration

/-! # Figure 1: the graph spaces of the degree sequence `{2,2,1,1}` -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V]

omit [DecidableEq V] in
/-- A graph is connected when no set of vertices other than the empty set and the set of all the
vertices is closed under the edges. -/
theorem enum_isConnected_iff [Nonempty V] {G : LoopyMultigraph V} :
    IsConnected G ↔
      ∀ s : Finset V, s.Nonempty → (∀ i ∈ s, ∀ j, s(i, j) ∈ G → j ∈ s) → s = univ := by
  classical
  constructor
  · rintro ⟨-, h⟩ s ⟨i, hi⟩ hs
    refine eq_univ_of_forall fun j => ?_
    have hj := h i j
    induction hj with
    | refl => exact hi
    | tail _ hab ih => exact hs _ ih _ hab
  · refine fun h => ⟨inferInstance, fun i j => ?_⟩
    have hs := h (univ.filter (Joined G i)) ⟨i, mem_filter.2 ⟨mem_univ i, .refl⟩⟩
      fun a ha b hab => mem_filter.2 ⟨mem_univ b, (mem_filter.1 ha).2.tail hab⟩
    exact (mem_filter.1 (hs ▸ mem_univ j)).2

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
  rw [vertexSpace_loopyMultigraph_eq]
  decide +kernel

open Classical in
/-- The connected graphs of Figure 1 are the two simple graphs. -/
theorem enum_fig1_connected :
    {G ∈ vertexSpace .loopyMultigraph ![2, 2, 1, 1] | IsConnected G} =
      vertexSpace .simple ![2, 2, 1, 1] := by
  rw [filter_congr fun G _ => enum_isConnected_iff, vertexSpace_loopyMultigraph_eq,
    vertexSpace_eq_filter]
  refine filter_congr fun G hG => ?_
  revert G
  decide +kernel

open Classical in
/-- **Section 1.2, Figure 1 (d)** (`fig1_vertex_count`). Of the 6 vertex-labeled graphs, 3 have
self-loops, 2 are simple and 2 are connected. -/
theorem fig1_vertex_count :
    #(vertexSpace .loopyMultigraph ![2, 2, 1, 1]) = 6 ∧
      #{G ∈ vertexSpace .loopyMultigraph ![2, 2, 1, 1] | ∃ i, 0 < weight G i i} = 3 ∧
      #(vertexSpace .simple ![2, 2, 1, 1]) = 2 ∧
      #{G ∈ vertexSpace .loopyMultigraph ![2, 2, 1, 1] | IsConnected G} = 2 := by
  have h : #(vertexSpace .simple ![2, 2, 1, 1]) = 2 := by
    rw [vertexSpace_eq_filter]; decide +kernel
  refine ⟨?_, ?_, h, by rw [enum_fig1_connected, h]⟩ <;> rw [vertexSpace_loopyMultigraph_eq] <;>
    decide +kernel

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
  have h4 : ∏ i, (![2, 2, 1, 1] i).factorial = 4 := by decide
  have h : #(stubSpace .simple ![2, 2, 1, 1]) = 8 := by
    rw [enum_card_stubSpace_simple, fig1_vertex_count.2.2.1, h4]
  refine ⟨?_, h, ?_, fun G hG => (equation1 hG).trans h4, ?_, ?_, ?_, ?_⟩
  · rw [enum_card_stubSpace_eq_sum]; decide +kernel
  · rw [stubSpace, enum_card_filter_stubLabeled _ IsConnected, enum_fig1_connected,
      ← enum_card_stubLabeled]
    exact h
  all_goals rw [enum_numLabelings_eq_quotient (by decide)]; decide +kernel

/-! ### Figure 2 -/

/-- **Figure 2** (`fig2`). The vertex-labeled graph with two parallel edges and the degree sequence
`{2,2}` corresponds to two stub-labeled graphs, and the one with a self-loop and an edge and the
degree sequence `{3,1}` to three. -/
theorem fig2 :
    numLabelings ![2, 2] {s(0, 1), s(0, 1)} = 2 ∧ numLabelings ![3, 1] {s(0, 0), s(0, 1)} = 3 := by
  constructor <;> rw [enum_numLabelings_eq_quotient (by decide)] <;> decide +kernel

omit [Fintype V] in
/-- **Section 1.5** (`crossing`). Two parallel edges between `u` and `v` can be crossed: this makes
a different stub-labeled graph, with the same vertex-labeled graph. -/
theorem crossing {k : V → ℕ} {E : LoopyMultigraph (Stub k)} (hE : ∀ s, degree E s = 1) {u v : V}
    {i j : Fin (k u)} {p q : Fin (k v)}
    (h : {s(⟨u, i⟩, ⟨v, p⟩), s(⟨v, q⟩, ⟨u, j⟩)} ≤ E) :
    swap E ⟨u, i⟩ ⟨v, p⟩ ⟨v, q⟩ ⟨u, j⟩ ≠ E ∧
      unlabel (swap E ⟨u, i⟩ ⟨v, p⟩ ⟨v, q⟩ ⟨u, j⟩) = unlabel E := by
  refine ⟨swap_ne_self hE h, ?_⟩
  rw [unlabel_swap h]
  exact Multiset.sub_add_cancel (unlabel_mono h)

open Classical in
/-- **Section 1.2, Figure 1 (c)** (`fig1_classes`). There are 4 isomorphism classes, one of which
consists of connected graphs. -/
theorem fig1_classes :
    #((vertexSpace .loopyMultigraph ![2, 2, 1, 1]).image
        (isoClass (vertexSpace .loopyMultigraph ![2, 2, 1, 1]))) = 4 ∧
      #({G ∈ vertexSpace .loopyMultigraph ![2, 2, 1, 1] | IsConnected G}.image
        (isoClass (vertexSpace .loopyMultigraph ![2, 2, 1, 1]))) = 1 := by
  rw [enum_fig1_connected, vertexSpace_loopyMultigraph_eq, vertexSpace_eq_filter]
  constructor <;> decide +kernel

end Fosdick2018
