module

public import Fosdick2018.Graph.Swaps
public import NetworkScience.Multigraph.Basic
public import NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching

/-! # Simple graphs and multigraphs of the libraries as loopy multigraphs

The simple graphs of Mathlib are the loopy multigraphs of the kind `Kind.simple`, with the same
degrees, and a switching of `External.Taylor1981` is a double edge swap. The multigraphs of
`NetworkScience` are the loopy multigraphs, by the number of edges on each unordered pair of
vertices. -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V]

open Classical in
/-- The loopy multigraph of a simple graph: the set of its edges. -/
noncomputable def ofSimpleGraph (G : SimpleGraph V) : LoopyMultigraph V := G.edgeFinset.val

omit [DecidableEq V] in
theorem mem_ofSimpleGraph {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ ofSimpleGraph G ↔ e ∈ G.edgeSet := by
  classical
  rw [ofSimpleGraph, Finset.mem_val, SimpleGraph.mem_edgeFinset]

omit [DecidableEq V] in
theorem allows_ofSimpleGraph (G : SimpleGraph V) : Kind.simple.Allows (ofSimpleGraph G) := by
  exact allows_simple.2 ⟨fun e he => G.not_isDiag_of_mem_edgeSet (mem_ofSimpleGraph.1 he),
    Finset.nodup _⟩

theorem weight_ofSimpleGraph (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    weight (ofSimpleGraph G) i j = if G.Adj i j then 1 else 0 := by
  rw [weight, Multiset.count_eq_of_nodup (allows_simple.1 (allows_ofSimpleGraph G)).2]
  simp only [mem_ofSimpleGraph, SimpleGraph.mem_edgeSet]

omit [DecidableEq V] in
theorem ofSimpleGraph_injective : Function.Injective (ofSimpleGraph (V := V)) := by
  intro G H h
  ext i j
  rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeSet, ← mem_ofSimpleGraph, h,
    mem_ofSimpleGraph]

theorem degree_ofSimpleGraph (G : SimpleGraph V) (i : V) :
    degree (ofSimpleGraph G) i = Nat.card (G.neighborSet i) := by
  classical
  have h : ∀ e ∈ ofSimpleGraph G, e.toMultiset.count i = if i ∈ e then 1 else 0 := by
    intro e he
    induction e with
    | h a b =>
      have hab : a ≠ b := G.ne_of_adj (mem_ofSimpleGraph.1 he)
      rw [count_toMultiset_mk]
      by_cases h1 : i = a
      · subst h1; simp [hab]
      · simp [h1]
  rw [degree, Multiset.map_congr rfl h, Nat.card_eq_fintype_card,
    SimpleGraph.card_neighborSet_eq_degree,
    ← SimpleGraph.card_incidenceFinset_eq_degree, SimpleGraph.incidenceFinset_eq_filter,
    card_filter]
  rfl

omit [DecidableEq V] in
/-- The loopy multigraphs of the kind `Kind.simple` are the simple graphs. -/
theorem exists_ofSimpleGraph {G : LoopyMultigraph V} (h : Kind.simple.Allows G) :
    ∃ H : SimpleGraph V, ofSimpleGraph H = G := by
  classical
  obtain ⟨h1, h2⟩ := allows_simple.1 h
  refine ⟨SimpleGraph.fromEdgeSet {e | e ∈ G}, ?_⟩
  refine (Multiset.Nodup.ext (Finset.nodup _) h2).2 fun e => ?_
  rw [← ofSimpleGraph, mem_ofSimpleGraph, SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨fun h => h.1, fun h => ⟨h, h1 e h⟩⟩

/-- A switching of simple graphs is a double edge swap. -/
theorem isSwap_ofSimpleGraph {G H : SimpleGraph V} (h : SimpleGraph.SwitchStep G H) :
    IsSwap (ofSimpleGraph G) (ofSimpleGraph H) := by
  classical
  obtain ⟨u, v, x, y, huv, hxy, huy, hxv, h1, h2, hne, hE⟩ := h
  have hP : ({s(u, v), s(y, x)} : LoopyMultigraph V) ≤ ofSimpleGraph G := by
    refine pair_le_iff.2 ⟨mem_ofSimpleGraph.2 huv, ?_⟩
    rw [Sym2.eq_swap (a := y)]
    exact (Multiset.mem_erase_of_ne (Ne.symm hne)).2 (mem_ofSimpleGraph.2 hxy)
  refine ⟨u, v, y, x, hP, ?_⟩
  have hnd : (ofSimpleGraph G).Nodup := Finset.nodup _
  have hne' : s(u, y) ≠ s(v, x) := by
    intro h
    rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, h'⟩
    · exact huv.ne h
    · exact hne (by rw [h, h'])
  have hmem : ∀ {e}, e ∈ ({s(u, y), s(v, x)} : LoopyMultigraph V) → e ∉ ofSimpleGraph G := by
    intro e he he'
    rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact h1 (mem_ofSimpleGraph.1 he')
    · exact h2 (mem_ofSimpleGraph.1 he').symm
  refine (Multiset.Nodup.ext (Finset.nodup _) ?_).2 fun e => ?_
  · refine Multiset.nodup_add.2 ⟨Multiset.nodup_of_le tsub_le_self hnd, by simpa using hne', ?_⟩
    exact Multiset.disjoint_left.2 fun he he' => hmem he' (Multiset.mem_of_le tsub_le_self he)
  · rw [← ofSimpleGraph, mem_ofSimpleGraph, hE, swap, Multiset.mem_add,
      Multiset.mem_sub_of_nodup hnd, mem_ofSimpleGraph]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rw [Sym2.eq_swap (a := y) (b := x), Sym2.eq_swap (a := v) (b := x)]

/-- The adjacency counts and the degrees of `NetworkScience.Multigraph` are those of the loopy
multigraph with the same edges. -/
theorem degree_equivMultiset (G : NetworkScience.Multigraph V) (i : V) :
    degree (NetworkScience.Multigraph.equivMultiset G) i = G.degree i := by
  rw [degree_eq_sum, NetworkScience.Multigraph.degree]
  simp only [weight, NetworkScience.Multigraph.count_equivMultiset]
  rw [← Finset.sum_add_sum_compl {i}, ← Finset.sum_add_sum_compl {i} fun j => G.adj i j]
  rw [Finset.sum_singleton, Finset.sum_singleton, NetworkScience.Multigraph.adj_self]
  have : ∑ j ∈ {i}ᶜ, G.adj i j = ∑ j ∈ {i}ᶜ, G.mult s(i, j) := Finset.sum_congr rfl fun j hj =>
    NetworkScience.Multigraph.adj_of_ne G (by simpa [eq_comm] using hj)
  rw [this]
  ring

theorem weight_equivMultiset (G : NetworkScience.Multigraph V) (i j : V) :
    weight (NetworkScience.Multigraph.equivMultiset G) i j = G.mult s(i, j) := by
  rw [weight, NetworkScience.Multigraph.count_equivMultiset]

end Fosdick2018
