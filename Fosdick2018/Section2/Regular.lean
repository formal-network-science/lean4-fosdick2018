module

public import Fosdick2018.Section2.GraphOfGraphs

/-! # Lemmas 2.3 and 2.8: graphs of stub-labeled graphs are regular -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-- **Proof of Lemma 2.3** (`stub_swaps_count`). From a stub-labeled graph with `M` edges, the
`M (M - 1)` possible double edge swaps lead to as many different graphs. -/
theorem ncard_isSwap {E : LoopyMultigraph (Stub k)} (hE : ∀ s, degree E s = 1) :
    {F | IsSwap E F}.ncard = numEdges k * (numEdges k - 1) := by
  have h := four_mul_ncard_isSwap hE (fun _ => True)
  simp only [and_true, Multiset.filter_true, card_swapQuads] at h
  have hc : E.card = numEdges k := (card_eq_numEdges hE).trans numEdges_one
  rw [hc] at h
  linarith

/-- **Section 2.3** (`stub_regular_any`). The graph of graphs of any subspace `T` of the
stub-labeled loopy multigraphs with degree sequence `k` is regular: each graph has `M (M - 1)`
outgoing and `M (M - 1)` incoming edges. -/
theorem regular_of_subset {T : Finset (LoopyMultigraph (Stub k))}
    (hT : T ⊆ stubSpace .loopyMultigraph k) (E : T) :
    ∑ E', graphOfGraphs T E E' = numEdges k * (numEdges k - 1) ∧
      ∑ E', graphOfGraphs T E' E = numEdges k * (numEdges k - 1) := by
  have h : ∑ E', graphOfGraphs T E E' = numEdges k * (numEdges k - 1) := by
    rw [sum_graphOfGraphs, ncard_isSwap (mem_stubSpace.1 (hT E.2)).1]
  exact ⟨h, by rw [← h]; exact Finset.sum_congr rfl fun E' _ => graphOfGraphs_symm _ _ _⟩

/-- **Lemma 2.3** (`stub_multi_regular`). The graph of stub-labeled loopy multigraphs is a regular
graph. -/
theorem lemma2_3 (k : V → ℕ) : IsRegularDigraph (graphOfGraphs (stubSpace .loopyMultigraph k)) := by
  exact ⟨_, regular_of_subset subset_rfl⟩

/-- **Lemma 2.8** (`stub_regular`). The graph of stub-labeled simple graphs and the graph of
stub-labeled multigraphs are regular graphs. -/
theorem lemma2_8 (k : V → ℕ) :
    IsRegularDigraph (graphOfGraphs (stubSpace .simple k)) ∧
      IsRegularDigraph (graphOfGraphs (stubSpace .multigraph k)) := by
  exact ⟨⟨_, regular_of_subset (stubSpace_subset _ k)⟩,
    ⟨_, regular_of_subset (stubSpace_subset _ k)⟩⟩

end Fosdick2018
