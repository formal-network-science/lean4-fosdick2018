module

public import Fosdick2018.Graph.Basic

/-! # Section 1.2: adjacency matrices and stub-isomorphism -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-- **Section 1.2** (`adjacency_bijection`). There is a bijection between vertex-labeled graphs and
adjacency matrices: a matrix of natural numbers is symmetric if and only if it is the adjacency
matrix of a graph, and then of exactly one. -/
theorem isSymm_iff_existsUnique_weight (A : Matrix V V ℕ) :
    A.IsSymm ↔ ∃! G : LoopyMultigraph V, Matrix.of (weight G) = A := by
  sorry

/-- The degree of a vertex is the sum of its row of the adjacency matrix, its self-loops counted
twice (`degree_row`). -/
theorem degree_eq_sum_weight (G : LoopyMultigraph V) (i : V) :
    degree G i = ∑ j, weight G i j + weight G i i := by
  sorry

/-- **Section 1.1** (`simple_iff`). A graph is simple when its adjacency matrix has zeros on the
diagonal and no entry above one. -/
theorem allows_simple_iff_weight (G : LoopyMultigraph V) :
    Kind.simple.Allows G ↔ (∀ i, weight G i i = 0) ∧ ∀ i j, weight G i j ≤ 1 := by
  sorry

/-- **Definition 1.3** (`stub_isomorphism`). Two stub-labeled graphs result in the same
vertex-labeled graph upon removal of the stub labels if and only if they are represented by the same
adjacency matrix. -/
theorem unlabel_eq_iff_weight (E F : LoopyMultigraph (Stub k)) :
    unlabel E = unlabel F ↔ ∀ i j, weight (unlabel E) i j = weight (unlabel F) i j := by
  sorry

/-- **Section 1.2** (`stub_not_bijection`). Several stub-labeled graphs can correspond to one
adjacency matrix. -/
theorem exists_unlabel_eq :
    ∃ E ∈ stubSpace .loopyMultigraph ![2, 1, 1], ∃ F ∈ stubSpace .loopyMultigraph ![2, 1, 1],
      E ≠ F ∧ unlabel E = unlabel F := by
  sorry

/-- **Figure 1 (a)** (`spaces_nested`). The simple graphs are the graphs that are both loopy graphs
and multigraphs, and these are loopy multigraphs. -/
theorem vertexSpace_simple_eq_inter (k : V → ℕ) :
    vertexSpace .simple k = vertexSpace .loopy k ∩ vertexSpace .multigraph k ∧
      vertexSpace .loopy k ∪ vertexSpace .multigraph k ⊆ vertexSpace .loopyMultigraph k := by
  sorry

end Fosdick2018
