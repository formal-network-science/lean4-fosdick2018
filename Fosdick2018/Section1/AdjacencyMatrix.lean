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
  constructor
  · intro hA
    set a : Sym2 V → ℕ := Sym2.lift ⟨fun i j => A i j, fun i j => hA.apply j i⟩ with ha
    refine ⟨∑ e : Sym2 V, a e • ({e} : LoopyMultigraph V), ?_, fun H hH => ?_⟩
    · ext i j
      simp [weight, Multiset.count_sum', Multiset.count_singleton, ha]
    · ext e
      induction e with
      | h i j =>
        have := congrFun (congrFun hH i) j
        simp only [Matrix.of_apply, weight] at this
        simp [Multiset.count_sum', Multiset.count_singleton, ha, this]
  · rintro ⟨G, rfl, -⟩
    ext i j
    exact weight_comm G j i

/-- **Section 1.2** (`degree_row`). The degree of a vertex is the sum of its row of the adjacency
matrix, its self-loops counted twice. -/
theorem degree_eq_sum_weight (G : LoopyMultigraph V) (i : V) :
    degree G i = ∑ j, weight G i j + weight G i i :=
  degree_eq_sum G i

omit [Fintype V] in
/-- **Section 1.1** (`simple_iff`). A graph is simple when its adjacency matrix has zeros on the
diagonal and no entry above one. -/
theorem allows_simple_iff_weight (G : LoopyMultigraph V) :
    Kind.simple.Allows G ↔ (∀ i, weight G i i = 0) ∧ ∀ i j, weight G i j ≤ 1 := by
  rw [allows_simple, Multiset.nodup_iff_count_le_one]
  refine and_congr ⟨fun h i => ?_, fun h e he hd => ?_⟩ ⟨fun h i j => h _, fun h e => ?_⟩
  · exact Multiset.count_eq_zero_of_notMem fun hi => h _ hi rfl
  · induction e with
    | h i j =>
      obtain rfl : i = j := hd
      exact Multiset.count_ne_zero.2 he (h i)
  · induction e with
    | h i j => exact h i j

omit [Fintype V] in
/-- **Definition 1.3** (`stub_isomorphism`). Two stub-labeled graphs result in the same
vertex-labeled graph upon removal of the stub labels if and only if they are represented by the same
adjacency matrix. -/
theorem unlabel_eq_iff_weight (E F : LoopyMultigraph (Stub k)) :
    unlabel E = unlabel F ↔ ∀ i j, weight (unlabel E) i j = weight (unlabel F) i j := by
  refine ⟨fun h i j => by rw [h], fun h => Multiset.ext.2 fun e => ?_⟩
  induction e with
  | h i j => exact h i j

/-- **Section 1.2** (`stub_not_bijection`). Several stub-labeled graphs can correspond to one
adjacency matrix. -/
theorem exists_unlabel_eq :
    ∃ E ∈ stubSpace .loopyMultigraph ![2, 1, 1], ∃ F ∈ stubSpace .loopyMultigraph ![2, 1, 1],
      E ≠ F ∧ unlabel E = unlabel F := by
  let a : Stub ![2, 1, 1] := ⟨0, (0 : Fin 2)⟩
  let b : Stub ![2, 1, 1] := ⟨0, (1 : Fin 2)⟩
  let c : Stub ![2, 1, 1] := ⟨1, (0 : Fin 1)⟩
  let d : Stub ![2, 1, 1] := ⟨2, (0 : Fin 1)⟩
  exact ⟨{s(a, c), s(b, d)}, mem_stubSpace.2 ⟨by decide, allows_loopyMultigraph _⟩,
    {s(b, c), s(a, d)}, mem_stubSpace.2 ⟨by decide, allows_loopyMultigraph _⟩, by decide, rfl⟩

/-- **Figure 1 (a)** (`spaces_nested`). The simple graphs are the graphs that are both loopy graphs
and multigraphs, and these are loopy multigraphs. -/
theorem vertexSpace_simple_eq_inter (k : V → ℕ) :
    vertexSpace .simple k = vertexSpace .loopy k ∩ vertexSpace .multigraph k ∧
      vertexSpace .loopy k ∪ vertexSpace .multigraph k ⊆ vertexSpace .loopyMultigraph k := by
  refine ⟨?_, union_subset (vertexSpace_subset _ _) (vertexSpace_subset _ _)⟩
  ext G
  simp only [mem_inter, mem_vertexSpace, allows_simple, allows_loopy, allows_multigraph]
  tauto

end Fosdick2018
