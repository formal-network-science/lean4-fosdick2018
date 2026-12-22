module

public import Fosdick2018.Section1.StubMatching
public import Fosdick2018.Section4.Enumeration

/-! # Section 5.3: modularity -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

theorem sum_adjacency (G : LoopyMultigraph V) (i : V) : ∑ j, adjacency G i j = degree G i := by
  sorry

/-- **Section 5.3** (`expected_edges`). Over the stub-labeled loopy multigraphs the expected number
of edges between two vertices `i ≠ j` is `k_i k_j / (2M - 1)`, and the expected entry `A_ii` is `k_i
(k_i - 1) / (2M - 1)`. The paper gives `k_i k_j / 2M`. -/
theorem stubExpectation_adjacency (heven : Even (∑ i, k i)) (hM : 0 < numEdges k) (i j : V) :
    stubExpectation k (fun G => adjacency G i j) =
      (if i = j then (k i * (k i - 1) : ℝ) else k i * k j) / (2 * numEdges k - 1) := by
  sorry

/-- **Section 5.3** (`expected_edges_error`). The value `k_i k_j / 2M` of the paper differs from the
expected number of edges by the relative error `1 / 2M`. -/
theorem stubExpectation_adjacency_sub (heven : Even (∑ i, k i)) (hM : 0 < numEdges k) {i j : V}
    (hij : i ≠ j) :
    stubExpectation k (fun G => adjacency G i j) - (k i * k j : ℝ) / (2 * numEdges k) =
      1 / (2 * numEdges k) * stubExpectation k (fun G => adjacency G i j) := by
  sorry

variable {β : Type*} [DecidableEq β]

/-- **Equation (6)** (`q_newman`). The modularity of the division `g` of the vertices into
groups. -/
noncomputable def modularity (k : V → ℕ) (G : LoopyMultigraph V) (g : V → β) : ℝ :=
  1 / (2 * numEdges k) * ∑ i, ∑ j,
    ((adjacency G i j : ℝ) - k i * k j / (2 * numEdges k)) * if g i = g j then 1 else 0

/-- The number `C_{d,d'}` of the edges between the vertices of degree `d` and those of degree `d'`,
in a graph with degree sequence `k`. -/
def degreeClassEdges (k : V → ℕ) (G : LoopyMultigraph V) (d d' : ℕ) : ℕ :=
  weight (G.map (Sym2.map k)) d d'

/-- The number `n_d` of the vertices of degree `d`. -/
def numOfDegree (k : V → ℕ) (d : ℕ) : ℕ := #{i | k i = d}

/-- **Equation (7)** (`q_ckk`). The generic modularity, for the expected numbers of edges `C`
between the degree classes under a null model, as the paper prints it. For two different vertices of
the same degree `d`, without self-loops, the subtracted term is `(n_d - 1) / (2 n_d)` of the
expected number of edges, less than half (`mean_weight_eq_degreeClassEdges_self`,
`modularityGeneric_const`). -/
noncomputable def modularityGeneric (k : V → ℕ) (C : ℕ → ℕ → ℝ) (G : LoopyMultigraph V)
    (g : V → β) : ℝ :=
  1 / (2 * numEdges k) * ∑ i, ∑ j,
    ((adjacency G i j : ℝ) - C (k i) (k j) / (numOfDegree k (k i) * numOfDegree k (k j))) *
      if g i = g j then 1 else 0

/-- **Section 5.3** (`expected_edges_generic`). Under the uniform distribution on any of the spaces
of vertex-labeled graphs, the expected number of edges between two vertices of different degrees `d`
and `d'` is `E[C_{d,d'}] / (n_d n_d')`. -/
theorem mean_weight_eq_degreeClassEdges (κ : Kind) {i j : V} (hij : k i ≠ k j) :
    (∑ G ∈ vertexSpace κ k, (weight G i j : ℝ)) / #(vertexSpace κ k) =
      (∑ G ∈ vertexSpace κ k, (degreeClassEdges k G (k i) (k j) : ℝ)) / #(vertexSpace κ k) /
        (numOfDegree k (k i) * numOfDegree k (k j)) := by
  sorry

/-- **Section 5.3** (`expected_edges_generic_stub`). The same holds for the vertex-labeled graphs of
the stub-labeled graphs of any of the spaces. -/
theorem mean_weight_eq_degreeClassEdges_stub (κ : Kind) {i j : V} (hij : k i ≠ k j) :
    (∑ E ∈ stubSpace κ k, (weight (unlabel E) i j : ℝ)) / #(stubSpace κ k) =
      (∑ E ∈ stubSpace κ k, (degreeClassEdges k (unlabel E) (k i) (k j) : ℝ)) / #(stubSpace κ k) /
        (numOfDegree k (k i) * numOfDegree k (k j)) := by
  sorry

/-- **Section 5.3** (`expected_edges_generic_diag`). For two vertices of the same degree `d` the
paper's expression `E[C_{d,d}] / n_d²` is not the expected number of edges: without self-loops, this
is `E[C_{d,d}]` divided by the number `n_d (n_d - 1) / 2` of pairs of vertices of degree `d`. -/
theorem mean_weight_eq_degreeClassEdges_self {κ : Kind} (hκ : κ.loops = false) {i j : V}
    (hij : i ≠ j) (hk : k i = k j) :
    (∑ G ∈ vertexSpace κ k, (weight G i j : ℝ)) / #(vertexSpace κ k) =
      (∑ G ∈ vertexSpace κ k, (degreeClassEdges k G (k i) (k i) : ℝ)) / #(vertexSpace κ k) /
        (numOfDegree k (k i) * (numOfDegree k (k i) - 1) / 2) := by
  sorry

/-- **Section 5.3** (`class_sums`). The entries of the adjacency matrix between two classes of
degrees add up to the number of edges between them, and to twice this number within one class. -/
theorem sum_adjacency_class (G : LoopyMultigraph V) (d d' : ℕ) :
    ∑ i with k i = d, ∑ j with k j = d', adjacency G i j =
      (if d = d' then 2 else 1) * degreeClassEdges k G d d' := by
  sorry

/-- **Section 5.3** (`q_ckk_const`). With all the vertices in one group, equation (6) gives the
modularity zero, and equation (7) gives the expected number of the edges between vertices of the
same degree divided by `2M`: the numbers `C_{d,d}` must count twice for (7) to extend (6). -/
theorem modularityGeneric_const {κ : Kind} (hM : 0 < numEdges k) {G : LoopyMultigraph V}
    (hG : G ∈ vertexSpace κ k) :
    modularity k G (fun _ => ()) = 0 ∧
      modularityGeneric k (fun d d' => (∑ H ∈ vertexSpace κ k, (degreeClassEdges k H d d' : ℝ)) /
          #(vertexSpace κ k)) G (fun _ => ()) =
        (∑ d ∈ univ.image k, (∑ H ∈ vertexSpace κ k, (degreeClassEdges k H d d : ℝ)) /
          #(vertexSpace κ k)) / (2 * numEdges k) := by
  sorry

/-- **Section 5.3** (`simple_expectation`). For bounded degree sequences the expected number of
edges between two vertices in the space of simple graphs is asymptotically `k_i k_j / 2M`: the
difference is at most a constant, which depends only on the largest degree, divided by `M²` (Newman
2010). -/
theorem mean_weight_simple (Δ : ℕ) :
    ∃ C : ℝ, ∀ (n : ℕ) (k : Fin n → ℕ), (∀ i, k i ≤ Δ) → (vertexSpace .simple k).Nonempty →
      ∀ i j, i ≠ j →
        |(∑ G ∈ vertexSpace .simple k, (weight G i j : ℝ)) / #(vertexSpace .simple k) -
          k i * k j / (2 * numEdges k)| ≤ C / (numEdges k : ℝ) ^ 2 := by
  sorry

end Fosdick2018
