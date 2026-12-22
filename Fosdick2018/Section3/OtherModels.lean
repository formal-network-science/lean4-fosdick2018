module

public import Fosdick2018.Section1.Asymptotics
public import Fosdick2018.Section1.Figure1

/-! # Sections 3.2 to 3.4: directed graphs, weights and other distributions -/

@[expose] public section

open Finset

namespace Fosdick2018

/-! ### Directed graphs -/

section Directed

variable {V : Type*} [DecidableEq V]

/-- The out-degree of a vertex in a set of directed edges. -/
def outDegree (D : Finset (V × V)) (i : V) : ℕ := #{e ∈ D | e.1 = i}

/-- The in-degree of a vertex in a set of directed edges. -/
def inDegree (D : Finset (V × V)) (i : V) : ℕ := #{e ∈ D | e.2 = i}

/-- **Section 3.2** (`directed_sums`). The sum of the in-degrees of a directed graph equals the sum of its
out-degrees. -/
theorem sum_inDegree_eq_sum_outDegree [Fintype V] (D : Finset (V × V)) :
    ∑ i, inDegree D i = ∑ i, outDegree D i := by
  sorry

/-- The directed double edge swap `(u → v), (x → y) ⇝ (u → y), (x → v)` between simple directed graphs,
without self-loops or repeated edges. -/
def IsDirectedSwap (D D' : Finset (V × V)) : Prop :=
  ∃ u v x y, (u, v) ∈ D ∧ (x, y) ∈ D ∧ (u, v) ≠ (x, y) ∧ (u, y) ∉ D ∧ (x, v) ∉ D ∧ u ≠ y ∧ x ≠ v ∧
    D' = (D \ {(u, v), (x, y)}) ∪ {(u, y), (x, v)}

/-- The directed triangle reversal, which reverses the direction of a three-edge cycle. -/
def IsTriangleReversal (D D' : Finset (V × V)) : Prop :=
  ∃ u v w, u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ (u, v) ∈ D ∧ (v, w) ∈ D ∧ (w, u) ∈ D ∧
    D' = (D \ {(u, v), (v, w), (w, u)}) ∪ {(v, u), (w, v), (u, w)}

/-- **Section 3.2** (`directed_triangle`). Directed double edge swaps do not connect the simple directed
graphs with given in- and out-degrees, and a directed triangle reversal is needed: on three
vertices, the two directed cycles have all in- and out-degrees equal to one, no swap applies to
them, and the reversal transforms one into the other. -/
theorem directed_triangle :
    let C : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2), (2, 0)}
    let C' : Finset (Fin 3 × Fin 3) := {(1, 0), (2, 1), (0, 2)}
    (∀ i, outDegree C i = 1 ∧ inDegree C i = 1) ∧ (∀ i, outDegree C' i = 1 ∧ inDegree C' i = 1) ∧
      (∀ D, ¬ IsDirectedSwap C D) ∧ (∀ D, ¬ IsDirectedSwap C' D) ∧ IsTriangleReversal C C' := by
  sorry

end Directed

/-! ### Edge weights -/

/-- **Section 3.3** (`weighted_swap`). A double edge swap `(u,v), (x,y) ⇝ (u,x), (v,y)` of two edges on
four vertices, with different weights `a` and `b`, does not preserve the total weights of the
vertices when the weights are assigned to the two new edges, in either order. -/
theorem weighted_swap {a b : ℝ} (hab : a ≠ b) :
    let strength (w₁ w₂ : ℝ) (e₁ e₂ : Finset (Fin 4)) (i : Fin 4) : ℝ :=
      (if i ∈ e₁ then w₁ else 0) + if i ∈ e₂ then w₂ else 0
    strength a b {0, 2} {1, 3} ≠ strength a b {0, 1} {2, 3} ∧
      strength b a {0, 2} {1, 3} ≠ strength a b {0, 1} {2, 3} := by
  sorry

/-! ### The Chung–Lu model -/

section ChungLu

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The probability that the Chung–Lu model with the expected degrees `d` gives to the set of edges
`E`, where each unordered pair `{i,j}`, `i = j` included, is an edge independently with probability
`d_i d_j / ∑ d_l`. -/
noncomputable def chungLuProb (d : V → ℝ) (E : Finset (Sym2 V)) : ℝ :=
  ∏ e, if e ∈ E then (e.toMultiset.map d).prod / ∑ l, d l
    else 1 - (e.toMultiset.map d).prod / ∑ l, d l

/-- **Section 3.4** (`chung_lu`). When `d_i d_j ≤ ∑ d_l` for all `i` and `j`, this is a probability
distribution, under which the vertex `i` has the expected degree `d_i`, a self-loop counted
once. -/
theorem chungLu_expected_degree {d : V → ℝ} (h0 : ∀ i, 0 ≤ d i) (hpos : 0 < ∑ l, d l)
    (h1 : ∀ i j, d i * d j ≤ ∑ l, d l) :
    (∀ E, 0 ≤ chungLuProb d E) ∧ ∑ E, chungLuProb d E = 1 ∧
      ∀ i, ∑ E, chungLuProb d E * #{e ∈ E | i ∈ e} = d i := by
  sorry

/-- **Section 5.3, footnote** (`chung_lu_edge`). Under the same condition the expected number of edges
between `i` and `j` in the Chung–Lu model is `d_i d_j / ∑ d_l`. -/
theorem chungLu_expected_edge {d : V → ℝ} (h0 : ∀ i, 0 ≤ d i) (hpos : 0 < ∑ l, d l)
    (h1 : ∀ i j, d i * d j ≤ ∑ l, d l) (i j : V) :
    ∑ E, chungLuProb d E * (if s(i, j) ∈ E then 1 else 0) = d i * d j / ∑ l, d l := by
  sorry

end ChungLu

/-! ### The erased configuration model -/

section Erased

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-- The simple graph that remains when all self-loops and all repeated edges are removed. -/
def erased (G : LoopyMultigraph V) : LoopyMultigraph V := (G.dedup).filter fun e => ¬ e.IsDiag

/-- **Section 3.4** (`erased_simple`). Removing the self-loops and the multiedges leaves a simple
graph. -/
theorem allows_erased (G : LoopyMultigraph V) : Kind.simple.Allows (erased G) := by
  sorry

/-- **Section 3.4** (`erased_degrees`). Deleting an edge necessarily changes the degree sequence: the
erased graph has the same degrees only when the graph was simple. -/
theorem degree_erased_eq_iff (G : LoopyMultigraph V) :
    (∀ i, degree (erased G) i = degree G i) ↔ Kind.simple.Allows G := by
  sorry

/-- **Section 3.4** (`erased_deletions`). For bounded degree sequences there are only `O(1)` deletions:
the expected number of the edges that the erased configuration model deletes has a bound that
depends only on the largest degree (Molloy and Reed 1995). -/
theorem expected_deletions_le (Δ : ℕ) :
    ∃ C : ℝ, ∀ (n : ℕ) (k : Fin n → ℕ), (∀ i, k i ≤ Δ) → Even (∑ i, k i) →
      (∑ E ∈ stubSpace .loopyMultigraph k,
          ((unlabel E).card - (erased (unlabel E)).card : ℝ)) /
        #(stubSpace .loopyMultigraph k) ≤ C := by
  sorry

end Erased

/-! ### Degree-degree matrices -/

section DegreeDegree

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The entry `C_{d,d'}` of the degree-degree matrix: the number of edges between vertices of degree
`d` and vertices of degree `d'`. -/
def degreeMatrix (G : LoopyMultigraph V) (d d' : ℕ) : ℕ :=
  weight (G.map (Sym2.map (degree G))) d d'

/-- **Section 3.4, footnote** (`degree_matrix`). The degree-degree matrix gives the number `n_d` of
vertices of each degree `d ≥ 1`: `d n_d = ∑_{d'} C_{d,d'} + C_{d,d}`. The number of vertices of
degree zero is not determined by it (`degreeMatrix_zero`). -/
theorem degreeMatrix_row (G : LoopyMultigraph V) (d : ℕ) :
    d * #{i | degree G i = d} =
      ∑ d' ∈ range (2 * G.card + 1), degreeMatrix G d d' + degreeMatrix G d d := by
  sorry

/-- **Section 3.4, footnote** (`degree_matrix_zero`). Two graphs with different numbers of vertices of
degree zero can have the same degree-degree matrix. -/
theorem degreeMatrix_zero :
    degreeMatrix ({s(0, 1)} : LoopyMultigraph (Fin 2)) =
      degreeMatrix ({s(0, 1)} : LoopyMultigraph (Fin 3)) := by
  sorry

/-- **Section 3.4** (`degree_one`). A connected graph of more than two vertices has no edge between two
vertices of degree one. The paper says "of more than three vertices". -/
theorem degreeMatrix_one_one {G : LoopyMultigraph V} (hG : IsConnected G)
    (hV : 2 < Fintype.card V) : degreeMatrix G 1 1 = 0 := by
  sorry

end DegreeDegree

/-! ### Graphs with a fixed number of triangles -/

/-- The number of triangles of a graph on `Fin n`. -/
def numTriangles {n : ℕ} (G : LoopyMultigraph (Fin n)) : ℕ :=
  #{t : Fin n × Fin n × Fin n | t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
    s(t.1, t.2.1) ∈ G ∧ s(t.2.1, t.2.2) ∈ G ∧ s(t.1, t.2.2) ∈ G}

/-- **Section 3.4** (`triangles_disconnected`). The space of the simple graphs with a fixed degree
sequence and a fixed number of triangles can be disconnected even for swaps of three or four edges:
for the degree sequence `{3,3,3,3,2,2,2,2}` and four triangles, some two graphs of the space are not
joined by steps in the space that replace at most four edges (Nishimura 2017, arXiv:1704.01951). -/
theorem triangles_disconnected :
    let S := {G ∈ vertexSpace .simple ![3, 3, 3, 3, 2, 2, 2, 2] | numTriangles G = 4}
    ∃ G ∈ S, ∃ H ∈ S,
      ¬ Relation.ReflTransGen (fun A B => B ∈ S ∧ (A - B).card ≤ 4) G H := by
  sorry

end Fosdick2018
