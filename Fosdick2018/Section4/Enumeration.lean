module

public import Fosdick2018.Section1.AdjacencyMatrix

/-! # Section 4: the number of stub-labeled graphs of a vertex-labeled graph -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-- The arrangements of the stubs: a permutation of the `k_i` stubs of each vertex `i`. -/
abbrev StubPerm (k : V → ℕ) := ∀ i, Equiv.Perm (Fin (k i))

/-- A stub-labeled graph after an arrangement of its stubs. -/
def StubPerm.relabel (σ : StubPerm k) (E : LoopyMultigraph (Stub k)) :
    LoopyMultigraph (Stub k) :=
  E.map (Sym2.map (Equiv.sigmaCongrRight σ))

/-- **Section 4** (`stub_arrangements`). The set of `k_i` stubs of vertex `i` can be arranged in `k_i!`
ways, and two stub-labeled graphs correspond to the same vertex-labeled graph if and only if they
differ by an arrangement of the stubs. -/
theorem unlabel_eq_iff_exists_relabel {E F : LoopyMultigraph (Stub k)} (hE : ∀ s, degree E s = 1)
    (hF : ∀ s, degree F s = 1) :
    unlabel E = unlabel F ↔ ∃ σ : StubPerm k, σ.relabel E = F := by
  sorry

/-- **Section 4** (`identical_configurations`). The number of arrangements of the stubs that lead to
an identical configuration is `∏_{i<j} w_ij! ∏_i w_ii! 2^{w_ii}`. -/
theorem card_relabel_eq_self {E : LoopyMultigraph (Stub k)} (hE : ∀ s, degree E s = 1) :
    Fintype.card {σ : StubPerm k // σ.relabel E = E} =
      (∏ i, (weight (unlabel E) i i).factorial * 2 ^ weight (unlabel E) i i) *
        ∏ e : Sym2 V with ¬ e.IsDiag, ((unlabel E).count e).factorial := by
  sorry

/-- **Equation (4)** (`q_loopy_multi`). The number of stub-labeled graphs that correspond to a loopy
multigraph `G`. The last product is over the pairs `i < j` of different vertices. -/
theorem equation4 {G : LoopyMultigraph V} (hG : G ∈ vertexSpace .loopyMultigraph k) :
    (numLabelings k G : ℝ) = (∏ i, ((k i).factorial : ℝ)) *
      (1 / ∏ i, ((weight G i i).factorial * 2 ^ weight G i i : ℝ)) *
      (1 / ∏ e : Sym2 V with ¬ e.IsDiag, ((G.count e).factorial : ℝ)) := by
  sorry

/-- **Equation (1)** (`q_simple`). A vertex-labeled simple graph corresponds to `∏ k_i!` stub-labeled
graphs. -/
theorem equation1 {G : LoopyMultigraph V} (hG : G ∈ vertexSpace .simple k) :
    numLabelings k G = ∏ i, (k i).factorial := by
  sorry

/-- **Equation (2)** (`q_loopy`). The number of stub-labeled graphs of a loopy graph. -/
theorem equation2 {G : LoopyMultigraph V} (hG : G ∈ vertexSpace .loopy k) :
    (numLabelings k G : ℝ) = (∏ i, ((k i).factorial : ℝ)) *
      (1 / ∏ i, ((weight G i i).factorial * 2 ^ weight G i i : ℝ)) := by
  sorry

/-- **Equation (3)** (`q_multi`). The number of stub-labeled graphs of a multigraph. -/
theorem equation3 {G : LoopyMultigraph V} (hG : G ∈ vertexSpace .multigraph k) :
    (numLabelings k G : ℝ) = (∏ i, ((k i).factorial : ℝ)) *
      (1 / ∏ e : Sym2 V with ¬ e.IsDiag, ((G.count e).factorial : ℝ)) := by
  sorry

/-- **Sections 1.2 and 4** (`only_simple`). The number of stub-labeled graphs of `G` is at most
`∏ k_i!`, and equal to it only when `G` is simple. -/
theorem numLabelings_le {G : LoopyMultigraph V} (hG : G ∈ vertexSpace .loopyMultigraph k) :
    0 < numLabelings k G ∧ numLabelings k G ≤ ∏ i, (k i).factorial ∧
      (numLabelings k G = ∏ i, (k i).factorial ↔ G ∈ vertexSpace .simple k) := by
  sorry

/-- The stub-labeled graphs of a space are counted by the classes of stub-isomorphic graphs. -/
theorem sum_stubLabeled {S : Finset (LoopyMultigraph V)} (f : LoopyMultigraph V → ℝ) :
    ∑ E ∈ stubLabeled k S, f (unlabel E) = ∑ G ∈ S, numLabelings k G * f G := by
  sorry

/-- **Sections 1.2 and 4** (`simple_equivalent`). For simple graphs the uniform distributions over the
stub-labeled and over the vertex-labeled space give the same distribution to every function `f` of
the vertex-labeled graph, such as a function of the adjacency matrix. -/
theorem mean_stubSpace_simple (f : LoopyMultigraph V → ℝ) :
    (∑ E ∈ stubSpace .simple k, f (unlabel E)) / #(stubSpace .simple k) =
      (∑ G ∈ vertexSpace .simple k, f G) / #(vertexSpace .simple k) := by
  sorry

/-- **Section 4** (`simple_assign_labels`). Randomly assigning stub labels to a uniform vertex-labeled
simple graph gives a uniform stub-labeled simple graph. -/
theorem simple_assign_labels {E : LoopyMultigraph (Stub k)} (hE : E ∈ stubSpace .simple k) :
    1 / (#(vertexSpace .simple k) : ℝ) * (1 / numLabelings k (unlabel E)) =
      1 / #(stubSpace .simple k) := by
  sorry

/-- **Section 4** (`reweighting`). The reweighting that converts a uniform sample of one space to a
uniform sample of the other: the mean of `f` over the vertex-labeled graphs is the mean over the
stub-labeled graphs with the weights `1 / q(G)`. -/
theorem reweighting {S : Finset (LoopyMultigraph V)} (hS : S ⊆ vertexSpace .loopyMultigraph k)
    (f : LoopyMultigraph V → ℝ) :
    (∑ G ∈ S, f G) / #S =
      (∑ E ∈ stubLabeled k S, 1 / (numLabelings k (unlabel E) : ℝ) * f (unlabel E)) /
        ∑ E ∈ stubLabeled k S, 1 / (numLabelings k (unlabel E) : ℝ) := by
  sorry

/-- **Section 1.2** (`more_common`). Graphs with self-loops or multiedges are more common among the
vertex-labeled than among the stub-labeled graphs with a degree sequence `k`: their proportion is at
least as large, and larger when the degree sequence has both simple graphs and others. -/
theorem nonsimple_more_common (hk : (vertexSpace .loopyMultigraph k).Nonempty) :
    (#{E ∈ stubSpace .loopyMultigraph k | ¬ Kind.simple.Allows (unlabel E)} : ℝ) /
        #(stubSpace .loopyMultigraph k) ≤
      (#{G ∈ vertexSpace .loopyMultigraph k | ¬ Kind.simple.Allows G} : ℝ) /
        #(vertexSpace .loopyMultigraph k) ∧
    ((vertexSpace .simple k).Nonempty → vertexSpace .simple k ≠ vertexSpace .loopyMultigraph k →
      (#{E ∈ stubSpace .loopyMultigraph k | ¬ Kind.simple.Allows (unlabel E)} : ℝ) /
          #(stubSpace .loopyMultigraph k) <
        (#{G ∈ vertexSpace .loopyMultigraph k | ¬ Kind.simple.Allows G} : ℝ) /
          #(vertexSpace .loopyMultigraph k)) := by
  sorry

/-- **Section 1.2** (`loops_not_more_common`). Self-loops alone can be less common among the
vertex-labeled graphs: with the degree sequence `{3,3}` one graph in two has a self-loop, and `9` in
`15` stub-labeled graphs. The paper says that "self-loops and multiedges are always more common in
vertex-labeled graphs". -/
theorem loops_less_common :
    (#{G ∈ vertexSpace .loopyMultigraph ![3, 3] | ∃ i, 0 < weight G i i} : ℝ) /
        #(vertexSpace .loopyMultigraph ![3, 3]) = 1 / 2 ∧
      (#{E ∈ stubSpace .loopyMultigraph ![3, 3] | ∃ i, 0 < weight (unlabel E) i i} : ℝ) /
        #(stubSpace .loopyMultigraph ![3, 3]) = 3 / 5 := by
  sorry

/-- **Section 1.2** (`multiedges_not_more_common`). Multiedges alone can be less common among the
vertex-labeled graphs: with the degree sequence `{2,2}` one graph in two has a multiedge, and two
stub-labeled graphs in three. -/
theorem multiedges_less_common :
    (#{G ∈ vertexSpace .loopyMultigraph ![2, 2] | ¬ G.Nodup} : ℝ) /
        #(vertexSpace .loopyMultigraph ![2, 2]) = 1 / 2 ∧
      (#{E ∈ stubSpace .loopyMultigraph ![2, 2] | ¬ (unlabel E).Nodup} : ℝ) /
        #(stubSpace .loopyMultigraph ![2, 2]) = 2 / 3 := by
  sorry

/-- **Section 4** (`only_simple_spaces`). For a given degree sequence a space of graphs that are not
simple can also have the same number of stub-labeled graphs for each of its graphs: the multigraphs
with the degree sequence `{4,2,2,2}` are not simple, and each corresponds to `96` stub-labeled
graphs. The paper says that the relative sizes of the classes are the same in the two spaces "only
for simple graphs", which holds for the kinds of graphs and not for each degree sequence. -/
theorem numLabelings_constant_not_simple :
    (vertexSpace .multigraph ![4, 2, 2, 2]).Nontrivial ∧
      ∀ G ∈ vertexSpace .multigraph ![4, 2, 2, 2],
        ¬ Kind.simple.Allows G ∧ numLabelings ![4, 2, 2, 2] G = 96 := by
  sorry

/-- **Section 4** (`conversion_enormous`). The conversion factors can be enormous: whatever the bound
`B`, for some `m` the space with the degree sequence `{m,m}` has two graphs such that one of them
corresponds to at least `B` times as many stub-labeled graphs as the other. -/
theorem conversion_unbounded (B : ℕ) :
    ∃ m : ℕ, ∃ G ∈ vertexSpace .loopyMultigraph ![m, m], ∃ H ∈ vertexSpace .loopyMultigraph ![m, m],
      B * numLabelings ![m, m] G ≤ numLabelings ![m, m] H := by
  sorry

end Fosdick2018
