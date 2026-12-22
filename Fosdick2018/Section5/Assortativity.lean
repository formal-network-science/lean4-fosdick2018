module

public import Fosdick2018.Section1.StubMatching

/-! # Sections 5.1 and 5.2: assortativity -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-- The ordered pairs of the stubs that a stub-labeled graph connects: each edge gives two. -/
def stubPairs (E : LoopyMultigraph (Stub k)) : Finset (Stub k × Stub k) :=
  {p | s(p.1, p.2) ∈ E}

/-- **Equation (5)** (`r_deg`). The formula gives the Pearson correlation between the traits at the two
ends of an edge: the covariance over the pairs of connected stubs, divided by the variance, which
is the same at both ends. -/
theorem assortativity_eq_pearson {E : LoopyMultigraph (Stub k)}
    (hE : E ∈ stubSpace .loopyMultigraph k) (x : V → ℝ) :
    assortativity k x (unlabel E) =
      ((∑ p ∈ stubPairs E, (x p.1.1 - stubMean k x) * (x p.2.1 - stubMean k x)) /
        #(stubPairs E)) /
      (Real.sqrt ((∑ p ∈ stubPairs E, (x p.1.1 - stubMean k x) ^ 2) / #(stubPairs E)) *
        Real.sqrt ((∑ p ∈ stubPairs E, (x p.2.1 - stubMean k x) ^ 2) / #(stubPairs E))) := by
  sorry

/-- **Section 5.1** (`r_range`). The assortativity is between `-1` and `1`. -/
theorem abs_assortativity_le {G : LoopyMultigraph V} (hG : G ∈ vertexSpace .loopyMultigraph k)
    (x : V → ℝ) : |assortativity k x G| ≤ 1 := by
  sorry

/-- **Section 5.1** (`clique_edges`). A publication with `c` authors induces a `c`-clique, with
`c (c - 1) / 2` edges. -/
theorem card_clique (c : ℕ) : #{e : Sym2 (Fin c) | ¬ e.IsDiag} = c * (c - 1) / 2 := by
  sorry

/-- **Section 5.2** (`r_zero`). Zero is not the expected value of the assortativity for edges placed at
random: it is `-1 / (2M - 1)` over the stub-labeled loopy multigraphs, for every trait that is not
constant on the stubs. -/
theorem mean_assortativity (heven : Even (∑ i, k i)) (hM : 0 < numEdges k) {x : V → ℝ}
    (hx : stubVariance k x ≠ 0) :
    (∑ E ∈ stubSpace .loopyMultigraph k, assortativity k x (unlabel E)) /
        #(stubSpace .loopyMultigraph k) = -1 / (2 * numEdges k - 1) := by
  sorry

/-- **Section 5.1** (`r_sign`). The choice of the graph space can change the sign of the expected degree
assortativity: with the degree sequence `{4,2}` it is `-1/5` over the stub-labeled loopy multigraphs
and `1/4` over the vertex-labeled ones. -/
theorem mean_assortativity_sign :
    (∑ E ∈ stubSpace .loopyMultigraph ![4, 2],
        assortativity ![4, 2] (fun i => (![4, 2] i : ℝ)) (unlabel E)) /
        #(stubSpace .loopyMultigraph ![4, 2]) = -1 / 5 ∧
      (∑ G ∈ vertexSpace .loopyMultigraph ![4, 2],
        assortativity ![4, 2] (fun i => (![4, 2] i : ℝ)) G) /
        #(vertexSpace .loopyMultigraph ![4, 2]) = 1 / 4 := by
  sorry

end Fosdick2018
