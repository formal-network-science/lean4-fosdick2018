module

public import Fosdick2018.Graph.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! # Sections 1.3 and 3.1: stub matching and rejection sampling -/

@[expose] public section

open Finset

namespace Fosdick2018

section Matching

variable {α : Type*} [DecidableEq α]

variable [Fintype α]

/-- **Section 1.3** (`matching_uniform`). When the number of stubs is even, stub matching produces
each perfect matching of the stubs with the same probability, `1 / (2M - 1)!!`. -/
theorem matchProb_eq (heven : Even (Fintype.card α)) {E : LoopyMultigraph α}
    (hE : ∀ s, degree E s = 1) :
    matchProb (Fintype.card α) univ E = 1 / ((Fintype.card α - 1).doubleFactorial : ℝ) := by
  sorry

end Matching

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-- **Section 1.3** (`matching_even`). Stub-labeled graphs with the degree sequence `k` exist if and
only if the total number of stubs is even. -/
theorem stubSpace_nonempty_iff : (stubSpace .loopyMultigraph k).Nonempty ↔ Even (∑ i, k i) := by
  sorry

/-- **Section 4** (`card_stub`). There are `(2M - 1)!!` stub-labeled loopy multigraphs. -/
theorem card_stubSpace_loopyMultigraph (h : Even (∑ i, k i)) :
    #(stubSpace .loopyMultigraph k) = (∑ i, k i - 1).doubleFactorial := by
  sorry

/-- **Sections 1.3 and 3.1** (`stub_matching`). Stub matching requires only that the number of stubs
be even, and samples uniformly from the space of stub-labeled loopy multigraphs. -/
theorem stubMatching_uniform (h : Even (∑ i, k i)) (E : LoopyMultigraph (Stub k)) :
    matchProb (∑ i, k i) univ E =
      if E ∈ stubSpace .loopyMultigraph k then 1 / (#(stubSpace .loopyMultigraph k) : ℝ)
      else 0 := by
  sorry

/-- **Section 1.3** (`matching_degrees`). Stub matching creates a loopy multigraph with exactly the
specified degree sequence. -/
theorem degree_of_matchProb_pos (h : Even (∑ i, k i)) {E : LoopyMultigraph (Stub k)}
    (hE : 0 < matchProb (∑ i, k i) univ E) : unlabel E ∈ vertexSpace .loopyMultigraph k := by
  sorry

/-! ### Rejection sampling -/

/-- **Section 3.1** (`rejection_uniform`). Rejection sampling: samples of stub matching are drawn
until one is in the space `S`. Each graph `E` of `S` is returned with probability `1 / |S|`. The
`n`-th term is the probability that `n` samples are rejected and that the next one is `E`. -/
theorem rejection_uniform {S : Finset (LoopyMultigraph (Stub k))}
    (hS : S ⊆ stubSpace .loopyMultigraph k) {E : LoopyMultigraph (Stub k)} (hE : E ∈ S) :
    HasSum (fun n : ℕ => (1 - ∑ F ∈ S, matchProb (∑ i, k i) univ F) ^ n *
      matchProb (∑ i, k i) univ E) (1 / (#S : ℝ)) := by
  sorry

/-- **Section 3.1** (`rejection_star`). For the degree sequence `{n, 1, …, 1}` a proportion
`n! / (2n - 1)!!` of the stub-labeled loopy multigraphs is simple. -/
theorem star_proportion (n : ℕ) :
    (#(stubSpace .simple (starDegrees n)) : ℝ) / #(stubSpace .loopyMultigraph (starDegrees n)) =
      n.factorial / (2 * n - 1).doubleFactorial := by
  sorry

/-- **Section 3.1** (`rejection_exponential`). Rejection sampling for simple graphs can take
exponential time: for the degree sequence `{n, 1, …, 1}` a sample is accepted with probability at
most `(2/3)^(n-1)`, so that the expected number of samples is at least `(3/2)^(n-1)`. -/
theorem rejection_exponential (n : ℕ) :
    0 < #(stubSpace .simple (starDegrees n)) ∧
      (3 / 2 : ℝ) ^ (n - 1) ≤
        #(stubSpace .loopyMultigraph (starDegrees n)) / #(stubSpace .simple (starDegrees n)) := by
  sorry

end Fosdick2018
