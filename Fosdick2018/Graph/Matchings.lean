module

public import Fosdick2018.Graph.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! # Perfect matchings of a finite set

The stub-labeled loopy multigraphs are the perfect matchings of the stubs. -/

@[expose] public section

open Finset

namespace Fosdick2018

section Matchings

variable {α : Type*} [DecidableEq α]

/-- The perfect matchings of a finite set `A`: the sets of edges between elements of `A` such that
each element of `A` is in one edge. -/
def matchings (A : Finset α) : Set (LoopyMultigraph α) :=
  {E | ∀ s, degree E s = if s ∈ A then 1 else 0}

theorem finite_matchings (A : Finset α) : (matchings A).Finite := by
  sorry

/-- A set of `2m` elements has `(2m - 1)!!` perfect matchings. -/
theorem ncard_matchings {A : Finset α} (h : Even #A) :
    (matchings A).ncard = (#A - 1).doubleFactorial := by
  sorry

/-- The number of the perfect matchings of `A` that contain a given perfect matching of a part `B`
of `A`. -/
theorem ncard_matchings_le {A B : Finset α} (hB : B ⊆ A) {P : LoopyMultigraph α}
    (hP : P ∈ matchings B) :
    {E ∈ matchings A | P ≤ E}.ncard = (matchings (A \ B)).ncard := by
  sorry

end Matchings

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

theorem coe_stubSpace_loopyMultigraph (k : V → ℕ) :
    (stubSpace .loopyMultigraph k : Set (LoopyMultigraph (Stub k))) = matchings univ := by
  sorry

/-- Two different stubs are connected in one stub-labeled loopy multigraph in `2M - 1`. -/
theorem card_stubSpace_mem {a b : Stub k} (hab : a ≠ b) :
    #{E ∈ stubSpace .loopyMultigraph k | s(a, b) ∈ E} * (∑ i, k i - 1) =
      #(stubSpace .loopyMultigraph k) := by
  sorry

/-- Two given pairs of stubs, all different, are both connected in one stub-labeled loopy multigraph
in `(2M - 1) (2M - 3)`. -/
theorem card_stubSpace_mem_mem {a b c d : Stub k} (h : [a, b, c, d].Nodup) :
    #{E ∈ stubSpace .loopyMultigraph k | s(a, b) ∈ E ∧ s(c, d) ∈ E} *
        ((∑ i, k i - 1) * (∑ i, k i - 3)) =
      #(stubSpace .loopyMultigraph k) := by
  sorry

end Fosdick2018
