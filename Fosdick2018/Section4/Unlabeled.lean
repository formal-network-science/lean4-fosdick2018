module

public import Fosdick2018.Graph.SimpleGraph

/-! # Section 4: unlabeled simple graphs -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **Section 4** (`p_simple`). The number of vertex-labeled simple graphs that correspond to an
unlabeled graph `G` on `n` vertices is `n! / |Aut(G)|`. The paper describes `|Aut(G)|` itself as the
number of distinguishable vertex labelings of `G`. -/
theorem card_iso (G : SimpleGraph V) :
    (Nat.card {H : SimpleGraph V // Nonempty (G ≃g H)} : ℚ) =
      (Fintype.card V).factorial / Nat.card (G ≃g G) := by
  sorry

/-- **Section 4** (`p_simple_degrees`). In the space of the simple graphs with the degree sequence of
`G`, the number of those that correspond to the unlabeled graph `G` is `∏_d n_d! / |Aut(G)|`, for
`n_d` the number of vertices of degree `d`. -/
theorem card_iso_degrees (G : SimpleGraph V) :
    (Nat.card {H : SimpleGraph V //
        Nonempty (G ≃g H) ∧ ∀ i, Nat.card (H.neighborSet i) = Nat.card (G.neighborSet i)} : ℚ) =
      (∏ d ∈ range (Fintype.card V), (#{i | Nat.card (G.neighborSet i) = d}).factorial) /
        Nat.card (G ≃g G) := by
  sorry

end Fosdick2018
