module

public import Fosdick2018.External.Nishimura2018.TripleSwaps

/-! # The degree sequences for which double edge swaps connect the loopy graphs -/

@[expose] public section

open Finset

namespace External.Nishimura2018

variable {V : Type*} [DecidableEq V]

/-- When the degrees are those of a simple graph `S`, and the positive degrees are not all `2` and not
all `n - 1`, for `n` the number of vertices of positive degree, any loopy graph is transformed into
any other by double edge swaps. The source does not set aside the vertices of degree zero. -/
theorem connected_doubleSwaps [Fintype V] {G H S : Finset (Sym2 V)}
    (h : ∀ i, degree G i = degree H i) (hS : ∀ e ∈ S, ¬ e.IsDiag)
    (hdeg : ∀ i, degree S i = degree G i) (htwo : ¬ ∀ i, 0 < degree G i → degree G i = 2)
    (hclique : ¬ ∀ i, 0 < degree G i → degree G i + 1 = #{j | 0 < degree G j}) :
    Relation.ReflTransGen DoubleSwap G H := by
  sorry

end External.Nishimura2018
