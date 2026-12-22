module

public import Fosdick2018.External.Nishimura2018.Defs
public import Peixoto2012.External.Taylor1981.Basic

/-! # Double edge swaps and triangle-loop swaps connect the loopy graphs -/

@[expose] public section

open Finset

namespace External.Nishimura2018

variable {V : Type*} [DecidableEq V]

/-- For every degree sequence, any loopy graph is transformed into any other by double edge swaps and
triangle-loop swaps. -/
theorem connected_tripleSwaps [Fintype V] {G H : Finset (Sym2 V)}
    (h : ∀ i, degree G i = degree H i) :
    Relation.ReflTransGen (fun A B => DoubleSwap A B ∨ TriangleLoopSwap A B) G H := by
  sorry

end External.Nishimura2018
