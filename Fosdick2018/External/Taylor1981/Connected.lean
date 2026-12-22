module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Peixoto2012.External.Taylor1981.Basic

/-! # Connected graphs with the same degrees are joined by switchings through connected graphs

R. Taylor, *Constrained switchings in graphs*, Combinatorial Mathematics VIII, Lecture Notes in
Mathematics 884, Springer, 1981, 314-336; D. Bienstock and O. Günlük, *A degree sequence problem
related to network design*, Networks 24 (1994), 195-205. -/

@[expose] public section

namespace External.Taylor1981

variable {V : Type*}

/-- Any connected simple graph is transformed into any other with the same degrees by switchings
through connected graphs. -/
theorem connected_switching_connected [Finite V] {G H : SimpleGraph V} (hG : G.Connected)
    (hH : H.Connected) (hdeg : ∀ i, Nat.card (G.neighborSet i) = Nat.card (H.neighborSet i)) :
    Relation.ReflTransGen (fun A B => SwitchStep A B ∧ B.Connected) G H := by
  sorry

end External.Taylor1981
