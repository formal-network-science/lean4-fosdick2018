module

public import Fosdick2018.Graph.SimpleGraph
public import Fosdick2018.External.Havel1955.Basic

/-! # Section 3.1: the Havel–Hakimi algorithm -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-- **Section 3.1** (`havel_hakimi`). A degree sequence is graphical if and only if the Havel–Hakimi
algorithm runs to its end, and the graph that a complete run produces is a simple graph with this
degree sequence. -/
theorem havelHakimi (k : V → ℕ) :
    ((vertexSpace .simple k).Nonempty ↔ ∃ G, External.Havel1955.Run k G) ∧
      ∀ G, External.Havel1955.Run k G → ofSimpleGraph G ∈ vertexSpace .simple k := by
  sorry

end Fosdick2018
