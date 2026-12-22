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
  have hmem : ∀ G, External.Havel1955.Run k G → ofSimpleGraph G ∈ vertexSpace .simple k :=
    fun G hG => mem_vertexSpace.2
      ⟨fun i => by rw [degree_ofSimpleGraph, hG.card_neighborSet], allows_ofSimpleGraph G⟩
  refine ⟨⟨?_, fun ⟨G, hG⟩ => ⟨_, hmem G hG⟩⟩, hmem⟩
  rintro ⟨G, hG⟩
  obtain ⟨hdeg, hsimple⟩ := mem_vertexSpace.1 hG
  obtain ⟨H, rfl⟩ := exists_ofSimpleGraph hsimple
  exact External.Havel1955.Graphical.exists_run ⟨H, fun i => by rw [← degree_ofSimpleGraph, hdeg]⟩

end Fosdick2018
