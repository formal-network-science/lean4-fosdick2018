module

public import Fosdick2018.Graph.Enumerate
public import Fosdick2018.Graph.SimpleGraph
public import Fosdick2018.External.Havel1955.Basic

/-! # Section 3.1: the Havel–Hakimi algorithm -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

open External.Havel1955 in
/-- **Section 3.1** (`havel_hakimi`). A degree sequence is graphical if and only if the Havel–Hakimi
algorithm runs to its end, and the graph that a complete run produces is a simple graph with this
degree sequence. On a graphical sequence no choice of the algorithm fails: whatever the vertex,
there are enough others to join it to, and every step leaves a graphical sequence. -/
theorem havelHakimi (k : V → ℕ) :
    ((vertexSpace .simple k).Nonempty ↔ ∃ G, Run k G) ∧
      (∀ G, Run k G → ofSimpleGraph G ∈ vertexSpace .simple k) ∧
      ((vertexSpace .simple k).Nonempty → ∀ v, (∃ T, IsLargest k v T) ∧ ∀ T, IsLargest k v T →
        (∀ t ∈ T, 0 < k t) ∧ (vertexSpace .simple (reduce k v T)).Nonempty) := by
  have hmem : ∀ G, External.Havel1955.Run k G → ofSimpleGraph G ∈ vertexSpace .simple k :=
    fun G hG => mem_vertexSpace.2
      ⟨fun i => by rw [degree_ofSimpleGraph, hG.card_neighborSet], allows_ofSimpleGraph G⟩
  have hgraph : (vertexSpace .simple k).Nonempty → Graphical k := by
    rintro ⟨G, hG⟩
    obtain ⟨hdeg, hsimple⟩ := mem_vertexSpace.1 hG
    obtain ⟨H, rfl⟩ := exists_ofSimpleGraph hsimple
    exact ⟨H, fun i => by rw [← degree_ofSimpleGraph, hdeg]⟩
  refine ⟨⟨fun h => (hgraph h).exists_run, fun ⟨G, hG⟩ => ⟨_, hmem G hG⟩⟩, hmem, fun h v =>
    ⟨(hgraph h).tay_exists_isLargest v, fun T hT => ?_⟩⟩
  obtain ⟨hpos, G, hG⟩ := (graphical_iff_reduce hT).1 (hgraph h)
  exact ⟨hpos, ofSimpleGraph G, mem_vertexSpace.2
    ⟨fun i => by rw [degree_ofSimpleGraph, hG], allows_ofSimpleGraph G⟩⟩

open External.Havel1955 in
/-- **Section 3.1** (`havel_hakimi_not_uniform`). The Havel–Hakimi algorithm is not a uniform
sampler: with the degree sequence `{3,2,2,2,1}`, a run that starts from the vertex of the largest
degree never joins it to the vertex of degree one, and half of the simple graphs with these degrees,
3 of 6, have this edge. -/
theorem havelHakimi_not_uniform :
    (∀ T G, IsLargest ![3, 2, 2, 2, 1] 0 T → Run (reduce ![3, 2, 2, 2, 1] 0 T) G →
        ¬ (G ⊔ star 0 T).Adj 0 4) ∧
      #{G ∈ vertexSpace .simple ![3, 2, 2, 2, 1] | s(0, 4) ∈ G} = 3 ∧
      #(vertexSpace .simple ![3, 2, 2, 2, 1]) = 6 := by
  refine ⟨fun T G hT hG h => ?_, by rw [vertexSpace_eq_filter]; decide +kernel,
    by rw [vertexSpace_eq_filter]; decide +kernel⟩
  have h4 : (4 : Fin 5) ∉ T := by
    intro h4
    have hsub : ∀ s : Fin 5, s ≠ 0 → s ∈ T := by
      intro s hs
      by_contra hsT
      have h1 := hT.largest 4 h4 s hsT hs
      have h2 : ∀ s : Fin 5, s ≠ 0 → ![3, 2, 2, 2, 1] s ≤ ![3, 2, 2, 2, 1] 4 → s = 4 := by decide
      exact hsT (h2 s hs h1 ▸ h4)
    have : ({1, 2, 3, 4} : Finset (Fin 5)) ⊆ T := fun s hs => hsub s (by rintro rfl; simp at hs)
    have h1 := card_le_card this
    rw [hT.card] at h1
    simp at h1
  rcases h with h | h
  · have h0 := hG.card_neighborSet 0
    rw [reduce, ite_eq_left rfl, Nat.card_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact h0.elim ⟨4, h⟩
    · exact h0.not_finite inferInstance
  · rcases (tay_star_adj hT.notMem).1 h with h1 | h1
    · exact h4 h1.2
    · exact absurd h1.1 (by decide)

end Fosdick2018
