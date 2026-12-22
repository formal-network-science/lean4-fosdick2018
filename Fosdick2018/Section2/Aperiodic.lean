module

public import Fosdick2018.Section2.Connected

/-! # Lemmas 2.5, 2.9 and 2.15: graphs of graphs are aperiodic -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-- **Section 2.3** (`stub_aperiodic_any`). The graph of graphs of any nonempty subspace `T` of the
stub-labeled loopy multigraphs with degree sequence `k` is aperiodic, when the graphs have at least
two edges. A rejected swap is a self-loop. Without rejected swaps there are cycles of length two and
three: `(a,b),(c,d) ⇝ (a,c),(b,d)`, then `(a,c),(d,b) ⇝ (a,d),(c,b)`, then
`(a,d),(b,c) ⇝ (a,b),(d,c)`. -/
theorem aperiodic_of_subset {T : Finset (LoopyMultigraph (Stub k))}
    (hT : T ⊆ stubSpace .loopyMultigraph k) (hM : 2 ≤ numEdges k) (hne : T.Nonempty) :
    Aperiodic (graphOfGraphs T) := by
  classical
  intro n hn
  obtain ⟨E, hE⟩ := hne
  have hE1 := (mem_stubSpace.1 (hT hE)).1
  have hW : ∀ i j, 0 ≤ graphOfGraphs T i j := fun _ _ => Nat.zero_le _
  by_cases hrej : ∃ F, IsSwap E F ∧ F ∉ T
  · obtain ⟨F, hF⟩ := hrej
    refine Nat.dvd_one.1 (hn 1 one_pos ⟨E, hE⟩ ?_)
    rw [pow_one, graphOfGraphs_apply_self hT]
    exact (Set.ncard_pos ((finite_isSwap E).subset fun F hF => (id hF : _ ∧ _).1)).2 ⟨F, hF⟩
  · push Not at hrej
    have hc : E.card = numEdges k := (card_eq_numEdges hE1).trans numEdges_one
    obtain ⟨a, b, c, d, hP⟩ : ∃ a b c d, {s(a, b), s(c, d)} ≤ E := by
      obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.1
        (show 0 < (swapQuads E).card by
          rw [card_swapQuads, hc]
          exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by norm_num)))
      exact ⟨_, _, _, _, mem_swapQuads.1 hr⟩
    have hP' : {s(a, b), s(d, c)} ≤ E := by rwa [Sym2.eq_swap (a := d)]
    -- The three graphs of the cycle.
    have h1 : IsSwap E (swap E a b c d) := ⟨a, b, c, d, hP, rfl⟩
    have h2 : IsSwap E (swap E a b d c) := ⟨a, b, d, c, hP', rfl⟩
    have h12 : IsSwap (swap E a b c d) (swap E a b d c) := by
      refine isSwap_iff_exists_add.2 ⟨E - {s(a, b), s(c, d)}, a, c, d, b, ?_, ?_⟩
      · rw [swap, Sym2.eq_swap (a := d)]
      · rw [swap, Sym2.eq_swap (a := d) (b := c), Sym2.eq_swap (a := c) (b := b)]
    have hstep : ∀ {A B : T}, IsSwap (A : LoopyMultigraph (Stub k)) B →
        0 < graphOfGraphs T A B := by
      intro A B hAB
      have hne : A ≠ B := by
        rintro rfl; exact not_isSwap_self (mem_stubSpace.1 (hT A.2)).1 hAB
      rw [graphOfGraphs_apply_of_ne hne, ite_eq_left hAB]; exact one_pos
    let E₀ : T := ⟨E, hE⟩
    let E₁ : T := ⟨_, hrej _ h1⟩
    let E₂ : T := ⟨_, hrej _ h2⟩
    have w1 : 0 < (graphOfGraphs T ^ 1) E₀ E₁ := by rw [pow_one]; exact hstep h1
    have w2 : 0 < (graphOfGraphs T ^ 2) E₀ E₀ :=
      (Matrix.pow_succ_apply_pos_iff hW).2 ⟨E₁, w1, hstep h1.symm⟩
    have w2' : 0 < (graphOfGraphs T ^ 2) E₀ E₂ :=
      (Matrix.pow_succ_apply_pos_iff hW).2 ⟨E₁, w1, hstep h12⟩
    have w3 : 0 < (graphOfGraphs T ^ 3) E₀ E₀ :=
      (Matrix.pow_succ_apply_pos_iff hW).2 ⟨E₂, w2', hstep h2.symm⟩
    have d2 := hn 2 (by norm_num) _ w2
    have d3 := hn 3 (by norm_num) _ w3
    exact Nat.dvd_one.1 ((Nat.dvd_add_right d2).1 d3)

/-- **Proof of Lemma 2.5** (`stub_single_edge`). When the graphs have a single edge, or none, the
space has at most one graph. -/
theorem card_stubSpace_le_one (hM : numEdges k < 2) : #(stubSpace .loopyMultigraph k) ≤ 1 := by
  refine card_le_one.2 fun E hE F hF => ?_
  have hE1 := (mem_stubSpace.1 hE).1
  have hF1 := (mem_stubSpace.1 hF).1
  have hcE : E.card = numEdges k := (card_eq_numEdges hE1).trans numEdges_one
  have hcF : F.card = numEdges k := (card_eq_numEdges hF1).trans numEdges_one
  rcases (by omega : numEdges k = 0 ∨ numEdges k = 1) with h | h
  · rw [h, Multiset.card_eq_zero] at hcE hcF
    rw [hcE, hcF]
  · rw [h, Multiset.card_eq_one] at hcE hcF
    obtain ⟨e, rfl⟩ := hcE
    obtain ⟨f, rfl⟩ := hcF
    induction e with
    | h a b =>
      obtain ⟨c, hc⟩ := exists_mem_of_degree_pos (G := {f}) (i := a) (by rw [hF1]; omega)
      rw [Multiset.mem_singleton] at hc
      subst hc
      congr 1
      by_contra hne
      have hbc : b ≠ c := fun h => hne (by rw [h])
      have hba : a ≠ b := by
        rintro rfl; simpa [count_toMultiset_mk] using hE1 a
      have := hF1 b
      simp [count_toMultiset_mk, hbc, hba.symm] at this

theorem card_eq_one_of_subset {T : Finset (LoopyMultigraph (Stub k))}
    (hT : T ⊆ stubSpace .loopyMultigraph k) (hM : numEdges k < 2) (hne : T.Nonempty) : #T = 1 :=
  le_antisymm ((card_le_card hT).trans (card_stubSpace_le_one hM)) hne.card_pos

/-- **Lemma 2.5** (`stub_multi_aperiodic`). The graph of stub-labeled loopy multigraphs is an
aperiodic graph. When the graphs have a single edge, or none, it has at most one vertex and no
edge, and "is trivially aperiodic". -/
theorem lemma2_5 (h : (stubSpace .loopyMultigraph k).Nonempty) :
    (2 ≤ numEdges k → Aperiodic (graphOfGraphs (stubSpace .loopyMultigraph k))) ∧
      (numEdges k < 2 → #(stubSpace .loopyMultigraph k) = 1) := by
  exact ⟨fun hM => aperiodic_of_subset subset_rfl hM h,
    fun hM => card_eq_one_of_subset subset_rfl hM h⟩

/-- **Lemma 2.9** (`stub_aperiodic`). The graph of stub-labeled simple graphs and the graph of
stub-labeled multigraphs are aperiodic graphs (with the convention of Lemma 2.5 on graphs with a
single edge). -/
theorem lemma2_9 {κ : Kind} (hκ : κ = .simple ∨ κ = .multigraph) (h : (stubSpace κ k).Nonempty) :
    (2 ≤ numEdges k → Aperiodic (graphOfGraphs (stubSpace κ k))) ∧
      (numEdges k < 2 → #(stubSpace κ k) = 1) := by
  exact ⟨fun hM => aperiodic_of_subset (stubSpace_subset κ k) hM h,
    fun hM => card_eq_one_of_subset (stubSpace_subset κ k) hM h⟩

theorem card_vertexSpace_eq_one {S : Finset (LoopyMultigraph V)}
    (hS : S ⊆ vertexSpace .loopyMultigraph k) (hM : numEdges k < 2) (hne : S.Nonempty) :
    #S = 1 := by
  refine le_antisymm ?_ hne.card_pos
  refine le_trans (card_le_card fun G hG => ?_)
    (card_image_le (s := stubSpace .loopyMultigraph k) (f := unlabel)) |>.trans
      (card_stubSpace_le_one hM)
  obtain ⟨E, hE, h⟩ := exists_unlabel (k := k) (mem_vertexSpace.1 (hS hG)).1
  exact mem_image.2 ⟨E, mem_stubSpace.2 ⟨hE, allows_loopyMultigraph _⟩, h⟩

/-- **Section 2.4** (`vertex_aperiodic_any`). The graph of the vertex-labeled graphs of any nonempty
space `S` of graphs with degree sequence `k` and at least two edges is aperiodic. -/
theorem aperiodic_vertexGraphOfGraphs {S : Finset (LoopyMultigraph V)}
    (hS : S ⊆ vertexSpace .loopyMultigraph k) (hM : 2 ≤ numEdges k) (hne : S.Nonempty) :
    Aperiodic (vertexGraphOfGraphs k S) := by
  have hne' : (stubLabeled k S).Nonempty := by
    obtain ⟨G, hG⟩ := hne
    obtain ⟨E, hE, h⟩ := exists_unlabel (k := k) (mem_vertexSpace.1 (hS hG)).1
    exact ⟨E, mem_stubLabeled.2 ⟨hE, h ▸ hG⟩⟩
  intro d hd
  refine aperiodic_of_subset (stubLabeled_subset S) hM hne' d fun n hn E hE => ?_
  exact hd n hn _ (Matrix.pow_apply_pos_map
    (fun E : stubLabeled k S => (⟨unlabel E.1, (mem_stubLabeled.1 E.2).2⟩ : S))
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    (fun _ _ => vertexGraphOfGraphs_pos) hE)

/-- **Lemma 2.15** (`vertex_aperiodic_s`). The graphs of vertex-labeled simple graphs, of
vertex-labeled multigraphs and of vertex-labeled loopy multigraphs are aperiodic graphs (with the
convention of Lemma 2.5 on graphs with a single edge). -/
theorem lemma2_15 {κ : Kind} (hκ : κ = .simple ∨ κ = .multigraph ∨ κ = .loopyMultigraph)
    (h : (vertexSpace κ k).Nonempty) :
    (2 ≤ numEdges k → Aperiodic (vertexGraphOfGraphs k (vertexSpace κ k))) ∧
      (numEdges k < 2 → #(vertexSpace κ k) = 1) := by
  refine ⟨fun hM => aperiodic_vertexGraphOfGraphs (vertexSpace_subset κ k) hM h, fun hM => ?_⟩
  exact card_vertexSpace_eq_one (vertexSpace_subset κ k) hM h

end Fosdick2018
