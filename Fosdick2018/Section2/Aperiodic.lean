module

public import Fosdick2018.Section2.Connected

/-! # Lemmas 2.5, 2.9 and 2.15: graphs of graphs are aperiodic -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-- A graph with a self-loop, or with a cycle of length two and one of length three at the same
vertex, is aperiodic. -/
theorem aperiodic_of_cycles {S : Type*} [Fintype S] [DecidableEq S] {W : Matrix S S ℕ}
    (h : (∃ a, 0 < W a a) ∨
      ∃ a b c, 0 < W a b ∧ 0 < W b a ∧ 0 < W b c ∧ 0 < W c a) : Aperiodic W := by
  intro n hn
  have hW : ∀ i j, 0 ≤ W i j := fun _ _ => Nat.zero_le _
  rcases h with ⟨a, h⟩ | ⟨a, b, c, hab, hba, hbc, hca⟩
  · exact Nat.dvd_one.1 (hn 1 one_pos a (by rwa [pow_one]))
  · have w1 : 0 < (W ^ 1) a b := by rwa [pow_one]
    have w2 : 0 < (W ^ 2) a a := (Matrix.pow_succ_apply_pos_iff hW).2 ⟨b, w1, hba⟩
    have w2' : 0 < (W ^ 2) a c := (Matrix.pow_succ_apply_pos_iff hW).2 ⟨b, w1, hbc⟩
    have w3 : 0 < (W ^ 3) a a := (Matrix.pow_succ_apply_pos_iff hW).2 ⟨c, w2', hca⟩
    exact Nat.dvd_one.1
      ((Nat.dvd_add_right (hn 2 (by norm_num) _ w2)).1 (hn 3 (by norm_num) _ w3))

/-- The self-loops and the cycles in the graph of graphs of a subspace `T` of the stub-labeled loopy
multigraphs. A rejected swap is a self-loop. A graph without rejected swaps is on cycles of length
two and three: `(a,b),(c,d) ⇝ (a,c),(b,d)`, then `(a,c),(d,b) ⇝ (a,d),(c,b)`, then
`(a,d),(b,c) ⇝ (a,b),(d,c)`. For subspaces the paper has another argument (`exists_cycles`), which
uses that the space of loopy multigraphs is connected. -/
theorem exists_cycles_direct {T : Finset (LoopyMultigraph (Stub k))}
    (hT : T ⊆ stubSpace .loopyMultigraph k) (hM : 2 ≤ numEdges k) (hne : T.Nonempty) :
    (∃ E, 0 < graphOfGraphs T E E) ∨ ∃ E₀ E₁ E₂, 0 < graphOfGraphs T E₀ E₁ ∧
      0 < graphOfGraphs T E₁ E₀ ∧ 0 < graphOfGraphs T E₁ E₂ ∧ 0 < graphOfGraphs T E₂ E₀ := by
  classical
  obtain ⟨E, hE⟩ := hne
  have hE1 := (mem_stubSpace.1 (hT hE)).1
  by_cases hrej : ∃ F, IsSwap E F ∧ F ∉ T
  · obtain ⟨F, hF⟩ := hrej
    refine .inl ⟨⟨E, hE⟩, ?_⟩
    rw [graphOfGraphs_apply_self hT]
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
    exact .inr ⟨⟨E, hE⟩, ⟨_, hrej _ h1⟩, ⟨_, hrej _ h2⟩, hstep h1, hstep h1.symm, hstep h12,
      hstep h2.symm⟩

/-- **Proof of Lemma 2.9** (`no_rejected_whole_space`). A nonempty subspace of the stub-labeled
loopy multigraphs in which no swap is rejected is the whole space, by Lemma 2.4. -/
theorem eq_stubSpace_of_no_rejected {T : Finset (LoopyMultigraph (Stub k))}
    (hT : T ⊆ stubSpace .loopyMultigraph k) (hne : T.Nonempty)
    (h : ∀ E, graphOfGraphs T E E = 0) : T = stubSpace .loopyMultigraph k := by
  classical
  obtain ⟨E, hE⟩ := hne
  refine hT.antisymm fun F hF => ?_
  suffices ∀ F' : stubSpace .loopyMultigraph k, Relation.ReflTransGen
      (fun a b => 0 < graphOfGraphs (stubSpace .loopyMultigraph k) a b) ⟨E, hT hE⟩ F' →
      F'.1 ∈ T from this ⟨F, hF⟩ (lemma2_4 k _ _)
  intro F' hF'
  induction hF' with
  | refl => exact hE
  | @tail A B _ hAB ih =>
    by_cases hne : A = B
    · exact hne ▸ ih
    · rw [graphOfGraphs_apply_of_ne hne] at hAB
      split_ifs at hAB with hs
      · by_contra hB
        have h0 := h ⟨A.1, ih⟩
        rw [graphOfGraphs_apply_self hT] at h0
        exact ((Set.ncard_pos ((finite_isSwap A.1).subset
          fun F hF => (id hF : _ ∧ _).1)).2
          ⟨B.1, (⟨hs, hB⟩ : IsSwap A.1 B.1 ∧ B.1 ∉ T)⟩).ne' h0
      · exact absurd hAB (lt_irrefl _)

/-- The cycles of the proof of Lemma 2.5. No swap of a stub-labeled loopy multigraph is rejected,
and a graph with two edges is on cycles of length two and three in the graph of graphs. -/
theorem exists_cycles_stubSpace (hM : 2 ≤ numEdges k)
    (hne : (stubSpace .loopyMultigraph k).Nonempty) :
    ∃ E₀ E₁ E₂, 0 < graphOfGraphs (stubSpace .loopyMultigraph k) E₀ E₁ ∧
      0 < graphOfGraphs (stubSpace .loopyMultigraph k) E₁ E₀ ∧
      0 < graphOfGraphs (stubSpace .loopyMultigraph k) E₁ E₂ ∧
      0 < graphOfGraphs (stubSpace .loopyMultigraph k) E₂ E₀ := by
  refine (exists_cycles_direct subset_rfl hM hne).resolve_left ?_
  rintro ⟨E, hE⟩
  rw [graphOfGraphs_apply_self subset_rfl] at hE
  obtain ⟨F, hF, hF'⟩ := Set.nonempty_of_ncard_ne_zero hE.ne'
  refine hF' (mem_stubSpace.2 ⟨fun s => ?_, allows_loopyMultigraph _⟩)
  rw [hF.degree_eq, (mem_stubSpace.1 E.2).1]

/-- The self-loop, or the cycles, in the graph of graphs of a subspace of the stub-labeled loopy
multigraphs, by the argument of Lemma 2.9: when no swap is rejected the space is the whole one, and
the cycles are those of Lemma 2.5. -/
theorem exists_cycles {T : Finset (LoopyMultigraph (Stub k))}
    (hT : T ⊆ stubSpace .loopyMultigraph k) (hM : 2 ≤ numEdges k) (hne : T.Nonempty) :
    (∃ E, 0 < graphOfGraphs T E E) ∨ ∃ E₀ E₁ E₂, 0 < graphOfGraphs T E₀ E₁ ∧
      0 < graphOfGraphs T E₁ E₀ ∧ 0 < graphOfGraphs T E₁ E₂ ∧ 0 < graphOfGraphs T E₂ E₀ := by
  by_cases h : ∀ E, graphOfGraphs T E E = 0
  · obtain rfl := eq_stubSpace_of_no_rejected hT hne h
    exact .inr (exists_cycles_stubSpace hM hne)
  · push Not at h
    exact .inl (h.imp fun _ => Nat.pos_of_ne_zero)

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
      simp [hbc, hba.symm] at this

theorem card_eq_one_of_subset {T : Finset (LoopyMultigraph (Stub k))}
    (hT : T ⊆ stubSpace .loopyMultigraph k) (hM : numEdges k < 2) (hne : T.Nonempty) : #T = 1 :=
  le_antisymm ((card_le_card hT).trans (card_stubSpace_le_one hM)) hne.card_pos

/-- **Lemma 2.5** (`stub_multi_aperiodic`). The graph of stub-labeled loopy multigraphs is an
aperiodic graph, for every degree sequence that has graphs. When the graphs have a single edge, or
none, it has exactly one vertex, and "is trivially aperiodic". -/
theorem lemma2_5 (h : (stubSpace .loopyMultigraph k).Nonempty) :
    (2 ≤ numEdges k → Aperiodic (graphOfGraphs (stubSpace .loopyMultigraph k))) ∧
      (numEdges k < 2 → #(stubSpace .loopyMultigraph k) = 1) := by
  exact ⟨fun hM => aperiodic_of_cycles (.inr (exists_cycles_stubSpace hM h)),
    fun hM => card_eq_one_of_subset subset_rfl hM h⟩

/-- **Section 2.3** (`stub_aperiodic_any`). The graph of graphs of any nonempty subspace `T` of the
stub-labeled loopy multigraphs with degree sequence `k` is aperiodic, when the graphs have at least
two edges: a rejected swap is a self-loop, and without rejected swaps the graph of graphs is that of
the loopy multigraphs, which is aperiodic by Lemma 2.5. -/
theorem aperiodic_of_subset {T : Finset (LoopyMultigraph (Stub k))}
    (hT : T ⊆ stubSpace .loopyMultigraph k) (hM : 2 ≤ numEdges k) (hne : T.Nonempty) :
    Aperiodic (graphOfGraphs T) := by
  by_cases h : ∀ E, graphOfGraphs T E E = 0
  · obtain rfl := eq_stubSpace_of_no_rejected hT hne h
    exact (lemma2_5 hne).1 hM
  · push Not at h
    exact aperiodic_of_cycles (.inl (h.imp fun _ => Nat.pos_of_ne_zero))

/-- **Proof of Lemma 2.9** (`no_rejected_swaps`). When all the degrees are less than two there are
no rejected swaps: every stub-labeled loopy multigraph is simple, so the graph of stub-labeled
simple graphs, or of multigraphs, is the one of the loopy multigraphs. -/
theorem stubSpace_eq_of_degree_lt_two (κ : Kind) (hk : ∀ i, k i < 2) :
    stubSpace κ k = stubSpace .loopyMultigraph k := by
  refine (stubSpace_subset κ k).antisymm fun E hE => ?_
  have hE1 := (mem_stubSpace.1 hE).1
  refine mem_stubSpace.2 ⟨hE1, fun _ e he hd => ?_, fun _ => ?_⟩
  · induction e with
    | h u v =>
      obtain rfl : u = v := Sym2.mk_isDiag_iff.1 hd
      have h1 := degree_mono (Multiset.singleton_le.2 he) u
      rw [degree_singleton, count_toMultiset_mk, degree_unlabel_of_forall_eq_one hE1] at h1
      have := hk u
      simp at h1; omega
  · rw [Multiset.nodup_iff_count_le_one]
    intro e
    induction e with
    | h u v =>
      by_contra hlt
      have h2 : ({s(u, v), s(u, v)} : LoopyMultigraph V) ≤ unlabel E := by
        rw [show ({s(u, v), s(u, v)} : LoopyMultigraph V) = Multiset.replicate 2 s(u, v) from rfl,
          ← Multiset.le_count_iff_replicate_le]
        omega
      have h1 := degree_mono h2 u
      rw [degree_pair, count_toMultiset_mk, degree_unlabel_of_forall_eq_one hE1] at h1
      have := hk u
      simp at h1; omega

/-- **Lemma 2.9** (`stub_aperiodic`). The graph of stub-labeled simple graphs and the graph of
stub-labeled multigraphs are aperiodic graphs, when they have vertices (with the convention of
Lemma 2.5 on graphs with a single edge). The same holds for the stub-labeled graphs of the other
kinds. -/
theorem lemma2_9 {κ : Kind} (h : (stubSpace κ k).Nonempty) :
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
space `S` of graphs with degree sequence `k` and at least two edges is aperiodic. The self-loop, or
the cycles, of the stub-labeled graph of graphs (`exists_cycles`) apply directly, or a double edge
swap of a cycle is between two graphs in the same stub-isomorphism class, and then it is a self-loop
of the vertex-labeled graph of graphs. -/
theorem aperiodic_vertexGraphOfGraphs {S : Finset (LoopyMultigraph V)}
    (hS : S ⊆ vertexSpace .loopyMultigraph k) (hM : 2 ≤ numEdges k) (hne : S.Nonempty) :
    Aperiodic (vertexGraphOfGraphs k S) := by
  have hne' : (stubLabeled k S).Nonempty := by
    obtain ⟨G, hG⟩ := hne
    obtain ⟨E, hE, h⟩ := exists_unlabel (k := k) (mem_vertexSpace.1 (hS hG)).1
    exact ⟨E, mem_stubLabeled.2 ⟨hE, h ▸ hG⟩⟩
  let f : stubLabeled k S → S := fun E => ⟨unlabel E.1, (mem_stubLabeled.1 E.2).2⟩
  have hf : ∀ {E F}, 0 < graphOfGraphs (stubLabeled k S) E F →
      0 < vertexGraphOfGraphs k S (f E) (f F) := vertexGraphOfGraphs_pos
  have hself : ∀ {E F}, 0 < graphOfGraphs (stubLabeled k S) E F → f E = f F →
      0 < vertexGraphOfGraphs k S (f E) (f E) := fun h he => by
    have := hf h; rwa [← he] at this
  refine aperiodic_of_cycles ?_
  rcases exists_cycles (stubLabeled_subset S) hM hne' with
    ⟨E, h⟩ | ⟨E₀, E₁, E₂, h01, h10, h12, h20⟩
  · exact .inl ⟨f E, hf h⟩
  by_cases hclass : f E₀ = f E₁ ∨ f E₁ = f E₂ ∨ f E₂ = f E₀
  · rcases hclass with h | h | h
    · exact .inl ⟨_, hself h01 h⟩
    · exact .inl ⟨_, hself h12 h⟩
    · exact .inl ⟨_, hself h20 h⟩
  · exact .inr ⟨f E₀, f E₁, f E₂, hf h01, hf h10, hf h12, hf h20⟩

/-- **Lemma 2.15** (`vertex_aperiodic_s`). The graphs of vertex-labeled simple graphs, of
vertex-labeled multigraphs and of vertex-labeled loopy multigraphs are aperiodic graphs, when they
have vertices (with the convention of Lemma 2.5 on graphs with a single edge). The same holds for
loopy graphs. -/
theorem lemma2_15 {κ : Kind} (h : (vertexSpace κ k).Nonempty) :
    (2 ≤ numEdges k → Aperiodic (vertexGraphOfGraphs k (vertexSpace κ k))) ∧
      (numEdges k < 2 → #(vertexSpace κ k) = 1) := by
  refine ⟨fun hM => aperiodic_vertexGraphOfGraphs (vertexSpace_subset κ k) hM h, fun hM => ?_⟩
  exact card_vertexSpace_eq_one (vertexSpace_subset κ k) hM h

end Fosdick2018
