module

public import Fosdick2018.Section2.GraphOfGraphs
public import Fosdick2018.Graph.SimpleGraph
public import Fosdick2018.Graph.Stubs

/-! # Lemmas 2.4, 2.10, 2.11 and 2.14: graphs of graphs are strongly connected -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-- The graph of graphs of a space is strongly connected when any two graphs of the space are joined
by double edge swaps within the space. -/
theorem stronglyConnected_graphOfGraphs_iff {α : Type*} [DecidableEq α]
    {T : Finset (LoopyMultigraph α)} :
    StronglyConnected (graphOfGraphs T) ↔ ∀ E ∈ T, ∀ F ∈ T, SwapsWithin T E F := by
  classical
  have hstep : ∀ {E F : T}, 0 < graphOfGraphs T E F → SwapsWithin T E.1 F.1 := by
    intro E F h
    by_cases hEF : E = F
    · rw [hEF]
    · rw [graphOfGraphs_apply_of_ne hEF] at h
      split_ifs at h with hs
      · exact .single ⟨hs, F.2⟩
      · exact absurd h (lt_irrefl _)
  constructor
  · intro h E hE F hF
    have := h ⟨E, hE⟩ ⟨F, hF⟩
    generalize (⟨F, hF⟩ : T) = F' at this
    suffices ∀ F' : T, Relation.ReflTransGen (fun a b => 0 < graphOfGraphs T a b) ⟨E, hE⟩ F' →
      SwapsWithin T E F'.1 from this ⟨F, hF⟩ (h _ _)
    intro F' h'
    induction h' with
    | refl => exact .refl
    | tail _ h2 ih => exact ih.trans (hstep h2)
  · rintro h ⟨E, hE⟩ ⟨F, hF⟩
    have := h E hE F hF
    suffices ∀ F, SwapsWithin T E F → ∀ hF : F ∈ T,
      Relation.ReflTransGen (fun a b => 0 < graphOfGraphs T a b) ⟨E, hE⟩ ⟨F, hF⟩ from this F ‹_› hF
    intro F h'
    induction h' with
    | refl => exact fun _ => .refl
    | @tail B C h1 h2 ih =>
      intro hC
      have hB : B ∈ T := SwapsWithin.mem h1 hE
      by_cases hBC : B = C
      · subst hBC; exact ih hC
      · refine (ih hB).tail ?_
        rw [graphOfGraphs_apply_of_ne fun h => hBC (congrArg Subtype.val h), ite_eq_left h2.1]
        exact one_pos

/-- **Proof of Lemma 2.4** (`stub_permute`). Double edge swaps permute the stub labels: two
stub-isomorphic graphs are joined by swaps within their stub-isomorphism class. -/
theorem swapsWithin_of_unlabel_eq {E F : LoopyMultigraph (Stub k)} (hE : ∀ s, degree E s = 1)
    (hF : ∀ s, degree F s = 1) (h : unlabel E = unlabel F) :
    SwapsWithin (stubLabeled k {unlabel E}) E F := by
  obtain ⟨n, hn⟩ : ∃ n, (E - F).card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing E with
  | _ n ih =>
  have hc : E.card = F.card := by rw [← card_unlabel, h, card_unlabel]
  by_cases hEF : E = F
  · rw [hEF]
  -- An edge `(a,b)` of `F` that `E` does not have, and an edge `(a',b')` of `E` that joins the same
  -- vertices and that `F` does not have.
  obtain ⟨e, he⟩ := exists_mem_sub hc hEF
  have hsub : unlabel (E - F) = unlabel (F - E) := by
    have h1 := congrArg unlabel (sub_add_inter E F)
    have h2 := congrArg unlabel (sub_add_inter F E)
    rw [unlabel_add] at h1 h2
    rw [Multiset.inter_comm F E, ← h, ← h1] at h2
    exact (add_right_cancel h2).symm
  obtain ⟨a, b, rfl⟩ : ∃ a b, e = s(a, b) := by
    induction e with | h a b => exact ⟨a, b, rfl⟩
  obtain ⟨a', b', he', ha', hb'⟩ : ∃ a' b', s(a', b') ∈ E - F ∧ a'.1 = a.1 ∧ b'.1 = b.1 := by
    have h1 : s(a.1, b.1) ∈ unlabel (E - F) := by
      rw [hsub]; exact Multiset.mem_map.2 ⟨_, he, rfl⟩
    obtain ⟨e', he', h2⟩ := Multiset.mem_map.1 h1
    induction e' with
    | h c d =>
      rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact ⟨c, d, he', h3, h4⟩
      · exact ⟨d, c, Sym2.eq_swap ▸ he', h4, h3⟩
  have haF : s(a, b) ∈ F := Multiset.mem_of_le tsub_le_self he
  have haE : s(a, b) ∉ E := fun h1 => by
    have h2 := weight_eq_one hE h1
    have h3 := weight_eq_one hF haF
    rw [← Multiset.count_pos, Multiset.count_sub] at he
    rw [weight] at h2 h3
    omega
  have haE' : s(a', b') ∈ E := Multiset.mem_of_le tsub_le_self he'
  have haF' : s(a', b') ∉ F := fun h1 => by
    have h2 := weight_eq_one hF h1
    have h3 := weight_eq_one hE haE'
    rw [← Multiset.count_pos, Multiset.count_sub] at he'
    rw [weight] at h2 h3
    omega
  -- Exchange the stubs `a` and `a'`, and then `b` and the stub that is joined to `a`.
  set σ := Equiv.swap a a' with hσ
  set b'' := σ b' with hb''
  set τ := Equiv.swap b b'' with hτ
  have hσ1 : ∀ x : Stub k, (σ x).1 = x.1 := by
    intro x
    rw [hσ, Equiv.swap_apply_def]
    split_ifs with h1 h1
    · rw [h1, ha']
    · rw [h1, ha']
    · rfl
  have hb1 : b''.1 = b.1 := by rw [hb'', hσ1, hb']
  have hτ1 : ∀ x : Stub k, (τ x).1 = x.1 := by
    intro x
    rw [hτ, Equiv.swap_apply_def]
    split_ifs with h1 h1
    · rw [h1, hb1]
    · rw [h1, hb1]
    · rfl
  set E₁ := relabel σ E with hE₁
  have hE₁1 : ∀ s, degree E₁ s = 1 := degree_relabel_eq_one hE
  set E₂ := relabel τ E₁ with hE₂
  have hE₂1 : ∀ s, degree E₂ s = 1 := degree_relabel_eq_one hE₁1
  have hu1 : unlabel E₁ = unlabel E := unlabel_relabel hσ1 E
  have hu2 : unlabel E₂ = unlabel E := (unlabel_relabel hτ1 E₁).trans hu1
  have hpath : SwapsWithin (stubLabeled k {unlabel E}) E E₂ := by
    have hm1 : E₁ ∈ stubLabeled k {unlabel E} :=
      mem_stubLabeled.2 ⟨hE₁1, mem_singleton.2 hu1⟩
    have hm2 : E₂ ∈ stubLabeled k {unlabel E} :=
      mem_stubLabeled.2 ⟨hE₂1, mem_singleton.2 hu2⟩
    have h1 : SwapsWithin (stubLabeled k {unlabel E}) E E₁ := by
      rcases relabel_swap hE a a' with h1 | h1
      · rw [hE₁, h1]
      · exact .single ⟨h1, hm1⟩
    have h2 : SwapsWithin (stubLabeled k {unlabel E}) E₁ E₂ := by
      rcases relabel_swap hE₁1 b b'' with h1 | h1
      · rw [hE₂, h1]
      · exact .single ⟨h1, hm2⟩
    exact h1.trans h2
  -- The edge `(a,b)` is created, and the common edges of `E` and `F` are kept.
  have hab : a ≠ b := by
    rintro rfl
    have := hF a
    have h1 := degree_mono (Multiset.singleton_le.2 haF) a
    simp [count_toMultiset_mk] at h1
    omega
  have hab1 : s(a, b'') ∈ E₁ := by
    have := mem_relabel (σ := σ) haE'
    rwa [hσ, Equiv.swap_apply_right] at this
  have hab'' : a ≠ b'' := by
    intro h1
    have h2 := degree_mono (Multiset.singleton_le.2 hab1) a
    rw [hE₁1, ← h1] at h2
    simp [count_toMultiset_mk] at h2
  have hab2 : s(a, b) ∈ E₂ := by
    have := mem_relabel (σ := τ) hab1
    rwa [hτ, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab hab''] at this
  have hfix : ∀ e ∈ E ∩ F, ∀ x ∈ e, x ≠ a ∧ x ≠ b ∧ x ≠ a' ∧ x ≠ b' := by
    intro e he0 x hx
    obtain ⟨h1, h2⟩ := Multiset.mem_inter.1 he0
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
    · exact haE (eq_of_mem_of_degree_eq_one hF haF h2 hx ▸ h1)
    · exact haE (Sym2.eq_swap ▸ eq_of_mem_of_degree_eq_one hF (Sym2.eq_swap ▸ haF) h2 hx ▸ h1)
    · exact haF' (eq_of_mem_of_degree_eq_one hE haE' h1 hx ▸ h2)
    · exact haF' (Sym2.eq_swap ▸ eq_of_mem_of_degree_eq_one hE (Sym2.eq_swap ▸ haE') h1 hx ▸ h2)
  have hkeep1 : relabel σ (E ∩ F) = E ∩ F := relabel_eq_self fun e he0 x hx =>
    Equiv.swap_apply_of_ne_of_ne (hfix e he0 x hx).1 (hfix e he0 x hx).2.2.1
  have hkeep2 : relabel τ (E ∩ F) = E ∩ F := relabel_eq_self fun e he0 x hx => by
    refine Equiv.swap_apply_of_ne_of_ne (hfix e he0 x hx).2.1 fun h1 => ?_
    rw [h1, hb'', hσ, Equiv.swap_apply_def] at hx
    split_ifs at hx
    · exact (hfix e he0 _ hx).2.2.1 rfl
    · exact (hfix e he0 _ hx).1 rfl
    · exact (hfix e he0 _ hx).2.2.2 rfl
  have hle2 : E ∩ F ≤ E₂ := by
    rw [← hkeep2, ← hkeep1, hE₂, hE₁, hkeep1]
    exact Multiset.map_le_map (by
      conv_lhs => rw [← hkeep1]
      exact Multiset.map_le_map Multiset.inter_le_left)
  have hnot : s(a, b) ∉ E ∩ F := fun h1 => haE (Multiset.mem_inter.1 h1).1
  have hcard : (E ∩ F).card < (E₂ ∩ F).card := by
    refine lt_of_lt_of_le (Nat.lt_succ_self _) ?_
    rw [Nat.succ_eq_add_one, ← Multiset.card_cons s(a, b)]
    refine Multiset.card_le_card (Multiset.le_inter ?_ ?_)
    · exact (Multiset.cons_le_of_notMem hnot).2 ⟨hab2, hle2⟩
    · exact (Multiset.cons_le_of_notMem hnot).2 ⟨haF, Multiset.inter_le_right⟩
  have hc2 : E₂.card = E.card := by rw [← card_unlabel, hu2, card_unlabel]
  have h1 := congrArg Multiset.card (sub_add_inter E F)
  have h2 := congrArg Multiset.card (sub_add_inter E₂ F)
  rw [Multiset.card_add] at h1 h2
  have := ih (E₂ - F).card (by omega) hE₂1 (hu2.trans h) rfl
  rw [hu2] at this
  exact hpath.trans this

/-- **Proof of Lemma 2.4** (`stub_lift`). For any space `S`, the graph of the stub-labeled graphs of
`S` is strongly connected if and only if any two graphs of `S` are joined by vertex-labeled double
edge swaps within `S`. -/
theorem stronglyConnected_stubLabeled_iff {S : Finset (LoopyMultigraph V)}
    (hS : S ⊆ vertexSpace .loopyMultigraph k) :
    StronglyConnected (graphOfGraphs (stubLabeled k S)) ↔ ∀ G ∈ S, ∀ H ∈ S, SwapsWithin S G H := by
  rw [stronglyConnected_graphOfGraphs_iff]
  have hlift : ∀ G ∈ S, ∃ E ∈ stubLabeled k S, unlabel E = G := by
    intro G hG
    obtain ⟨E, hE, h⟩ := exists_unlabel (k := k) (mem_vertexSpace.1 (hS hG)).1
    exact ⟨E, mem_stubLabeled.2 ⟨hE, h ▸ hG⟩, h⟩
  constructor
  · intro h G hG H hH
    obtain ⟨E, hE, rfl⟩ := hlift G hG
    obtain ⟨F, hF, rfl⟩ := hlift H hH
    have := h E hE F hF
    clear hF hH
    induction this with
    | refl => exact .refl
    | tail _ h2 ih => exact ih.tail ⟨h2.1.unlabel, (mem_stubLabeled.1 h2.2).2⟩
  · intro h E hE F hF
    obtain ⟨hE1, hE2⟩ := mem_stubLabeled.1 hE
    obtain ⟨hF1, hF2⟩ := mem_stubLabeled.1 hF
    -- Lift the path from `unlabel E` to `unlabel F`, and permute the stub labels at its end.
    obtain ⟨F', hEF', hF'⟩ : ∃ F', SwapsWithin (stubLabeled k S) E F' ∧ unlabel F' = unlabel F := by
      have := h _ hE2 _ hF2
      clear hF hF1 hF2
      generalize unlabel F = H at this
      induction this with
      | refl => exact ⟨E, .refl, rfl⟩
      | tail h1 h2 ih =>
        obtain ⟨F₁, h3, h4⟩ := ih
        rw [← h4] at h2
        obtain ⟨F₂, h5, h6⟩ := exists_isSwap_lift h2.1
        have h7 := (mem_stubLabeled.1 (SwapsWithin.mem h3 hE)).1
        exact ⟨F₂, h3.tail ⟨h5, mem_stubLabeled.2
          ⟨fun s => (h5.degree_eq s).trans (h7 s), h6 ▸ h2.2⟩⟩, h6⟩
    have hm := mem_stubLabeled.1 (SwapsWithin.mem hEF' hE)
    refine hEF'.trans (SwapsWithin.mono ?_ (swapsWithin_of_unlabel_eq hm.1 hF1 hF'))
    intro K hK
    obtain ⟨h1, h2⟩ := mem_stubLabeled.1 hK
    exact mem_stubLabeled.2 ⟨h1, mem_singleton.1 h2 ▸ hm.2⟩

/-- The path of vertex-labeled double edge swaps in the proof of Lemma 2.4: when `H` has an edge
`(u,v)` that `G` does not have, `G` has edges `(u,x)` and `(v,y)` that `H` does not have, and the
swap `(u,x), (v,y) ⇝ (u,v), (x,y)` brings `G` closer to `H`. -/
theorem swapsWithin_loopyMultigraph {G H : LoopyMultigraph V}
    (hG : G ∈ vertexSpace .loopyMultigraph k) (hH : H ∈ vertexSpace .loopyMultigraph k) :
    SwapsWithin (vertexSpace .loopyMultigraph k) G H := by
  obtain ⟨n, hn⟩ : ∃ n, numEdges k - (G ∩ H).card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  have hG1 := (mem_vertexSpace.1 hG).1
  have hH1 := (mem_vertexSpace.1 hH).1
  by_cases hGH : G = H
  · rw [hGH]
  obtain ⟨e, he⟩ := exists_mem_sub ((card_eq_numEdges hG1).trans (card_eq_numEdges hH1).symm) hGH
  obtain ⟨u, v, rfl⟩ : ∃ u v, e = s(u, v) := by
    induction e with | h u v => exact ⟨u, v, rfl⟩
  obtain ⟨x, y, hP⟩ := exists_pair_le_sub (fun i => (hG1 i).trans (hH1 i).symm) he
  have hs : IsSwap G (swap G u x v y) := ⟨u, x, v, y, hP.trans tsub_le_self, rfl⟩
  have hm : swap G u x v y ∈ vertexSpace .loopyMultigraph k :=
    mem_vertexSpace.2 ⟨fun i => (hs.degree_eq i).trans (hG1 i), allows_loopyMultigraph _⟩
  have h1 := card_inter_lt he hP
  have h2 : (swap G u x v y ∩ H).card ≤ numEdges k :=
    (Multiset.card_le_card Multiset.inter_le_right).trans (card_eq_numEdges hH1).le
  exact .head ⟨hs, hm⟩ (ih _ (by omega) hm rfl)

/-- **Lemma 2.4** (`stub_multi_connected`). The graph of stub-labeled loopy multigraphs is a
strongly connected graph. -/
theorem lemma2_4 (k : V → ℕ) :
    StronglyConnected (graphOfGraphs (stubSpace .loopyMultigraph k)) := by
  refine (stronglyConnected_stubLabeled_iff subset_rfl).2 fun G hG H hH => ?_
  exact swapsWithin_loopyMultigraph hG hH

/-- The path of vertex-labeled double edge swaps in the proof of Lemma 2.10: when the swap
`(u,x), (v,x) ⇝ (u,v), (x,x)` of the proof of Lemma 2.4 would create a self-loop, `H` has an edge
`(x,z)` that `G` does not have, and the swap `(u,v), (x,z) ⇝ (u,x), (v,z)` brings `H` closer to
`G`. -/
theorem swapsWithin_multigraph {G H : LoopyMultigraph V}
    (hG : G ∈ vertexSpace .multigraph k) (hH : H ∈ vertexSpace .multigraph k) :
    SwapsWithin (vertexSpace .multigraph k) G H := by
  obtain ⟨n, hn⟩ : ∃ n, numEdges k - (G ∩ H).card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing G H with
  | _ n ih =>
  obtain ⟨hG1, hG2⟩ := mem_vertexSpace.1 hG
  obtain ⟨hH1, hH2⟩ := mem_vertexSpace.1 hH
  rw [allows_multigraph] at hG2 hH2
  by_cases hGH : G = H
  · rw [hGH]
  have hd : ∀ i, degree G i = degree H i := fun i => (hG1 i).trans (hH1 i).symm
  obtain ⟨e, he⟩ := exists_mem_sub ((card_eq_numEdges hG1).trans (card_eq_numEdges hH1).symm) hGH
  obtain ⟨u, v, rfl⟩ : ∃ u v, e = s(u, v) := by
    induction e with | h u v => exact ⟨u, v, rfl⟩
  have huv : u ≠ v := hH2 _ (Multiset.mem_of_le tsub_le_self he)
  obtain ⟨x, y, hP⟩ := exists_pair_le_sub hd he
  have hle : ∀ {A B : LoopyMultigraph V}, (∀ i, degree B i = k i) →
      (A ∩ B).card ≤ numEdges k := fun hB =>
    (Multiset.card_le_card Multiset.inter_le_right).trans (card_eq_numEdges hB).le
  -- A swap of loop-free graphs that adds two edges between distinct vertices is loop-free.
  have hloop : ∀ {A : LoopyMultigraph V} {a b c d : V}, A ∈ vertexSpace .multigraph k →
      {s(a, b), s(c, d)} ≤ A → a ≠ c → b ≠ d → swap A a b c d ∈ vertexSpace .multigraph k := by
    intro A a b c d hA hP hac hbd
    obtain ⟨hA1, hA2⟩ := mem_vertexSpace.1 hA
    refine mem_vertexSpace.2 ⟨fun i => (degree_swap hP i).trans (hA1 i), allows_multigraph.2 ?_⟩
    intro e he
    rw [swap, Multiset.mem_add] at he
    rcases he with he | he
    · exact allows_multigraph.1 hA2 e (Multiset.mem_of_le tsub_le_self he)
    · rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact hac
      · exact hbd
  by_cases hxy : x = y
  · -- The two edges of `G` share the vertex `x`.
    subst hxy
    have hx2 : 2 ≤ degree (G - H) x := by
      refine le_trans ?_ (degree_mono hP x)
      rw [degree_pair, count_toMultiset_mk, count_toMultiset_mk]; simp only [ite_true]; omega
    rw [degree_sub_eq hd] at hx2
    obtain ⟨z, hz⟩ := exists_mem_of_degree_pos (G := H - G) (i := x) (by omega)
    obtain ⟨hux, hvx⟩ := pair_le_iff.1 hP
    replace hvx := Multiset.mem_of_mem_erase hvx
    have hzu : z ≠ u := by rintro rfl; exact notMem_sub_of_mem hux (Sym2.eq_swap ▸ hz)
    have hzv : z ≠ v := by rintro rfl; exact notMem_sub_of_mem hvx (Sym2.eq_swap ▸ hz)
    have hux' : u ≠ x := hG2 _ (Multiset.mem_of_le tsub_le_self hux)
    have hQ : {s(u, v), s(x, z)} ≤ H - G := by
      refine pair_le_iff.2 ⟨he, (Multiset.mem_erase_of_ne fun h => ?_).2 hz⟩
      rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩
      · exact hux' h.symm
      · exact hzu h
    have hm := hloop hH (hQ.trans tsub_le_self) hux' (Ne.symm hzv)
    have h1 := card_inter_lt hux hQ
    rw [Multiset.inter_comm H, Multiset.inter_comm _ G] at h1
    have h2 := hle (A := G) (mem_vertexSpace.1 hm).1
    refine (ih _ (by omega) hG hm rfl).trans ?_
    exact SwapsWithin.symm (.single ⟨⟨u, v, x, z, hQ.trans tsub_le_self, rfl⟩, hm⟩) hH
  · have hm := hloop hG (hP.trans tsub_le_self) huv hxy
    have h1 := card_inter_lt he hP
    have h2 := hle (A := swap G u x v y) hH1
    exact .head ⟨⟨u, x, v, y, hP.trans tsub_le_self, rfl⟩, hm⟩ (ih _ (by omega) hm hH rfl)

/-- **Lemma 2.10** (`stub_multi_noloops_connected`). The graph of stub-labeled multigraphs is a
strongly connected graph. -/
theorem lemma2_10 (k : V → ℕ) :
    StronglyConnected (graphOfGraphs (stubSpace .multigraph k)) := by
  refine (stronglyConnected_stubLabeled_iff (vertexSpace_subset _ k)).2 fun G hG H hH => ?_
  exact swapsWithin_multigraph hG hH

/-- Any two simple graphs with the same degrees are joined by double edge swaps through simple
graphs, from the theorem that `External.Taylor1981` states. -/
theorem swapsWithin_simple {G H : LoopyMultigraph V}
    (hG : G ∈ vertexSpace .simple k) (hH : H ∈ vertexSpace .simple k) :
    SwapsWithin (vertexSpace .simple k) G H := by
  obtain ⟨hG1, hG2⟩ := mem_vertexSpace.1 hG
  obtain ⟨hH1, hH2⟩ := mem_vertexSpace.1 hH
  obtain ⟨G, rfl⟩ := exists_ofSimpleGraph hG2
  obtain ⟨H, rfl⟩ := exists_ofSimpleGraph hH2
  have h := External.Taylor1981.switching_connected G H fun i => by
    rw [← degree_ofSimpleGraph, ← degree_ofSimpleGraph, hG1, hH1]
  clear hH hH1 hH2
  induction h with
  | refl => exact .refl
  | tail _ h2 ih =>
    have hs := isSwap_ofSimpleGraph h2
    refine ih.tail ⟨hs, mem_vertexSpace.2 ⟨fun i => ?_, allows_ofSimpleGraph _⟩⟩
    rw [hs.degree_eq, SwapsWithin.degree_eq ih, hG1]

/-- **Lemma 2.11** (`stub_simple_connected`). The graph of stub-labeled simple graphs is a strongly
connected graph (Berge 1962, Eggleton and Holton 1981, Taylor 1981, and others). The paper gives no
proof. The switchings of the vertex-labeled graphs are those of
`External.Taylor1981.switching_connected`, whose proof reduces the number of edges in which the two
graphs differ, by a switching in one or the other graph. -/
theorem lemma2_11 (k : V → ℕ) :
    StronglyConnected (graphOfGraphs (stubSpace .simple k)) := by
  refine (stronglyConnected_stubLabeled_iff (vertexSpace_subset _ k)).2 fun G hG H hH => ?_
  exact swapsWithin_simple hG hH

/-- An edge between two stub-labeled graphs is an edge between their vertex-labeled graphs. -/
theorem vertexGraphOfGraphs_pos {S : Finset (LoopyMultigraph V)} {E F : stubLabeled k S}
    (h : 0 < graphOfGraphs (stubLabeled k S) E F) :
    0 < vertexGraphOfGraphs k S ⟨unlabel E.1, (mem_stubLabeled.1 E.2).2⟩
      ⟨unlabel F.1, (mem_stubLabeled.1 F.2).2⟩ := by
  rw [vertexGraphOfGraphs]
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨E, mem_univ _, ?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨F, mem_univ _, ?_⟩
  rwa [ite_eq_left ⟨rfl, rfl⟩]

/-- **Section 2.4** (`vertex_conn_any`). The graph of the vertex-labeled graphs of a space inherits
strong connectivity from the graph of its stub-labeled graphs. -/
theorem stronglyConnected_vertexGraphOfGraphs {S : Finset (LoopyMultigraph V)}
    (hS : S ⊆ vertexSpace .loopyMultigraph k)
    (h : StronglyConnected (graphOfGraphs (stubLabeled k S))) :
    StronglyConnected (vertexGraphOfGraphs k S) := by
  classical
  rintro ⟨G, hG⟩ ⟨H, hH⟩
  obtain ⟨E, hE, rfl⟩ := exists_unlabel (k := k) (mem_vertexSpace.1 (hS hG)).1
  obtain ⟨F, hF, rfl⟩ := exists_unlabel (k := k) (mem_vertexSpace.1 (hS hH)).1
  exact Relation.ReflTransGen.lift
    (fun E : stubLabeled k S => (⟨unlabel E.1, (mem_stubLabeled.1 E.2).2⟩ : S))
    (fun _ _ => vertexGraphOfGraphs_pos) _ _
    (h ⟨E, mem_stubLabeled.2 ⟨hE, hG⟩⟩ ⟨F, mem_stubLabeled.2 ⟨hF, hH⟩⟩)

/-- **Lemma 2.14** (`vertex_conn`). The graphs of vertex-labeled loopy multigraphs, of
vertex-labeled multigraphs and of vertex-labeled simple graphs are strongly connected. -/
theorem lemma2_14 (k : V → ℕ) :
    StronglyConnected (vertexGraphOfGraphs k (vertexSpace .loopyMultigraph k)) ∧
      StronglyConnected (vertexGraphOfGraphs k (vertexSpace .multigraph k)) ∧
      StronglyConnected (vertexGraphOfGraphs k (vertexSpace .simple k)) := by
  exact ⟨stronglyConnected_vertexGraphOfGraphs subset_rfl (lemma2_4 k),
    stronglyConnected_vertexGraphOfGraphs (vertexSpace_subset _ k) (lemma2_10 k),
    stronglyConnected_vertexGraphOfGraphs (vertexSpace_subset _ k) (lemma2_11 k)⟩

end Fosdick2018
