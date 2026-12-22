module

public import Fosdick2018.Graph.Paths

/-! # Labeling the stubs of a graph

Every graph with the degree sequence `k` is the vertex-labeled graph of a stub-labeled one, a double
edge swap of vertex-labeled graphs lifts to a swap of stub-labeled ones, and a transposition of two
stubs of one vertex is a double edge swap. -/

@[expose] public section

open Finset

namespace Fosdick2018

/-! ### Every graph has a stub labeling -/

/-- A graph whose degrees count the elements of `A` over each vertex comes from a perfect matching
of `A`. -/
theorem exists_matching_map {α V : Type*} [DecidableEq α] [DecidableEq V] (f : α → V)
    (G : LoopyMultigraph V) (A : Finset α) (h : ∀ i, degree G i = #{a ∈ A | f a = i}) :
    ∃ E : LoopyMultigraph α, (∀ a, degree E a = if a ∈ A then 1 else 0) ∧
      E.map (Sym2.map f) = G := by
  induction G using Multiset.induction_on generalizing A with
  | empty =>
    refine ⟨0, fun a => ?_, rfl⟩
    have : a ∉ A := fun ha => by
      have := h (f a)
      rw [degree_zero, eq_comm, card_eq_zero, filter_eq_empty_iff] at this
      exact this ha rfl
    rw [ite_eq_right this, degree_zero]
  | cons e G ih =>
    induction e with
    | h u v =>
      simp only [degree_cons, count_toMultiset_mk] at h
      obtain ⟨a, ha, hau⟩ : ∃ a ∈ A, f a = u := by
        have h1 := h u
        rw [ite_eq_left rfl] at h1
        obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < #{a ∈ A | f a = u})
        exact ⟨a, mem_filter.1 ha⟩
      have hA : ∀ i, #{b ∈ A | f b = i} = #{b ∈ A.erase a | f b = i} + if i = u then 1 else 0 := by
        intro i
        rw [filter_erase]
        by_cases hi : i = u
        · rw [ite_eq_left hi, card_erase_add_one (mem_filter.2 ⟨ha, hau.trans hi.symm⟩)]
        · rw [ite_eq_right hi, add_zero, erase_eq_of_notMem]
          exact fun hm => hi ((mem_filter.1 hm).2.symm.trans hau)
      obtain ⟨b, hb, hbv⟩ : ∃ b ∈ A.erase a, f b = v := by
        have h1 := h v
        rw [ite_eq_left (rfl : v = v), hA] at h1
        obtain ⟨b, hb⟩ := card_pos.1 (by omega : 0 < #{b ∈ A.erase a | f b = v})
        exact ⟨b, mem_filter.1 hb⟩
      have hB : ∀ i, #{c ∈ A.erase a | f c = i} =
          #{c ∈ (A.erase a).erase b | f c = i} + if i = v then 1 else 0 := by
        intro i
        conv_rhs => rw [filter_erase]
        by_cases hi : i = v
        · rw [ite_eq_left hi, card_erase_add_one (mem_filter.2 ⟨hb, hbv.trans hi.symm⟩)]
        · rw [ite_eq_right hi, add_zero, erase_eq_of_notMem (a := b)]
          exact fun hm => hi ((mem_filter.1 hm).2.symm.trans hbv)
      obtain ⟨E, hE, hEG⟩ := ih ((A.erase a).erase b) fun i => by
        have := h i; rw [hA, hB] at this; omega
      refine ⟨s(a, b) ::ₘ E, fun c => ?_, ?_⟩
      · rw [degree_cons, hE, count_toMultiset_mk]
        have hba := (mem_erase.1 hb).1
        have hbA := (mem_erase.1 hb).2
        by_cases h1 : c = a
        · subst h1; simp [ha, Ne.symm hba]
        · by_cases h2 : c = b
          · subst h2; simp [h1, hbA]
          · simp [h1, h2]
      · rw [Multiset.map_cons, hEG, Sym2.map_mk, hau, hbv]

variable {V : Type*} [DecidableEq V] {k : V → ℕ}

/-- Every graph with the degree sequence `k` is the vertex-labeled graph of a stub-labeled one. -/
theorem exists_unlabel [Fintype V] {G : LoopyMultigraph V} (hG : ∀ i, degree G i = k i) :
    ∃ E : LoopyMultigraph (Stub k), (∀ s, degree E s = 1) ∧ unlabel E = G := by
  obtain ⟨E, hE, h⟩ := exists_matching_map (Sigma.fst : Stub k → V) G univ fun i => by
    rw [hG, card_filter, Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  exact ⟨E, by simpa using hE, h⟩

/-- A vertex-labeled double edge swap lifts to a stub-labeled one, from any stub labeling of the
first graph. -/
theorem exists_quad_lift {E : LoopyMultigraph (Stub k)} {u v x y : V}
    (h : {s(u, v), s(x, y)} ≤ unlabel E) :
    ∃ a b c d : Stub k, {s(a, b), s(c, d)} ≤ E ∧ a.1 = u ∧ b.1 = v ∧ c.1 = x ∧ d.1 = y := by
  have hr : ((u, v), (x, y)) ∈ swapQuads (unlabel E) := mem_swapQuads.2 h
  rw [← map_swapQuads] at hr
  obtain ⟨r, hr, heq⟩ := Multiset.mem_map.1 hr
  simp only [unlabelQuad, Prod.mk.injEq] at heq
  exact ⟨r.1.1, r.1.2, r.2.1, r.2.2, mem_swapQuads.1 hr, heq.1.1, heq.1.2, heq.2.1, heq.2.2⟩

theorem exists_isSwap_lift {E : LoopyMultigraph (Stub k)} {H : LoopyMultigraph V}
    (h : IsSwap (unlabel E) H) : ∃ F, IsSwap E F ∧ unlabel F = H := by
  obtain ⟨u, v, x, y, h, rfl⟩ := h
  obtain ⟨a, b, c, d, h', rfl, rfl, rfl, rfl⟩ := exists_quad_lift h
  exact ⟨_, ⟨a, b, c, d, h', rfl⟩, unlabel_swap h'⟩

/-- **Section 2.4** (`swap_unlabel`). Stub-labeled double edge swaps map onto vertex-labeled double
edge swaps by ignoring the stub labels: the vertex-labeled graphs that a swap makes of the graph of
`E` are those of the stub-labeled graphs that a swap makes of `E`. -/
theorem isSwap_unlabel_iff {E : LoopyMultigraph (Stub k)} {H : LoopyMultigraph V} :
    IsSwap (unlabel E) H ↔ ∃ F, IsSwap E F ∧ unlabel F = H :=
  ⟨exists_isSwap_lift, fun ⟨_, h, h'⟩ => h' ▸ h.unlabel⟩

/-! ### Transpositions of stubs -/

/-- Permute the stubs of a graph. -/
def relabel {α : Type*} (σ : Equiv.Perm α) (E : LoopyMultigraph α) : LoopyMultigraph α :=
  E.map (Sym2.map σ)

theorem mem_relabel {α : Type*} {σ : Equiv.Perm α} {E : LoopyMultigraph α} {a b : α}
    (h : s(a, b) ∈ E) : s(σ a, σ b) ∈ relabel σ E :=
  Multiset.mem_map.2 ⟨_, h, rfl⟩

theorem degree_relabel {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (E : LoopyMultigraph α)
    (a : α) : degree (relabel σ E) (σ a) = degree E a := by
  induction E using Multiset.induction_on with
  | empty => rfl
  | cons e E ih =>
    rw [relabel, Multiset.map_cons, degree_cons, degree_cons, ← ih, relabel]
    congr 1
    induction e with
    | h b c => simp [count_toMultiset_mk]

theorem degree_relabel_eq_one {α : Type*} [DecidableEq α] {σ : Equiv.Perm α}
    {E : LoopyMultigraph α} (hE : ∀ a, degree E a = 1) (a : α) : degree (relabel σ E) a = 1 := by
  rw [← σ.apply_symm_apply a, degree_relabel, hE]

omit [DecidableEq V] in
theorem unlabel_relabel {σ : Equiv.Perm (Stub k)} (hσ : ∀ a, (σ a).1 = a.1)
    (E : LoopyMultigraph (Stub k)) : unlabel (relabel σ E) = unlabel E := by
  rw [unlabel, relabel, Multiset.map_map, unlabel]
  refine Multiset.map_congr rfl fun e _ => ?_
  induction e with | h a b => simp [hσ]

theorem relabel_eq_self {α : Type*} {σ : Equiv.Perm α} {E : LoopyMultigraph α}
    (h : ∀ e ∈ E, ∀ a ∈ e, σ a = a) : relabel σ E = E := by
  conv_rhs => rw [← Multiset.map_id E]
  refine Multiset.map_congr rfl fun e he => ?_
  have := h e he
  induction e with
  | h a b => simp [this a, this b]

/-- In a graph in which each vertex has degree one, a vertex is on a single edge. -/
theorem eq_of_mem_of_degree_eq_one {α : Type*} [DecidableEq α] {E : LoopyMultigraph α}
    (hE : ∀ a, degree E a = 1) {a b : α} {e : Sym2 α} (h : s(a, b) ∈ E) (he : e ∈ E) (ha : a ∈ e) :
    e = s(a, b) := by
  by_contra hne
  obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.1 ha
  exact (ends_ne hE (pair_le_iff.2 ⟨h, (Multiset.mem_erase_of_ne hne).2 he⟩)).2.1 rfl

/-- The transposition of two stubs is a double edge swap, or leaves the graph as it is. -/
theorem relabel_swap {α : Type*} [DecidableEq α] {E : LoopyMultigraph α}
    (hE : ∀ a, degree E a = 1) (a b : α) :
    relabel (Equiv.swap a b) E = E ∨ IsSwap E (relabel (Equiv.swap a b) E) := by
  obtain ⟨c, hc⟩ := exists_mem_of_degree_pos (G := E) (i := a) (by rw [hE]; omega)
  obtain ⟨d, hd⟩ := exists_mem_of_degree_pos (G := E) (i := b) (by rw [hE]; omega)
  by_cases hab : a = b
  · left; subst hab
    exact relabel_eq_self fun e _ x _ => by simp
  by_cases hbc : b = c
  · left; subst hbc
    refine (Multiset.map_congr rfl fun e he => ?_).trans (Multiset.map_id E)
    by_cases hae : a ∈ e
    · rw [eq_of_mem_of_degree_eq_one hE hc he hae]; simp [Sym2.eq_swap]
    · by_cases hbe : b ∈ e
      · exact absurd (eq_of_mem_of_degree_eq_one hE (Sym2.eq_swap ▸ hc) he hbe ▸ (by simp)) hae
      · induction e with
        | h x y =>
          simp only [Sym2.mem_iff, not_or] at hae hbe
          simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hae.1) (Ne.symm hbe.1),
            Equiv.swap_apply_of_ne_of_ne (Ne.symm hae.2) (Ne.symm hbe.2)]
  · right
    have hne : s(b, d) ≠ s(a, c) := fun h => by
      rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
      · exact hab h.symm
      · exact hbc h
    have hP : {s(a, c), s(b, d)} ≤ E := pair_le_iff.2 ⟨hc, (Multiset.mem_erase_of_ne hne).2 hd⟩
    obtain ⟨-, h2, h3, h4, h5, h6⟩ := ends_ne hE hP
    refine isSwap_iff_exists_add.2 ⟨E - {s(a, c), s(b, d)}, a, c, d, b, ?_, ?_⟩
    · rw [Sym2.eq_swap (a := d), Multiset.sub_add_cancel hP]
    · have hR : relabel (Equiv.swap a b) (E - {s(a, c), s(b, d)}) = E - {s(a, c), s(b, d)} := by
        refine relabel_eq_self fun e he x hx => ?_
        have hdeg : ∀ z, z = a ∨ z = b → z ∉ e := by
          intro z hz hze
          obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hze
          have h7 := degree_pos_of_mem he
          have h8 := degree_sub hP z
          rw [hE, degree_pair, count_toMultiset_mk, count_toMultiset_mk] at h8
          rcases hz with rfl | rfl <;> simp only [ite_true] at h8 <;> omega
        refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
        · rintro rfl; exact hdeg x (.inl rfl) hx
        · rintro rfl; exact hdeg x (.inr rfl) hx
      conv_lhs => rw [← Multiset.sub_add_cancel hP, relabel, Multiset.map_add]
      rw [show (E - {s(a, c), s(b, d)}).map (Sym2.map (Equiv.swap a b)) = _ from hR]
      congr 1
      have hc' : Equiv.swap a b c = c := by
        refine Equiv.swap_apply_of_ne_of_ne ?_ (Ne.symm hbc)
        rintro rfl; exact (ends_ne hE hP).1 rfl
      have hd' : Equiv.swap a b d = d := Equiv.swap_apply_of_ne_of_ne (Ne.symm h3) (Ne.symm h6)
      rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Sym2.map_mk,
        Sym2.map_mk, hc', hd', Equiv.swap_apply_left, Equiv.swap_apply_right,
        ← Multiset.insert_eq_cons, Multiset.pair_comm, Sym2.eq_swap (a := b)]

end Fosdick2018
