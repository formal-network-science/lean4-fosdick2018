module

public import Fosdick2018.Section2.SwapChain

/-! # Triangle-loop swaps, and the chain that makes them

A triangle-loop swap replaces three self-loops at different vertices by a triangle on them, or a
triangle by three self-loops. In a stub-labeled graph, three self-loops become one of eight
triangles, and a triangle becomes one set of three self-loops. The chain that makes one of these
swaps has a doubly stochastic transition matrix. -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {α V : Type*} {f : α → V}

/-- The three edges `Q` of a triangle-loop swap that are self-loops, and the three edges `Q'` that
are a triangle. -/
def IsLoopsTriangle (f : α → V) (Q Q' : LoopyMultigraph α) : Prop :=
  ∃ u u' v v' w w' : α, f u = f u' ∧ f v = f v' ∧ f w = f w' ∧ f u ≠ f v ∧ f v ≠ f w ∧ f w ≠ f u ∧
    Q = {s(u, u'), s(v, v'), s(w, w')} ∧ Q' = {s(u', v), s(v', w), s(w', u)}

theorem isTriangleLoopSwap_iff {G H : LoopyMultigraph α} :
    IsTriangleLoopSwap f G H ↔ ∃ R Q Q' : LoopyMultigraph α,
      (IsLoopsTriangle f Q Q' ∨ IsLoopsTriangle f Q' Q) ∧ G = R + Q ∧ H = R + Q' := by
  constructor
  · rintro ⟨R, u, u', v, v', w, w', h1, h2, h3, h4, h5, h6, ⟨h7, h8⟩ | ⟨h7, h8⟩⟩
    · exact ⟨R, _, _, .inl ⟨u, u', v, v', w, w', h1, h2, h3, h4, h5, h6, rfl, rfl⟩, h7, h8⟩
    · exact ⟨R, _, _, .inr ⟨u, u', v, v', w, w', h1, h2, h3, h4, h5, h6, rfl, rfl⟩, h7, h8⟩
  · rintro ⟨R, Q, Q', ⟨u, u', v, v', w, w', h1, h2, h3, h4, h5, h6, rfl, rfl⟩ |
      ⟨u, u', v, v', w, w', h1, h2, h3, h4, h5, h6, rfl, rfl⟩, h7, h8⟩
    · exact ⟨R, u, u', v, v', w, w', h1, h2, h3, h4, h5, h6, .inl ⟨h7, h8⟩⟩
    · exact ⟨R, u, u', v, v', w, w', h1, h2, h3, h4, h5, h6, .inr ⟨h7, h8⟩⟩

theorem IsTriangleLoopSwap.symm {G H : LoopyMultigraph α} (h : IsTriangleLoopSwap f G H) :
    IsTriangleLoopSwap f H G := by
  obtain ⟨R, Q, Q', h, h1, h2⟩ := isTriangleLoopSwap_iff.1 h
  exact isTriangleLoopSwap_iff.2 ⟨R, Q', Q, h.symm, h2, h1⟩

theorem IsLoopsTriangle.isDiag_left {Q Q' : LoopyMultigraph α} (h : IsLoopsTriangle f Q Q') :
    ∀ e ∈ Q, (e.map f).IsDiag := by
  obtain ⟨u, u', v, v', w, w', h1, h2, h3, -, -, -, rfl, rfl⟩ := h
  simp [h1, h2, h3]

theorem IsLoopsTriangle.isDiag_right {Q Q' : LoopyMultigraph α} (h : IsLoopsTriangle f Q Q') :
    ∀ e ∈ Q', ¬ (e.map f).IsDiag := by
  obtain ⟨u, u', v, v', w, w', h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := h
  simp [← h1, ← h2, ← h3, h4, h5, h6]

theorem IsLoopsTriangle.card_left {Q Q' : LoopyMultigraph α} (h : IsLoopsTriangle f Q Q') :
    Q.card = 3 := by
  obtain ⟨u, u', v, v', w, w', -, -, -, -, -, -, rfl, rfl⟩ := h; rfl

theorem IsLoopsTriangle.card_right {Q Q' : LoopyMultigraph α} (h : IsLoopsTriangle f Q Q') :
    Q'.card = 3 := by
  obtain ⟨u, u', v, v', w, w', -, -, -, -, -, -, rfl, rfl⟩ := h; rfl

theorem IsTriangleLoopSwap.card_eq {G H : LoopyMultigraph α} (h : IsTriangleLoopSwap f G H) :
    H.card = G.card := by
  obtain ⟨R, Q, Q', h1 | h1, rfl, rfl⟩ := isTriangleLoopSwap_iff.1 h
  · rw [Multiset.card_add, Multiset.card_add, h1.card_left, h1.card_right]
  · rw [Multiset.card_add, Multiset.card_add, h1.card_left, h1.card_right]

variable [DecidableEq α]

theorem triple_eq_triple {β : Type*} {a b c x y z : β}
    (h : ({a, b, c} : Multiset β) = {x, y, z}) :
    (a = x ∧ b = y ∧ c = z) ∨ (a = x ∧ b = z ∧ c = y) ∨ (a = y ∧ b = x ∧ c = z) ∨
      (a = y ∧ b = z ∧ c = x) ∨ (a = z ∧ b = x ∧ c = y) ∨ (a = z ∧ b = y ∧ c = x) := by
  classical
  have ha : a ∈ ({x, y, z} : Multiset β) := h ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · have h1 : ({b, c} : Multiset β) = {y, z} := (Multiset.cons_inj_right _).1 h
    rcases pair_eq_pair_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rw [show ({x, a, z} : Multiset β) = {a, x, z} from Multiset.cons_swap _ _ _] at h
    have h1 : ({b, c} : Multiset β) = {x, z} := (Multiset.cons_inj_right _).1 h
    rcases pair_eq_pair_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rw [show ({x, y, a} : Multiset β) = {a, x, y} by
      rw [Multiset.pair_comm y a]; exact Multiset.cons_swap _ _ _] at h
    have h1 : ({b, c} : Multiset β) = {x, y} := (Multiset.cons_inj_right _).1 h
    rcases pair_eq_pair_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

omit [DecidableEq α] in
/-- The self-loops of a triangle-loop swap, from the ends of the triangle: each of them joins the
two ends at one vertex. -/
theorem IsLoopsTriangle.mem_left_iff [DecidableEq V] {Q Q' : LoopyMultigraph α}
    (h : IsLoopsTriangle f Q Q') (e : Sym2 α) :
    e ∈ Q ↔ ∃ c ∈ (Q'.bind Sym2.toMultiset).map f,
      e.toMultiset = (Q'.bind Sym2.toMultiset).filter fun i => f i = c := by
  obtain ⟨u, u', v, v', w, w', h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := h
  have hb : ({s(u', v), s(v', w), s(w', u)} : LoopyMultigraph α).bind Sym2.toMultiset =
      {u', v, v', w, w', u} := rfl
  have ht : ∀ a b : α, e.toMultiset = {a, b} ↔ e = s(a, b) := fun a b => by
    induction e with
    | h c d =>
      rw [show (s(c, d) : Sym2 α).toMultiset = {c, d} from rfl, pair_eq_pair_iff, Sym2.eq_iff]
  have e1 : ({u', v, v', w, w', u} : Multiset α).filter (fun i => f i = f u) = {u', u} := by
    simp [Multiset.filter_singleton, ← h1, ← h2, ← h3, h4.symm, h6]
  have e2 : ({u', v, v', w, w', u} : Multiset α).filter (fun i => f i = f v) = {v, v'} := by
    simp [Multiset.filter_singleton, ← h1, ← h2, ← h3, h4, h5.symm]
  have e3 : ({u', v, v', w, w', u} : Multiset α).filter (fun i => f i = f w) = {w, w'} := by
    simp [Multiset.filter_singleton, ← h1, ← h2, ← h3, h5, h6.symm]
  rw [hb]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.mem_cons,
    Multiset.mem_singleton, ← h1, ← h2, ← h3]
  simp only [Multiset.insert_eq_cons] at e1 e2 e3
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨f u, by simp, by rw [e1]; exact (ht _ _).2 Sym2.eq_swap⟩
    · exact ⟨f v, by simp, by rw [e2]; exact (ht _ _).2 rfl⟩
    · exact ⟨f w, by simp, by rw [e3]; exact (ht _ _).2 rfl⟩
  · rintro ⟨c, hc, he⟩
    have : c = f u ∨ c = f v ∨ c = f w := by tauto
    rcases this with rfl | rfl | rfl
    · rw [e1] at he
      exact .inl (((ht _ _).1 he).trans Sym2.eq_swap)
    · rw [e2] at he
      exact .inr (.inl ((ht _ _).1 he))
    · rw [e3] at he
      exact .inr (.inr ((ht _ _).1 he))

omit [DecidableEq α] in
theorem IsLoopsTriangle.nodup_left {Q Q' : LoopyMultigraph α} (h : IsLoopsTriangle f Q Q') :
    Q.Nodup := by
  obtain ⟨u, u', v, v', w, w', h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := h
  have key : ∀ {a a' b b' : α}, f a = f a' → f a ≠ f b → s(b, b') ≠ s(a, a') := by
    intro a a' b b' ha hab he
    rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hab rfl, hab ha]
  simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
    Multiset.mem_singleton, Multiset.nodup_singleton, not_or, and_true]
  exact ⟨⟨(key h1 h4).symm, key h3 h6⟩, (key h2 h5).symm⟩

omit [DecidableEq α] in
/-- A triangle determines the three self-loops. -/
theorem IsLoopsTriangle.left_unique {P Q Q' : LoopyMultigraph α} (h : IsLoopsTriangle f Q Q')
    (h' : IsLoopsTriangle f P Q') : P = Q := by
  classical
  exact (Multiset.Nodup.ext h'.nodup_left h.nodup_left).2 fun e =>
    (h'.mem_left_iff e).trans (h.mem_left_iff e).symm

/-- Three self-loops determine the triangle up to the order of the two ends of each of them. -/
theorem IsLoopsTriangle.right_mem {e₁ e₂ e₃ : Sym2 α} {Q' : LoopyMultigraph α}
    (h : IsLoopsTriangle f {e₁, e₂, e₃} Q') :
    Q' ∈ ((orientations e₁).toFinset ×ˢ (orientations e₂).toFinset ×ˢ
      (orientations e₃).toFinset).image fun p =>
        ({s(p.1.2, p.2.1.1), s(p.2.1.2, p.2.2.1), s(p.2.2.2, p.1.1)} : LoopyMultigraph α) := by
  obtain ⟨u, u', v, v', w, w', -, -, -, -, -, -, hQ, rfl⟩ := h
  have hmem : ∀ (p q r : α × α) (Q : LoopyMultigraph α), e₁ = s(p.1, p.2) → e₂ = s(q.1, q.2) →
      e₃ = s(r.1, r.2) → ({s(p.2, q.1), s(q.2, r.1), s(r.2, p.1)} : LoopyMultigraph α) = Q →
      Q ∈ ((orientations e₁).toFinset ×ˢ (orientations e₂).toFinset ×ˢ
          (orientations e₃).toFinset).image fun p =>
          ({s(p.1.2, p.2.1.1), s(p.2.1.2, p.2.2.1), s(p.2.2.2, p.1.1)} : LoopyMultigraph α) :=
    fun p q r Q hp hq hr hQ => mem_image.2 ⟨(p, q, r), by
      simp only [mem_product, Multiset.mem_toFinset, mem_orientations]
      exact ⟨hp.symm, hq.symm, hr.symm⟩, hQ⟩
  have h132 : ∀ a b c : Sym2 α, ({a, c, b} : LoopyMultigraph α) = {a, b, c} := fun a b c =>
    congrArg (a ::ₘ ·) (Multiset.pair_comm c b)
  have h213 : ∀ a b c : Sym2 α, ({b, a, c} : LoopyMultigraph α) = {a, b, c} := fun a b c =>
    Multiset.cons_swap _ _ _
  have h231 : ∀ a b c : Sym2 α, ({b, c, a} : LoopyMultigraph α) = {a, b, c} := fun a b c =>
    (h132 b a c).trans (h213 a b c)
  have h312 : ∀ a b c : Sym2 α, ({c, a, b} : LoopyMultigraph α) = {a, b, c} := fun a b c =>
    (h213 a c b).trans (h132 a b c)
  have h321 : ∀ a b c : Sym2 α, ({c, b, a} : LoopyMultigraph α) = {a, b, c} := fun a b c =>
    (h213 b c a).trans (h231 a b c)
  rcases triple_eq_triple hQ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact hmem (u, u') (v, v') (w, w') _ h1 h2 h3 rfl
  · refine hmem (u', u) (w', w) (v', v) _ (h1.trans Sym2.eq_swap) (h2.trans Sym2.eq_swap)
      (h3.trans Sym2.eq_swap) ?_
    simp only [Sym2.eq_swap (a := u) (b := w'), Sym2.eq_swap (a := w) (b := v'),
      Sym2.eq_swap (a := v) (b := u'), h321]
  · refine hmem (v', v) (u', u) (w', w) _ (h1.trans Sym2.eq_swap) (h2.trans Sym2.eq_swap)
      (h3.trans Sym2.eq_swap) ?_
    simp only [Sym2.eq_swap (a := u) (b := w'), Sym2.eq_swap (a := w) (b := v'),
      Sym2.eq_swap (a := v) (b := u')]
    exact h132 _ _ _
  · exact hmem (v, v') (w, w') (u, u') _ h1 h2 h3 (h231 _ _ _)
  · exact hmem (w, w') (u, u') (v, v') _ h1 h2 h3 (h312 _ _ _)
  · refine hmem (w', w) (v', v) (u', u) _ (h1.trans Sym2.eq_swap) (h2.trans Sym2.eq_swap)
      (h3.trans Sym2.eq_swap) ?_
    simp only [Sym2.eq_swap (a := u) (b := w'), Sym2.eq_swap (a := w) (b := v'),
      Sym2.eq_swap (a := v) (b := u')]
    exact h213 _ _ _

/-- The triangle-loop swaps that remove the same three edges `Q` lead to at most `m³` graphs, when
each self-loop has at most `m` orientations. -/
theorem exists_card_le_of_isLoopsTriangle {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ e : Sym2 α, (e.map f).IsDiag → #(orientations e).toFinset ≤ m) (Q : LoopyMultigraph α) :
    ∃ A : Finset (LoopyMultigraph α), #A ≤ m ^ 3 ∧
      ∀ Q', IsLoopsTriangle f Q Q' ∨ IsLoopsTriangle f Q' Q → Q' ∈ A := by
  classical
  by_cases hQ : ∃ P, IsLoopsTriangle f P Q
  · obtain ⟨P, hP⟩ := hQ
    refine ⟨{P}, by rw [card_singleton]; exact Nat.one_le_pow _ _ hm, fun Q' hQ' => ?_⟩
    rcases hQ' with hQ' | hQ'
    · obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [hP.card_right]; norm_num)
      exact absurd (hQ'.isDiag_left e he) (hP.isDiag_right e he)
    · exact mem_singleton.2 (hP.left_unique hQ')
  · by_cases hQ1 : ∃ P, IsLoopsTriangle f Q P
    · obtain ⟨P, hP⟩ := hQ1
      have hd := hP.isDiag_left
      obtain ⟨u, u', v, v', w, w', -, -, -, -, -, -, rfl, -⟩ := hP
      refine ⟨_, ?_, fun Q' hQ' => (hQ'.resolve_right fun h' => hQ ⟨_, h'⟩).right_mem⟩
      refine card_image_le.trans ?_
      rw [card_product, card_product, pow_three]
      exact Nat.mul_le_mul (h _ (hd _ (by simp)))
        (Nat.mul_le_mul (h _ (hd _ (by simp))) (h _ (hd _ (by simp))))
    · exact ⟨∅, by simp, fun Q' hQ' => (hQ'.elim (fun h' => hQ1 ⟨_, h'⟩) fun h' => hQ ⟨_, h'⟩).elim⟩

/-- A triangle-loop swap removes a set of three edges, and adds others. -/
theorem IsTriangleLoopSwap.exists_le {G H : LoopyMultigraph α} (h : IsTriangleLoopSwap f G H) :
    ∃ Q ∈ Multiset.powersetCard 3 G, ∃ Q', (IsLoopsTriangle f Q Q' ∨ IsLoopsTriangle f Q' Q) ∧
      H = G - Q + Q' := by
  obtain ⟨R, Q, Q', h1, rfl, rfl⟩ := isTriangleLoopSwap_iff.1 h
  refine ⟨Q, Multiset.mem_powersetCard.2 ⟨Multiset.le_add_left _ _, ?_⟩, Q', h1, ?_⟩
  · rcases h1 with h1 | h1
    exacts [h1.card_left, h1.card_right]
  · rw [Multiset.add_sub_cancel_right]

omit [DecidableEq α] in
theorem not_isTriangleLoopSwap_self (G : LoopyMultigraph α) : ¬ IsTriangleLoopSwap f G G := by
  intro h
  obtain ⟨R, Q, Q', h, h1, h2⟩ := isTriangleLoopSwap_iff.1 h
  have h3 : Q = Q' := Multiset.add_right_inj.1 (h1.symm.trans h2)
  subst h3
  have h4 : IsLoopsTriangle f Q Q := h.elim id id
  obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [h4.card_left]; norm_num)
  exact h4.isDiag_right e he (h4.isDiag_left e he)

open Classical in
/-- The number of the graphs that triangle-loop swaps make of `G`. -/
theorem card_isTriangleLoopSwap_le {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ e : Sym2 α, (e.map f).IsDiag → #(orientations e).toFinset ≤ m)
    {T : Finset (LoopyMultigraph α)} (G : LoopyMultigraph α) :
    #{H : T | IsTriangleLoopSwap f G H.1} ≤ m ^ 3 * G.card.choose 3 := by
  choose A hA hA' using exists_card_le_of_isLoopsTriangle (f := f) hm h
  have h1 : (univ.filter fun H : T => IsTriangleLoopSwap f G H.1).map
      (Function.Embedding.subtype _) ⊆
      (Multiset.powersetCard 3 G).toFinset.biUnion fun Q => (A Q).image fun Q' => G - Q + Q' := by
    intro H hH
    obtain ⟨⟨H, hT⟩, hH', rfl⟩ := mem_map.1 hH
    have h2 : IsTriangleLoopSwap f G H := (mem_filter.1 hH').2
    obtain ⟨Q, hQ, Q', h2, h3⟩ := h2.exists_le
    exact mem_biUnion.2 ⟨Q, Multiset.mem_toFinset.2 hQ, mem_image.2 ⟨Q', hA' _ _ h2, h3.symm⟩⟩
  rw [← card_map (Function.Embedding.subtype _)]
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ (m ^ 3) fun Q _ =>
    card_image_le.trans (hA Q)).trans ?_)
  rw [mul_comm]
  refine Nat.mul_le_mul_left _ ((Multiset.toFinset_card_le _).trans ?_)
  rw [Multiset.card_powersetCard]

/-- The chain that makes triangle-loop swaps has a doubly stochastic transition matrix, when each
self-loop has at most `m` orientations and three self-loops have `m³` ways to become a triangle. -/
theorem triangleLoopChain_mem_doublyStochastic {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ e : Sym2 α, (e.map f).IsDiag → #(orientations e).toFinset ≤ m)
    (T : Finset (LoopyMultigraph α)) :
    triangleLoopChain f (m ^ 3) T ∈ doublyStochastic ℝ T := by
  classical
  have hs : ∀ G G' : T,
      triangleLoopChain f (m ^ 3) T G G' = triangleLoopChain f (m ^ 3) T G' G := by
    intro G G'
    by_cases hne : G = G'
    · rw [hne]
    rw [triangleLoopChain, triangleLoopChain, ite_eq_right hne, ite_eq_right (Ne.symm hne)]
    by_cases hG : IsTriangleLoopSwap f G.1 G'.1
    · rw [ite_eq_left hG, ite_eq_left hG.symm, hG.card_eq]
    · rw [ite_eq_right hG, ite_eq_right fun h' => hG h'.symm]
  have hrow : ∀ G : T, ∑ G', triangleLoopChain f (m ^ 3) T G G' = 1 := by
    intro G
    have h1 : ∀ G' : T, triangleLoopChain f (m ^ 3) T G G' =
        (if G = G' then 1 - #{H : T | IsTriangleLoopSwap f G.1 H.1} /
          (((m ^ 3 : ℕ) : ℝ) * (G.1.card.choose 3)) else 0) +
        if IsTriangleLoopSwap f G.1 G'.1 then
          1 / (((m ^ 3 : ℕ) : ℝ) * (G.1.card.choose 3)) else 0 := by
      intro G'
      rw [triangleLoopChain]
      by_cases hne : G = G'
      · subst hne
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (not_isTriangleLoopSwap_self _),
          add_zero]
      · rw [ite_eq_right hne, ite_eq_right hne, zero_add]
    simp only [h1]
    rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ _), ← sum_filter, sum_const,
      nsmul_eq_mul, mul_one_div, sub_add_cancel]
  refine mem_doublyStochastic_iff_sum.2 ⟨fun G G' => ?_, hrow, fun G => ?_⟩
  · rw [triangleLoopChain]
    split_ifs
    · refine sub_nonneg.2 (div_le_one_of_le₀ ?_ (by positivity))
      exact_mod_cast card_isTriangleLoopSwap_le hm h G.1
    · positivity
    · exact le_rfl
  · rw [← hrow G]
    exact sum_congr rfl fun G' _ => hs G' G

end Fosdick2018
