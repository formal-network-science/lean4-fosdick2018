module

public import Fosdick2018.Section2.GraphOfGraphs

/-! # The transition probabilities of double edge swap MCMC

The three algorithms of the paper choose two edges and one of their two swaps at random, and differ
in the probability with which they make the swap. The probability of a transition is the acceptance
probability times the number of swaps that make it, divided by the number `M (M - 1)` of all the
swaps. -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {α : Type*} [DecidableEq α]

/-- An acceptance probability that depends only on the edges removed and added. -/
structure IsSwapFunction (accept : LoopyMultigraph α → α → α → α → α → ℝ) : Prop where
  flip : ∀ G u v x y, accept G v u y x = accept G u v x y
  exchange : ∀ G u v x y, accept G x y u v = accept G u v x y

/-- What a choice of a swap contributes to the probability of the transition from `G` to `G'`. -/
noncomputable def swapStep (T : Finset (LoopyMultigraph α))
    (accept : LoopyMultigraph α → α → α → α → α → ℝ) (G G' : T) (r : (α × α) × (α × α)) : ℝ :=
  if swap G.1 r.1.1 r.1.2 r.2.1 r.2.2 ∈ T then
    accept G r.1.1 r.1.2 r.2.1 r.2.2 *
        (if swap G.1 r.1.1 r.1.2 r.2.1 r.2.2 = G' then 1 else 0) +
      (1 - accept G r.1.1 r.1.2 r.2.1 r.2.2) * if G = G' then 1 else 0
  else if G = G' then 1 else 0

theorem swapChain_eq_sum {T : Finset (LoopyMultigraph α)}
    {accept : LoopyMultigraph α → α → α → α → α → ℝ} {G G' : T} (h : 2 ≤ G.1.card) :
    swapChain T accept G G' =
      ((swapQuads G.1).map (swapStep T accept G G')).sum / (4 * (G.1.card * (G.1.card - 1))) := by
  rw [swapChain, ite_eq_right (by omega : ¬ G.1.card < 2)]
  exact mean_eq_sum_swapQuads h fun p q => swapStep T accept G G' (p, q)

theorem swapChain_of_card_lt {T : Finset (LoopyMultigraph α)}
    {accept : LoopyMultigraph α → α → α → α → α → ℝ} {G G' : T} (h : G.1.card < 2) :
    swapChain T accept G G' = if G = G' then 1 else 0 := by
  rw [swapChain, ite_eq_left h]

omit [DecidableEq α] in
theorem sum_map_ite_const {β : Type*} (s : Multiset β) (p : β → Prop) [DecidablePred p] (a : ℝ) :
    (s.map fun r => if p r then a else 0).sum = (s.filter p).card * a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    by_cases h : p b
    · rw [ite_eq_left h, Multiset.filter_cons_of_pos _ h, Multiset.card_cons]; push_cast; ring
    · rw [ite_eq_right h, Multiset.filter_cons_of_neg _ h, zero_add]

omit [DecidableEq α] in
theorem sum_sum_map {ι β : Type*} (t : Finset ι) (s : Multiset β) (f : ι → β → ℝ) :
    ∑ i ∈ t, (s.map (f i)).sum = (s.map fun r => ∑ i ∈ t, f i r).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih => simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]

/-- The transition probability between two distinct graphs. -/
theorem swapChain_apply_of_ne {T : Finset (LoopyMultigraph α)}
    {accept : LoopyMultigraph α → α → α → α → α → ℝ} (ha : IsSwapFunction accept)
    {G G' : T} (hne : G ≠ G') {u v x y : α}
    (h : {s(u, v), s(x, y)} ≤ (G : LoopyMultigraph α))
    (h' : (G' : LoopyMultigraph α) = swap G u v x y) :
    swapChain T accept G G' =
      accept G u v x y * swapsTo G.1 u v x y / (G.1.card * (G.1.card - 1)) := by
  have hc : 2 ≤ G.1.card := by simpa using Multiset.card_le_card h
  have hG : swap G.1 u v x y ≠ G := fun h1 => hne (Subtype.ext (h'.trans h1).symm)
  rw [swapChain_eq_sum hc]
  have : ∀ r ∈ swapQuads G.1, swapStep T accept G G' r =
      if swap G.1 r.1.1 r.1.2 r.2.1 r.2.2 = swap G.1 u v x y then accept G u v x y else 0 := by
    intro r hr
    rw [swapStep, ite_eq_right hne, mul_zero, add_zero, ← h']
    by_cases heq : swap G.1 r.1.1 r.1.2 r.2.1 r.2.2 = (G' : LoopyMultigraph α)
    · rw [ite_eq_left (heq ▸ G'.2), ite_eq_left heq, ite_eq_left heq, mul_one]
      obtain ⟨h1, h2⟩ := (swap_eq_swap_iff h (mem_swapQuads.1 hr) hG).1 (heq.trans h')
      rcases quad_cases h1 h2 with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ |
        ⟨e1, e2, e3, e4⟩ <;> rw [e1, e2, e3, e4]
      · rw [ha.flip]
      · rw [ha.exchange]
      · rw [ha.flip, ha.exchange]
    · rw [ite_eq_right heq, ite_eq_right heq, mul_zero, ite_self]
  rw [Multiset.map_congr rfl this, sum_map_ite_const, card_filter_swapQuads h hG]
  push_cast
  rw [mul_assoc, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0), mul_comm (accept _ _ _ _ _)]

/-- There is no transition between two distinct graphs that no swap joins. -/
theorem swapChain_apply_eq_zero {T : Finset (LoopyMultigraph α)}
    {accept : LoopyMultigraph α → α → α → α → α → ℝ} {G G' : T} (hne : G ≠ G')
    (h : ¬ IsSwap (G : LoopyMultigraph α) G') : swapChain T accept G G' = 0 := by
  by_cases hc : 2 ≤ G.1.card
  · rw [swapChain_eq_sum hc, Multiset.map_congr rfl (g := fun _ => (0 : ℝ))]
    · simp
    · intro r hr
      have heq : swap G.1 r.1.1 r.1.2 r.2.1 r.2.2 ≠ (G' : LoopyMultigraph α) :=
        fun h1 => h ⟨_, _, _, _, mem_swapQuads.1 hr, h1.symm⟩
      rw [swapStep, ite_eq_right hne, ite_eq_right heq]
      simp
  · rw [swapChain_of_card_lt (by omega), ite_eq_right hne]

/-- The transition matrix of double edge swap MCMC is stochastic. -/
theorem swapChain_mem_rowStochastic {T : Finset (LoopyMultigraph α)}
    {accept : LoopyMultigraph α → α → α → α → α → ℝ}
    (h0 : ∀ G ∈ T, ∀ u v x y, {s(u, v), s(x, y)} ≤ G → 0 ≤ accept G u v x y)
    (h1 : ∀ G ∈ T, ∀ u v x y, {s(u, v), s(x, y)} ≤ G → accept G u v x y ≤ 1) :
    swapChain T accept ∈ Matrix.rowStochastic ℝ T := by
  have hstep : ∀ G G' : T, ∀ r ∈ swapQuads G.1, 0 ≤ swapStep T accept G G' r := by
    intro G G' r hr
    have h2 := h0 G G.2 _ _ _ _ (mem_swapQuads.1 hr)
    have h3 := sub_nonneg.2 (h1 G G.2 _ _ _ _ (mem_swapQuads.1 hr))
    rw [swapStep]
    split_ifs <;> simp [h2, h3]
  refine Matrix.mem_rowStochastic_iff_sum.2 ⟨fun G G' => ?_, fun G => ?_⟩
  · by_cases hc : 2 ≤ G.1.card
    · rw [swapChain_eq_sum hc]
      refine div_nonneg (Multiset.sum_nonneg ?_) ?_
      · intro a ha
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 ha
        exact hstep G G' r hr
      · have : (2 : ℝ) ≤ G.1.card := by exact_mod_cast hc
        exact mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
    · rw [swapChain_of_card_lt (by omega)]; split_ifs <;> norm_num
  · by_cases hc : 2 ≤ G.1.card
    · simp only [swapChain_eq_sum hc]
      rw [← Finset.sum_div, sum_sum_map, Multiset.map_congr rfl
        (g := fun _ => (1 : ℝ))]
      · have h2 : (2 : ℝ) ≤ G.1.card := by exact_mod_cast hc
        have h3 : ((swapQuads G.1).card : ℝ) = 4 * (G.1.card * (G.1.card - 1)) := by
          rw [card_swapQuads]
          push_cast [Nat.cast_sub (show 1 ≤ G.1.card by omega)]
          ring
        rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one, h3, div_self]
        have : (G.1.card : ℝ) - 1 ≠ 0 := by linarith
        positivity
      · intro r _
        simp only [swapStep]
        split_ifs with hT
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ G)]
          rw [Finset.sum_eq_single (⟨_, hT⟩ : T)]
          · simp
          · intro b _ hb
            exact ite_eq_right fun h => hb (Subtype.ext h.symm)
          · simp
        · simp
    · simp only [swapChain_of_card_lt (show G.1.card < 2 by omega)]
      simp

/-- When each transition between two distinct graphs has the probability of the reciprocal one, the
transition matrix is doubly stochastic. -/
theorem swapChain_mem_doublyStochastic {T : Finset (LoopyMultigraph α)}
    {accept : LoopyMultigraph α → α → α → α → α → ℝ} (ha : IsSwapFunction accept)
    (h0 : ∀ G ∈ T, ∀ u v x y, {s(u, v), s(x, y)} ≤ G → 0 ≤ accept G u v x y)
    (h1 : ∀ G ∈ T, ∀ u v x y, {s(u, v), s(x, y)} ≤ G → accept G u v x y ≤ 1)
    (hsymm : ∀ G ∈ T, ∀ u v x y, {s(u, v), s(x, y)} ≤ G → swap G u v x y ≠ G →
      accept (swap G u v x y) u x v y * swapsTo (swap G u v x y) u x v y =
        accept G u v x y * swapsTo G u v x y) :
    swapChain T accept ∈ doublyStochastic ℝ T := by
  have hrow := Matrix.mem_rowStochastic_iff_sum.1 (swapChain_mem_rowStochastic h0 h1)
  have hs : ∀ G G' : T, swapChain T accept G G' = swapChain T accept G' G := by
    intro G G'
    by_cases hne : G = G'
    · rw [hne]
    by_cases h : IsSwap (G : LoopyMultigraph α) G'
    · obtain ⟨u, v, x, y, hle, heq⟩ := h
      have hback := swap_swap hle
      have hG : swap G.1 u v x y ≠ G := fun h1 => hne (Subtype.ext (heq.trans h1).symm)
      rw [swapChain_apply_of_ne ha hne hle heq,
        swapChain_apply_of_ne ha (Ne.symm hne) (heq ▸ hback.1) (by rw [heq, hback.2]), heq,
        hsymm G G.2 u v x y hle hG, card_swap hle]
    · rw [swapChain_apply_eq_zero hne h,
        swapChain_apply_eq_zero (Ne.symm hne) fun h' => h h'.symm]
  refine mem_doublyStochastic_iff_sum.2 ⟨hrow.1, hrow.2, fun G => ?_⟩
  rw [← hrow.2 G]
  exact Finset.sum_congr rfl fun G' _ => hs G' G

/-- A transition that is possible when every swap within the space is made is also possible when the
swaps to other graphs are made with positive probabilities. -/
theorem swapChain_pos {T : Finset (LoopyMultigraph α)}
    {accept : LoopyMultigraph α → α → α → α → α → ℝ}
    (h0 : ∀ G ∈ T, ∀ u v x y, {s(u, v), s(x, y)} ≤ G → 0 ≤ accept G u v x y)
    (h1 : ∀ G ∈ T, ∀ u v x y, {s(u, v), s(x, y)} ≤ G → accept G u v x y ≤ 1)
    (hpos : ∀ G ∈ T, ∀ u v x y, {s(u, v), s(x, y)} ≤ G → swap G u v x y ≠ G →
      0 < accept G u v x y) {G G' : T} (h : 0 < algorithm1 T G G') :
    0 < swapChain T accept G G' := by
  rw [algorithm1] at h
  by_cases hc : 2 ≤ G.1.card
  · have h2 : (2 : ℝ) ≤ G.1.card := by exact_mod_cast hc
    have hM : (0 : ℝ) < 4 * (G.1.card * (G.1.card - 1)) :=
      mul_pos (by norm_num) (mul_pos (by linarith) (by linarith))
    rw [swapChain_eq_sum hc] at h ⊢
    refine div_pos ?_ hM
    have hstep : ∀ r ∈ swapQuads G.1, 0 ≤ swapStep T accept G G' r := by
      intro r hr
      have h3 := h0 G G.2 _ _ _ _ (mem_swapQuads.1 hr)
      have h4 := sub_nonneg.2 (h1 G G.2 _ _ _ _ (mem_swapQuads.1 hr))
      rw [swapStep]
      split_ifs <;> simp [h3, h4]
    obtain ⟨r, hr, hr0⟩ : ∃ r ∈ swapQuads G.1, 0 < swapStep T (fun _ _ _ _ _ => 1) G G' r := by
      by_contra hcon
      push Not at hcon
      refine absurd h (not_lt.2 (div_nonpos_of_nonpos_of_nonneg ?_ hM.le))
      refine (Multiset.sum_le_card_nsmul _ 0 fun a ha => ?_).trans_eq (smul_zero _)
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 ha
      exact hcon r hr
    refine lt_of_lt_of_le ?_ (Multiset.single_le_sum (fun a ha => ?_) _
      (Multiset.mem_map_of_mem _ hr))
    · have h3 := hpos G G.2 _ _ _ _ (mem_swapQuads.1 hr)
      rw [swapStep] at hr0 ⊢
      by_cases hT : swap G.1 r.1.1 r.1.2 r.2.1 r.2.2 ∈ T
      · rw [ite_eq_left hT] at hr0 ⊢
        by_cases heq : swap G.1 r.1.1 r.1.2 r.2.1 r.2.2 = (G' : LoopyMultigraph α)
        · by_cases hG : G = G'
          · rw [ite_eq_left heq, ite_eq_left hG]; linarith
          · rw [ite_eq_left heq, ite_eq_right hG, mul_one, mul_zero, add_zero]
            exact h3 fun h4 => hG (Subtype.ext (h4.symm.trans heq))
        · simp [heq] at hr0
      · rw [ite_eq_right hT] at hr0 ⊢
        exact hr0
    · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 ha
      exact hstep r hr
  · rw [swapChain_of_card_lt (by omega)] at h ⊢
    exact h

end Fosdick2018
