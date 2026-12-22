module

public import Fosdick2018.Graph.Paths

/-! # The double edge swaps that create self-loops, counted

A swap `(u,v), (x,y) ⇝ (u,x), (v,y)` of a graph without self-loops creates a self-loop when `u = x`
or `v = y`. Among the choices of a swap, those with `u = x` are counted by the pairs of edge ends at
one vertex, and those with `u = x` and `v = y` by the pairs of parallel edges. -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {α : Type*} [DecidableEq α]

theorem card_filter_swapQuads_eq_sum (G : LoopyMultigraph α) (P : α × α → α × α → Prop)
    [∀ p q, Decidable (P p q)] :
    ((swapQuads G).filter fun r => P r.1 r.2).card =
      (G.map fun e₁ => ((orientations e₁).map fun p => ((G.erase e₁).map fun e₂ =>
        ((orientations e₂).filter fun q => P p q).card).sum).sum).sum := by
  have h : ∀ e₁ e₂ : Sym2 α, ((orientations e₁ ×ˢ orientations e₂).filter fun r => P r.1 r.2).card =
      ((orientations e₁).map fun p => ((orientations e₂).filter fun q => P p q).card).sum := by
    intro e₁ e₂
    rw [show orientations e₁ ×ˢ orientations e₂ = (orientations e₁).bind fun p =>
      (orientations e₂).map fun q => (p, q) from rfl, Multiset.filter_bind, Multiset.card_bind]
    refine congrArg _ (Multiset.map_congr rfl fun p _ => ?_)
    rw [Function.comp_apply, Multiset.filter_map, Multiset.card_map]
    rfl
  rw [swapQuads, Multiset.filter_bind, Multiset.card_bind]
  refine congrArg _ (Multiset.map_congr rfl fun e₁ _ => ?_)
  rw [Function.comp_apply, Multiset.filter_bind, Multiset.card_bind, Multiset.sum_map_sum_map]
  refine congrArg _ (Multiset.map_congr rfl fun e₂ _ => ?_)
  rw [Function.comp_apply, h]

/-- The sum over the edges of a function of their ends, by the degrees. -/
theorem sum_map_orientations [Fintype α] (G : LoopyMultigraph α) (f : α → ℕ) :
    (G.map fun e => ((orientations e).map fun p => f p.1).sum).sum = ∑ i, degree G i * f i := by
  induction G using Multiset.induction_on with
  | empty => simp
  | cons e G ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    simp only [degree_cons, add_mul, sum_add_distrib]
    congr 1
    induction e with
    | h a b =>
      simp only [count_toMultiset_mk, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul]
      simp

theorem card_filter_fst (G : LoopyMultigraph α) (hG : ∀ e ∈ G, ¬ e.IsDiag) [Fintype α] :
    ((swapQuads G).filter fun r => r.1.1 = r.2.1).card = ∑ i, degree G i * (degree G i - 1) := by
  rw [card_filter_swapQuads_eq_sum G fun p q => p.1 = q.1, ← sum_map_orientations]
  refine congrArg _ (Multiset.map_congr rfl fun e he => ?_)
  refine congrArg _ (Multiset.map_congr rfl fun p hp => ?_)
  have h1 : ∀ e₂ : Sym2 α, ((orientations e₂).filter fun q => p.1 = q.1).card =
      e₂.toMultiset.count p.1 := by
    intro e₂
    induction e₂ with
    | h a b =>
      rw [orientations_mk, count_toMultiset_mk, ← Multiset.countP_eq_card_filter,
        Multiset.insert_eq_cons, Multiset.countP_cons, ← Multiset.cons_zero, Multiset.countP_cons,
        Multiset.countP_zero, zero_add, add_comm]
  simp only [h1]
  have h2 : e.toMultiset.count p.1 = 1 := by
    rw [mem_orientations] at hp
    subst hp
    have : p.1 ≠ p.2 := fun h => hG _ he (Sym2.mk_isDiag_iff.2 h)
    rw [count_toMultiset_mk]
    simp [this]
  have h3 := degree_cons e (G.erase e) p.1
  rw [Multiset.cons_erase he, h2] at h3
  rw [h3, Nat.add_sub_cancel_left]
  rfl

theorem card_filter_fst_and_snd (G : LoopyMultigraph α) (hG : ∀ e ∈ G, ¬ e.IsDiag) :
    ((swapQuads G).filter fun r => r.1.1 = r.2.1 ∧ r.1.2 = r.2.2).card =
      4 * ∑ e ∈ G.toFinset, (G.count e).choose 2 := by
  rw [card_filter_swapQuads_eq_sum G fun p q => p.1 = q.1 ∧ p.2 = q.2]
  have h1 : ∀ e₁ ∈ G, ((orientations e₁).map fun p => ((G.erase e₁).map fun e₂ =>
      ((orientations e₂).filter fun q => p.1 = q.1 ∧ p.2 = q.2).card).sum).sum =
      2 * (G.count e₁ - 1) := by
    intro e₁ he₁
    have h2 : ∀ p ∈ orientations e₁, ((G.erase e₁).map fun e₂ =>
        ((orientations e₂).filter fun q => p.1 = q.1 ∧ p.2 = q.2).card).sum = G.count e₁ - 1 := by
      intro p hp
      rw [← Multiset.count_erase_self, ← mem_orientations.1 hp]
      have hd : ∀ e ∈ G.erase s(p.1, p.2), ¬ e.IsDiag := fun e he =>
        hG e (Multiset.mem_of_mem_erase he)
      generalize G.erase s(p.1, p.2) = G' at hd
      induction G' using Multiset.induction_on with
      | empty => simp
      | cons e₂ G' ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, ih fun e he => hd e (Multiset.mem_cons_of_mem he),
          Multiset.count_cons, add_comm]
        congr 1
        have hd' := hd e₂ (Multiset.mem_cons_self _ _)
        induction e₂ with
        | h a b =>
          have hab : a ≠ b := fun h => hd' (Sym2.mk_isDiag_iff.2 h)
          rw [orientations_mk, ← Multiset.countP_eq_card_filter, Multiset.insert_eq_cons,
            Multiset.countP_cons, ← Multiset.cons_zero, Multiset.countP_cons, Multiset.countP_zero]
          simp only [Sym2.eq_iff]
          by_cases h1 : p.1 = a ∧ p.2 = b
          · obtain ⟨h1, h2⟩ := h1
            simp [h1, h2, hab]
          · simp [h1]
    rw [Multiset.map_congr rfl h2]
    simp [two_mul]
  rw [Multiset.map_congr rfl h1, Finset.sum_multiset_map_count, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have h4 : 2 * (G.count e).choose 2 = G.count e * (G.count e - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
  rw [smul_eq_mul, mul_left_comm, ← h4]
  ring

/-- The choices of a swap of a graph without self-loops that creates a self-loop. -/
theorem card_filter_loop [Fintype α] (G : LoopyMultigraph α) (hG : ∀ e ∈ G, ¬ e.IsDiag) :
    ((swapQuads G).filter fun r => r.1.1 = r.2.1 ∨ r.1.2 = r.2.2).card +
        4 * ∑ e ∈ G.toFinset, (G.count e).choose 2 = 4 * ∑ i, (degree G i).choose 2 := by
  have h1 := congrArg Multiset.card (Multiset.filter_add_filter (fun r => r.1.1 = r.2.1)
    (fun r => r.1.2 = r.2.2) (swapQuads G))
  rw [Multiset.card_add, Multiset.card_add, card_filter_fst_and_snd G hG,
    card_filter_fst G hG] at h1
  have h2 : ((swapQuads G).filter fun r => r.1.2 = r.2.2).card =
      ∑ i, degree G i * (degree G i - 1) := by
    rw [← card_filter_fst G hG, card_filter_swapQuads_eq_sum G fun p q => p.2 = q.2,
      card_filter_swapQuads_eq_sum G fun p q => p.1 = q.1]
    have h3 : ∀ e₂ : Sym2 α, ∀ a, ((orientations e₂).filter fun q => a = q.2).card =
        ((orientations e₂).filter fun q => a = q.1).card := by
      intro e₂ a
      induction e₂ with
      | h c d =>
        simp only [orientations_mk, ← Multiset.countP_eq_card_filter, Multiset.insert_eq_cons,
          Multiset.countP_cons, ← Multiset.cons_zero, Multiset.countP_zero]
        omega
    refine congrArg _ (Multiset.map_congr rfl fun e _ => ?_)
    simp only [h3]
    induction e with
    | h a b => simp [add_comm]
  rw [h2] at h1
  have h4 : ∀ i, 2 * (degree G i).choose 2 = degree G i * (degree G i - 1) := fun i => by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
  have h5 : 2 * ∑ i, (degree G i).choose 2 = ∑ i, degree G i * (degree G i - 1) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => h4 i
  omega

end Fosdick2018
