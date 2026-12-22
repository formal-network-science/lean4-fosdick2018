module

public import Fosdick2018.Graph.Basic

/-! # The double edge swaps of a graph, counted

`swapQuads G` lists the choices of a double edge swap of `G`: two distinct edges in order, each
written in one of its two ways. The swap depends only on the pair of edges and on which of its two
rewirings is made, so each swap appears four times. A swap that changes the graph `G` into `G'`
removes the edges `G - G'` and adds the edges `G' - G`; it is chosen `4 * swapsTo G u v x y`
times. -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {α : Type*}

@[simp] theorem orientations_mk (u v : α) : orientations s(u, v) = {(u, v), (v, u)} := rfl

@[simp] theorem card_orientations (e : Sym2 α) : (orientations e).card = 2 := by
  induction e with | h u v => simp

theorem mem_orientations {e : Sym2 α} {p : α × α} : p ∈ orientations e ↔ s(p.1, p.2) = e := by
  induction e with
  | h u v =>
    obtain ⟨a, b⟩ := p
    simp [Prod.ext_iff]

variable [DecidableEq α]

/-- The choices of a double edge swap of `G`: an ordered pair of distinct edges, each written in one
of its two ways. -/
def swapQuads (G : LoopyMultigraph α) : Multiset ((α × α) × (α × α)) :=
  G.bind fun e₁ => (G.erase e₁).bind fun e₂ => orientations e₁ ×ˢ orientations e₂

theorem pair_le_iff {G : LoopyMultigraph α} {a b : Sym2 α} :
    ({a, b} : Multiset (Sym2 α)) ≤ G ↔ a ∈ G ∧ b ∈ G.erase a := by
  constructor
  · intro h
    have ha : a ∈ G := Multiset.mem_of_le h (by simp)
    refine ⟨ha, ?_⟩
    have := Multiset.erase_le_erase a h
    rw [Multiset.insert_eq_cons, Multiset.erase_cons_head, Multiset.singleton_le] at this
    exact this
  · rintro ⟨ha, hb⟩
    rw [← Multiset.cons_erase ha, Multiset.insert_eq_cons]
    exact Multiset.cons_le_cons a (Multiset.singleton_le.2 hb)

theorem mem_swapQuads {G : LoopyMultigraph α} {r : (α × α) × (α × α)} :
    r ∈ swapQuads G ↔ {s(r.1.1, r.1.2), s(r.2.1, r.2.2)} ≤ G := by
  simp only [swapQuads, Multiset.mem_bind, Multiset.mem_product, mem_orientations, pair_le_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩; exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩; exact ⟨_, ha, _, hb, rfl, rfl⟩

theorem card_swapQuads (G : LoopyMultigraph α) :
    (swapQuads G).card = G.card * ((G.card - 1) * 4) := by
  have h : ∀ e₁ ∈ G, ((G.erase e₁).bind fun e₂ => orientations e₁ ×ˢ orientations e₂).card =
      (G.card - 1) * 4 := by
    intro e₁ he
    simp [Multiset.card_bind, Multiset.card_erase_of_mem he]
  have h' : G.map (Multiset.card ∘ fun e₁ =>
      (G.erase e₁).bind fun e₂ => orientations e₁ ×ˢ orientations e₂) =
      G.map fun _ => (G.card - 1) * 4 := Multiset.map_congr rfl h
  rw [swapQuads, Multiset.card_bind, h']
  simp

/-- The mean over the choices of two edges and of the ways to write them. -/
theorem mean_eq_sum_swapQuads {G : LoopyMultigraph α} (h : 2 ≤ G.card)
    (f : α × α → α × α → ℝ) :
    (mean G fun e₁ => mean (G.erase e₁) fun e₂ =>
      mean (orientations e₁) fun p => mean (orientations e₂) fun q => f p q) =
      ((swapQuads G).map fun r => f r.1 r.2).sum / (4 * (G.card * (G.card - 1))) := by
  have hc : ((G.card - 1 : ℕ) : ℝ) = G.card - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have h1 : ∀ e₁ ∈ G, (mean (G.erase e₁) fun e₂ =>
      mean (orientations e₁) fun p => mean (orientations e₂) fun q => f p q) =
      ((G.erase e₁).map fun e₂ =>
        ((orientations e₁ ×ˢ orientations e₂).map fun r => f r.1 r.2).sum).sum *
        (1 / (4 * (G.card - 1))) := by
    intro e₁ he
    rw [mean, Multiset.card_erase_of_mem he, Nat.pred_eq_sub_one, hc, div_eq_mul_one_div,
      ← Multiset.sum_map_mul_right,
      ← Multiset.sum_map_mul_right]
    congr 1
    refine Multiset.map_congr rfl fun e₂ _ => ?_
    rw [show orientations e₁ ×ˢ orientations e₂ = (orientations e₁).bind fun p =>
      (orientations e₂).map fun q => (p, q) from rfl, Multiset.map_bind, Multiset.sum_bind]
    simp only [mean, card_orientations, Multiset.map_map, Function.comp_def]
    rw [show (fun p => ((orientations e₂).map fun q => f p q).sum / ((2 : ℕ) : ℝ)) =
      fun p => ((orientations e₂).map fun q => f p q).sum * (1 / 2) by
        ext p; push_cast; ring, Multiset.sum_map_mul_right]
    push_cast
    field_simp
    ring
  rw [mean, Multiset.map_congr rfl h1, Multiset.sum_map_mul_right, swapQuads, Multiset.map_bind,
    Multiset.sum_bind]
  simp only [Multiset.map_bind, Multiset.sum_bind]
  have : (G.card : ℝ) ≠ 0 := by positivity
  have h2 : (G.card : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ G.card := by exact_mod_cast h
    linarith
  field_simp

/-! ### The edges that a swap removes and adds -/

omit [DecidableEq α] in
theorem pair_eq_pair_iff {β : Type*} {a b c d : β} :
    ({a, b} : Multiset β) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a ∈ ({c, d} : Multiset β) := h ▸ by simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact .inl ⟨rfl, by simpa [Multiset.insert_eq_cons] using h⟩
    · rw [Multiset.pair_comm c a] at h
      exact .inr ⟨rfl, by simpa [Multiset.insert_eq_cons] using h⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Multiset.pair_comm _ _

omit [DecidableEq α] in
/-- The four choices that make the same swap. -/
theorem quad_cases {u v x y u' v' x' y' : α}
    (h : ({s(u', v'), s(x', y')} : Multiset (Sym2 α)) = {s(u, v), s(x, y)})
    (h' : ({s(u', x'), s(v', y')} : Multiset (Sym2 α)) = {s(u, x), s(v, y)}) :
    (u' = u ∧ v' = v ∧ x' = x ∧ y' = y) ∨ (u' = v ∧ v' = u ∧ x' = y ∧ y' = x) ∨
      (u' = x ∧ v' = y ∧ x' = u ∧ y' = v) ∨ (u' = y ∧ v' = x ∧ x' = v ∧ y' = u) := by
  rw [pair_eq_pair_iff] at h h'
  simp only [Sym2.eq_iff] at h h'
  rcases h with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> grind

theorem swap_flip (G : LoopyMultigraph α) (u v x y : α) : swap G v u y x = swap G u v x y := by
  rw [swap, swap, Sym2.eq_swap (a := v), Sym2.eq_swap (a := y), Multiset.pair_comm s(v, y)]

theorem swap_exchange (G : LoopyMultigraph α) (u v x y : α) :
    swap G x y u v = swap G u v x y := by
  rw [swap, swap, Multiset.pair_comm s(x, y), Sym2.eq_swap (a := x) (b := u),
    Sym2.eq_swap (a := y) (b := v)]

omit [DecidableEq α] in
/-- A swap that adds an edge that it removes does not change the graph. -/
theorem pair_eq_of_mem {u v x y : α} {e : Sym2 α} (h : e ∈ ({s(u, v), s(x, y)} : Multiset (Sym2 α)))
    (h' : e ∈ ({s(u, x), s(v, y)} : Multiset (Sym2 α))) :
    ({s(u, x), s(v, y)} : Multiset (Sym2 α)) = {s(u, v), s(x, y)} := by
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h h'
  rw [pair_eq_pair_iff]
  simp only [Sym2.eq_iff]
  rcases h with rfl | rfl <;> rcases h' with h' | h' <;>
    simp only [Sym2.eq_iff] at h' <;> grind

theorem swap_eq_self_of_mem {G : LoopyMultigraph α} {u v x y : α} {e : Sym2 α}
    (hG : {s(u, v), s(x, y)} ≤ G)
    (h : e ∈ ({s(u, v), s(x, y)} : Multiset (Sym2 α)))
    (h' : e ∈ ({s(u, x), s(v, y)} : Multiset (Sym2 α))) : swap G u v x y = G := by
  rw [swap, pair_eq_of_mem h h', Multiset.sub_add_cancel hG]

/-- A swap that changes the graph `G` into `G'` removes the edges `G - G'` and adds the edges
`G' - G`. -/
theorem sub_swap {G : LoopyMultigraph α} {u v x y : α} (h : {s(u, v), s(x, y)} ≤ G)
    (hne : swap G u v x y ≠ G) :
    G - swap G u v x y = {s(u, v), s(x, y)} ∧ swap G u v x y - G = {s(u, x), s(v, y)} := by
  have hd : ∀ e, e ∈ ({s(u, v), s(x, y)} : Multiset (Sym2 α)) →
      e ∉ ({s(u, x), s(v, y)} : Multiset (Sym2 α)) :=
    fun e he he' => hne (swap_eq_self_of_mem h he he')
  constructor <;> ext e <;> have hle := Multiset.count_le_of_le e h <;>
    rw [swap, Multiset.count_sub, Multiset.count_add, Multiset.count_sub] <;>
    by_cases he : e ∈ ({s(u, v), s(x, y)} : Multiset (Sym2 α))
  · rw [Multiset.count_eq_zero_of_notMem (hd e he)]; omega
  · rw [Multiset.count_eq_zero_of_notMem he]; omega
  · rw [Multiset.count_eq_zero_of_notMem (hd e he)]; omega
  · rw [Multiset.count_eq_zero_of_notMem he]; omega

theorem swap_eq_swap_iff {G : LoopyMultigraph α} {u v x y u' v' x' y' : α}
    (h : {s(u, v), s(x, y)} ≤ G) (h' : {s(u', v'), s(x', y')} ≤ G) (hne : swap G u v x y ≠ G) :
    swap G u' v' x' y' = swap G u v x y ↔
      ({s(u', v'), s(x', y')} : Multiset (Sym2 α)) = {s(u, v), s(x, y)} ∧
        ({s(u', x'), s(v', y')} : Multiset (Sym2 α)) = {s(u, x), s(v, y)} := by
  constructor
  · intro heq
    have h1 := sub_swap h hne
    have h2 := sub_swap h' (heq ▸ hne)
    rw [heq] at h2
    exact ⟨h2.1.symm.trans h1.1, h2.2.symm.trans h1.2⟩
  · rintro ⟨h1, h2⟩
    rw [swap, h1, h2, swap]

/-! ### How often a swap is chosen -/

omit [DecidableEq α] in
/-- **Proof of Lemma 2.16** (`loop_pair_rewire`). The two swaps of a pair of edges result in the
same edges exactly when the pair contains a self-loop. -/
theorem pair_rewire_iff {u v x y : α} :
    ({s(u, y), s(v, x)} : Multiset (Sym2 α)) = {s(u, x), s(v, y)} ↔ u = v ∨ x = y := by
  rw [pair_eq_pair_iff]
  simp only [Sym2.eq_iff]
  grind

/-- Of the four ways to write two edges, two make a given swap, and all four when one of the edges
is a self-loop. -/
theorem card_filter_orientations (u v x y : α) {a b : Sym2 α}
    (h : ({a, b} : Multiset (Sym2 α)) = {s(u, v), s(x, y)}) :
    ((orientations a ×ˢ orientations b).filter fun r =>
      ({s(r.1.1, r.2.1), s(r.1.2, r.2.2)} : Multiset (Sym2 α)) = {s(u, x), s(v, y)}).card =
      if u = v ∨ x = y then 4 else 2 := by
  have key : ∀ {u v x y : α}, ((orientations s(u, v) ×ˢ orientations s(x, y)).filter fun r =>
      ({s(r.1.1, r.2.1), s(r.1.2, r.2.2)} : Multiset (Sym2 α)) = {s(u, x), s(v, y)}).card =
      if u = v ∨ x = y then 4 else 2 := by
    intro u v x y
    have h1 : ({s(v, x), s(u, y)} : Multiset (Sym2 α)) = {s(u, x), s(v, y)} ↔ u = v ∨ x = y := by
      rw [Multiset.pair_comm, pair_rewire_iff]
    have h2 : ({s(v, y), s(u, x)} : Multiset (Sym2 α)) = {s(u, x), s(v, y)} :=
      Multiset.pair_comm _ _
    have h3 : orientations s(u, v) ×ˢ orientations s(x, y) =
        ((u, v), (x, y)) ::ₘ ((u, v), (y, x)) ::ₘ ((v, u), (x, y)) ::ₘ ((v, u), (y, x)) ::ₘ 0 := rfl
    rw [h3, ← Multiset.countP_eq_card_filter]
    simp only [Multiset.countP_cons, Multiset.countP_zero, pair_rewire_iff, h1, h2]
    split_ifs <;> simp_all
  rcases pair_eq_pair_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key
  · rw [Sym2.eq_swap (a := u) (b := x), Sym2.eq_swap (a := v) (b := y), key]
    simp only [or_comm]

theorem sum_map_ite_eq {β : Type*} [DecidableEq β] (s : Multiset β) (a : β) (c : ℕ) :
    (s.map fun e => if e = a then c else 0).sum = s.count a * c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : b = a
    · subst h; simp; ring
    · simp [h, Ne.symm h]

/-- The number of ordered pairs of distinct edges of `G` that are the edges `a` and `b`. -/
theorem sum_ite_pair (G : Multiset (Sym2 α)) (a b : Sym2 α) (c : ℕ) :
    (G.map fun e₁ => ((G.erase e₁).map fun e₂ =>
      if ({e₁, e₂} : Multiset (Sym2 α)) = {a, b} then c else 0).sum).sum =
      (if a = b then G.count a * (G.count a - 1) else 2 * (G.count a * G.count b)) * c := by
  by_cases hab : a = b
  · subst hab
    have : ∀ e₁, ((G.erase e₁).map fun e₂ =>
        if ({e₁, e₂} : Multiset (Sym2 α)) = {a, a} then c else 0).sum =
        if e₁ = a then (G.count a - 1) * c else 0 := by
      intro e₁
      by_cases h : e₁ = a
      · subst h
        have : ∀ e₂, (({e₁, e₂} : Multiset (Sym2 α)) = {e₁, e₁}) ↔ e₂ = e₁ := by
          intro e₂; rw [pair_eq_pair_iff]; simp
        simp only [this, sum_map_ite_eq, ite_true, Multiset.count_erase_self]
      · have : ∀ e₂, ¬ (({e₁, e₂} : Multiset (Sym2 α)) = {a, a}) := by
          intro e₂; rw [pair_eq_pair_iff]; simp [h]
        simp only [this, h, ite_false, Multiset.map_const', Multiset.sum_replicate, smul_zero]
    simp only [this, sum_map_ite_eq, ite_true]
    ring
  · have : ∀ e₁, ((G.erase e₁).map fun e₂ =>
        if ({e₁, e₂} : Multiset (Sym2 α)) = {a, b} then c else 0).sum =
        (if e₁ = a then G.count b * c else 0) + if e₁ = b then G.count a * c else 0 := by
      intro e₁
      by_cases h : e₁ = a
      · subst h
        have : ∀ e₂, (({e₁, e₂} : Multiset (Sym2 α)) = {e₁, b}) ↔ e₂ = b := by
          intro e₂; rw [pair_eq_pair_iff]; simp [hab]
        simp only [this, sum_map_ite_eq, ite_true, Multiset.count_erase_of_ne (Ne.symm hab), hab,
          ite_false, add_zero]
      · by_cases h' : e₁ = b
        · subst h'
          have : ∀ e₂, (({e₁, e₂} : Multiset (Sym2 α)) = {a, e₁}) ↔ e₂ = a := by
            intro e₂; rw [pair_eq_pair_iff]; simp [h]
          simp only [this, sum_map_ite_eq, ite_true, Multiset.count_erase_of_ne hab, h,
            ite_false, zero_add]
        · have : ∀ e₂, ¬ (({e₁, e₂} : Multiset (Sym2 α)) = {a, b}) := by
            intro e₂; rw [pair_eq_pair_iff]; simp [h, h']
          simp only [this, h, h', ite_false, Multiset.map_const', Multiset.sum_replicate,
            smul_zero, add_zero]
    simp only [this, Multiset.sum_map_add, sum_map_ite_eq, ite_eq_right hab]
    ring

/-- The swap `(u,v), (x,y) ⇝ (u,x), (v,y)` is chosen `4 * swapsTo G u v x y` times. -/
theorem card_filter_swapQuads_rewire (G : LoopyMultigraph α) (u v x y : α) :
    ((swapQuads G).filter fun r =>
      ({s(r.1.1, r.1.2), s(r.2.1, r.2.2)} : Multiset (Sym2 α)) = {s(u, v), s(x, y)} ∧
        ({s(r.1.1, r.2.1), s(r.1.2, r.2.2)} : Multiset (Sym2 α)) = {s(u, x), s(v, y)}).card =
      4 * swapsTo G u v x y := by
  classical
  rw [swapQuads, Multiset.filter_bind, Multiset.card_bind]
  have hin : ∀ e₁ e₂ : Sym2 α, ((orientations e₁ ×ˢ orientations e₂).filter fun r =>
      ({s(r.1.1, r.1.2), s(r.2.1, r.2.2)} : Multiset (Sym2 α)) = {s(u, v), s(x, y)} ∧
        ({s(r.1.1, r.2.1), s(r.1.2, r.2.2)} : Multiset (Sym2 α)) = {s(u, x), s(v, y)}).card =
      if ({e₁, e₂} : Multiset (Sym2 α)) = {s(u, v), s(x, y)} then
        (if u = v ∨ x = y then 4 else 2) else 0 := by
    intro e₁ e₂
    have : ∀ r ∈ orientations e₁ ×ˢ orientations e₂,
        ({s(r.1.1, r.1.2), s(r.2.1, r.2.2)} : Multiset (Sym2 α)) = {e₁, e₂} := by
      intro r hr
      rw [Multiset.mem_product, mem_orientations, mem_orientations] at hr
      rw [hr.1, hr.2]
    split_ifs with h1 h2
    all_goals first
      | rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro r hr hc
        exact h1 ((this r hr).symm.trans hc.1)
      | rw [Multiset.filter_congr (q := fun r =>
          ({s(r.1.1, r.2.1), s(r.1.2, r.2.2)} : Multiset (Sym2 α)) = {s(u, x), s(v, y)})
          (fun r hr => and_iff_right ((this r hr).trans h1)), card_filter_orientations u v x y h1]
        simp [h2]
  simp only [Function.comp_def, Multiset.filter_bind, Multiset.card_bind, hin]
  rw [sum_ite_pair, swapsTo, weight, weight]
  by_cases hs : s(u, v) = s(x, y)
  · rw [ite_eq_left hs, ite_eq_left hs, Nat.choose_two_right]
    have := Nat.div_mul_cancel (Nat.even_mul_pred_self (G.count s(u, v))).two_dvd
    split_ifs <;> linarith
  · rw [ite_eq_right hs, ite_eq_right hs]
    split_ifs <;> ring

/-- A swap that changes the graph is chosen `4 * swapsTo G u v x y` times. -/
theorem card_filter_swapQuads {G : LoopyMultigraph α} {u v x y : α}
    (h : {s(u, v), s(x, y)} ≤ G) (hne : swap G u v x y ≠ G) :
    ((swapQuads G).filter fun r =>
      swap G r.1.1 r.1.2 r.2.1 r.2.2 = swap G u v x y).card = 4 * swapsTo G u v x y := by
  classical
  rw [← card_filter_swapQuads_rewire]
  exact congrArg _ (Multiset.filter_congr
    fun r hr => swap_eq_swap_iff h (mem_swapQuads.1 hr) hne)

/-! ### Swaps of stub-labeled graphs -/

section Stub

variable {V : Type*} [DecidableEq V] {k : V → ℕ}

/-- The choice of vertices that a choice of stubs becomes when the stub labels are ignored. -/
def unlabelQuad (r : (Stub k × Stub k) × (Stub k × Stub k)) : (V × V) × (V × V) :=
  ((r.1.1.1, r.1.2.1), (r.2.1.1, r.2.2.1))

/-- The choices of a swap of a stub-labeled graph become those of its vertex-labeled graph. -/
theorem map_swapQuads (E : LoopyMultigraph (Stub k)) :
    (swapQuads E).map unlabelQuad = swapQuads (unlabel E) := by
  have ho : ∀ e₁ e₂ : Sym2 (Stub k), (orientations e₁ ×ˢ orientations e₂).map unlabelQuad =
      orientations (e₁.map Sigma.fst) ×ˢ orientations (e₂.map Sigma.fst) := by
    intro e₁ e₂
    induction e₁ with | h a b => induction e₂ with | h c d => rfl
  rw [swapQuads, Multiset.map_bind, swapQuads, unlabel, Multiset.bind_map]
  refine Multiset.bind_congr fun e₁ he => ?_
  rw [Multiset.map_bind, ← Multiset.map_erase_of_mem _ _ he, Multiset.bind_map]
  exact Multiset.bind_congr fun e₂ _ => ho e₁ e₂

/-- Two edges of a graph in which each vertex has degree one have four different ends. -/
theorem ends_ne {α : Type*} [DecidableEq α] {E : LoopyMultigraph α} (hE : ∀ s, degree E s = 1)
    {a b c d : α} (h : {s(a, b), s(c, d)} ≤ E) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have h1 : ∀ s, degree ({s(a, b), s(c, d)} : LoopyMultigraph α) s ≤ 1 :=
    fun s => hE s ▸ degree_mono h s
  simp only [degree_pair, count_toMultiset_mk] at h1
  have ha := h1 a
  have hb := h1 b
  have hc := h1 c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;>
    simp only [ite_true] at ha hb hc <;> omega

theorem weight_eq_one {α : Type*} [DecidableEq α] {E : LoopyMultigraph α}
    (hE : ∀ s, degree E s = 1) {a b : α} (h : s(a, b) ∈ E) : weight E a b = 1 := by
  refine le_antisymm ?_ (Multiset.one_le_count_iff_mem.2 h)
  by_contra hlt
  have h2 : ({s(a, b), s(a, b)} : LoopyMultigraph α) ≤ E := by
    rw [show ({s(a, b), s(a, b)} : LoopyMultigraph α) = Multiset.replicate 2 s(a, b) from rfl,
      ← Multiset.le_count_iff_replicate_le]
    rw [weight] at hlt; omega
  exact (ends_ne hE h2).2.1 rfl

/-- Every swap of a graph in which each vertex has degree one changes the graph. -/
theorem swap_ne_self {α : Type*} [DecidableEq α] {E : LoopyMultigraph α}
    (hE : ∀ s, degree E s = 1) {a b c d : α} (h : {s(a, b), s(c, d)} ≤ E) :
    swap E a b c d ≠ E := by
  intro heq
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ends_ne hE h
  have : ({s(a, c), s(b, d)} : LoopyMultigraph α) = {s(a, b), s(c, d)} := by
    have := Multiset.sub_add_cancel h
    conv_rhs at this => rw [← heq, swap]
    exact (add_left_cancel this).symm
  rw [pair_eq_pair_iff] at this
  simp only [Sym2.eq_iff] at this
  grind

theorem not_isSwap_self {α : Type*} [DecidableEq α] {E : LoopyMultigraph α}
    (hE : ∀ s, degree E s = 1) : ¬ IsSwap E E := by
  rintro ⟨a, b, c, d, h, heq⟩
  exact swap_ne_self hE h heq.symm

theorem swapsTo_eq_one {α : Type*} [DecidableEq α] {E : LoopyMultigraph α}
    (hE : ∀ s, degree E s = 1) {a b c d : α} (h : {s(a, b), s(c, d)} ≤ E) :
    swapsTo E a b c d = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ends_ne hE h
  rw [swapsTo, weight_eq_one hE (Multiset.mem_of_le h (by simp)),
    weight_eq_one hE (Multiset.mem_of_le h (by simp)),
    ite_eq_right (by simp [h2, h3]), ite_eq_right (by simp [h1, h6])]

end Stub

theorem finite_isSwap {α : Type*} [DecidableEq α] (E : LoopyMultigraph α) :
    {F | IsSwap E F}.Finite := by
  refine (((swapQuads E).map fun r => swap E r.1.1 r.1.2 r.2.1 r.2.2).toFinset).finite_toSet.subset
    fun F hF => ?_
  obtain ⟨u, v, x, y, h, rfl⟩ := hF
  rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_map]
  exact ⟨((u, v), (x, y)), mem_swapQuads.2 h, rfl⟩

/-- The swaps of a graph with the property `p`, counted by the choices that make them. -/
theorem four_mul_ncard_isSwap {α : Type*} [DecidableEq α] {E : LoopyMultigraph α}
    (hE : ∀ s, degree E s = 1) (p : LoopyMultigraph α → Prop) [DecidablePred p] :
    4 * {F | IsSwap E F ∧ p F}.ncard =
      ((swapQuads E).filter fun r => p (swap E r.1.1 r.1.2 r.2.1 r.2.2)).card := by
  set f : (α × α) × (α × α) → LoopyMultigraph α := fun r => swap E r.1.1 r.1.2 r.2.1 r.2.2
  set T : Finset (LoopyMultigraph α) := (((swapQuads E).map f).filter p).toFinset
  have hT : {F | IsSwap E F ∧ p F} = T := by
    ext F
    simp only [Set.mem_ofPred_eq, T, Finset.mem_coe, Multiset.mem_toFinset,
      Multiset.mem_filter, Multiset.mem_map, mem_swapQuads, f]
    refine and_congr_left fun _ => ⟨?_, ?_⟩
    · rintro ⟨u, v, x, y, h, rfl⟩; exact ⟨((u, v), (x, y)), h, rfl⟩
    · rintro ⟨r, h, rfl⟩; exact ⟨_, _, _, _, h, rfl⟩
  have hc : ((swapQuads E).filter fun r => p (f r)).card =
      (((swapQuads E).map f).filter p).card := by
    rw [Multiset.filter_map, Multiset.card_map]; rfl
  rw [hT, Set.ncard_coe_finset, hc, ← Multiset.toFinset_sum_count_eq, mul_comm, ← smul_eq_mul,
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun F hF => ?_
  simp only [Multiset.mem_toFinset, Multiset.mem_filter, Multiset.mem_map, mem_swapQuads] at hF
  obtain ⟨⟨r, h, rfl⟩, hp⟩ := hF
  rw [Multiset.count_filter_of_pos hp, Multiset.count_map]
  have := card_filter_swapQuads h (swap_ne_self hE h)
  rw [swapsTo_eq_one hE h] at this
  rw [mul_one] at this
  rw [← this]
  simp only [f, eq_comm]

end Fosdick2018
