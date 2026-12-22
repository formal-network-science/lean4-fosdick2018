module

public import Fosdick2018.Section2.Algorithm2

/-! # The algorithm of the supplementary materials (Algorithm SM1) -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

omit [Fintype V] in
theorem weight_swap {G : LoopyMultigraph V} {u v x y : V} (h : {s(u, v), s(x, y)} ≤ G) (a b : V) :
    weight (swap G u v x y) a b + Multiset.count s(a, b) {s(u, v), s(x, y)} =
      weight G a b + Multiset.count s(a, b) {s(u, x), s(v, y)} := by
  have := Multiset.count_le_of_le s(a, b) h
  rw [weight, weight, swap, Multiset.count_add, Multiset.count_sub]
  omega

omit [Fintype V] in
/-- A swap that changes the graph does not exchange two ends at the same vertex. -/
theorem ne_of_swap_ne {G : LoopyMultigraph V} {u v x y : V} (h : {s(u, v), s(x, y)} ≤ G)
    (hne : swap G u v x y ≠ G) : v ≠ x ∧ u ≠ y := by
  constructor
  · rintro rfl
    exact hne (Multiset.sub_add_cancel h)
  · rintro rfl
    refine hne ?_
    rw [swap, show ({s(u, x), s(v, u)} : LoopyMultigraph V) = {s(u, v), s(x, u)} by
      rw [Multiset.pair_comm, Sym2.eq_swap (a := v), Sym2.eq_swap (a := u) (b := x)]]
    exact Multiset.sub_add_cancel h

omit [Fintype V] in
theorem swapsTo_pos {G : LoopyMultigraph V} {u v x y : V} (h : {s(u, v), s(x, y)} ≤ G) :
    0 < swapsTo G u v x y := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have := swapsTo_mul_accept2 h
  rw [h0] at this
  norm_num at this

omit [Fintype V] in
/-- **Figure 5** (`EdgeSwapCases`), the reverse swaps. For a swap that changes the graph, the number
of the possible swaps that undo it is computed in the originating graph as `SwapsFrom`: with
`a = w_ux` and `b = w_vy`, it is `(a + 1) (b + 1)` for two different edges `(u,x)` and `(v,y)`, and
`(a + 2) (a + 1) / 2` when they are the same, times two when one of them is a self-loop. -/
theorem swapsTo_swap {G : LoopyMultigraph V} {u v x y : V} (h : {s(u, v), s(x, y)} ≤ G)
    (hne : swap G u v x y ≠ G) :
    swapsTo (swap G u v x y) u x v y =
      (if s(u, x) = s(v, y) then (weight G u x + 2) * (weight G u x + 1) / 2
        else (weight G u x + 1) * (weight G v y + 1)) * if u = x ∨ v = y then 2 else 1 := by
  obtain ⟨hvx, huy⟩ := ne_of_swap_ne h hne
  have hn : ∀ e ∈ ({s(u, x), s(v, y)} : Multiset (Sym2 V)),
      Multiset.count e ({s(u, v), s(x, y)} : Multiset (Sym2 V)) = 0 := by
    intro e he
    refine Multiset.count_eq_zero_of_notMem fun he' => ?_
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at he he'
    rcases he with rfl | rfl <;> rcases he' with he' | he' <;> rw [Sym2.eq_iff] at he' <;>
      grind
  have hux : weight (swap G u v x y) u x = weight G u x + 1 +
      if s(u, x) = s(v, y) then 1 else 0 := by
    have := weight_swap h u x
    rw [hn _ (by simp), Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
      ite_eq_left rfl] at this
    omega
  have hvy : weight (swap G u v x y) v y = weight G v y + 1 +
      if s(u, x) = s(v, y) then 1 else 0 := by
    have := weight_swap h v y
    rw [hn _ (by simp), Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
      ite_eq_left rfl] at this
    simp only [eq_comm (a := s(v, y))] at this
    omega
  rw [swapsTo, hux, hvy]
  by_cases heq : s(u, x) = s(v, y)
  · simp only [heq, ite_true]
    rw [Nat.choose_two_right]
    rfl
  · simp only [heq, ite_false, add_zero]

omit [Fintype V] in
/-- **Supplementary materials** (`accept3_eq`). The algorithm makes a swap that changes the graph
with probability `min(1, SwapsFrom / SwapsTo)`, the numbers of reverse and of forward swaps. On four
distinct vertices the numbers of edges after the swap are `w_ux + 1` and `w_vy + 1`; the example in
Section 2.4 prints the ratio without the `+ 1`. -/
theorem accept3_eq {G : LoopyMultigraph V} {u v x y : V} (h : {s(u, v), s(x, y)} ≤ G)
    (hne : swap G u v x y ≠ G) :
    accept3 G u v x y =
      min 1 ((swapsTo (swap G u v x y) u x v y : ℝ) / swapsTo G u v x y) := by
  obtain ⟨hvx, huy⟩ := ne_of_swap_ne h hne
  rw [swapsTo_swap h hne, swapsTo]
  by_cases h1 : u = v
  · subst h1
    by_cases h2 : x = y
    · subst h2
      have hc : #{u, u, x, x} = 2 := by simp [hvx]
      rw [accept3]
      simp only [hc, hvx, Sym2.eq_iff, and_self, ite_true, Nat.reduceEqDiff, ite_false, or_self]
      have h2 : 2 ∣ (weight G u x + 2) * (weight G u x + 1) :=
        (Nat.even_mul_succ_self (weight G u x + 1)).two_dvd.trans (dvd_of_eq (by ring))
      push_cast [Nat.cast_div h2 (by norm_num : ((2 : ℕ) : ℝ) ≠ 0)]
      congr 1
      ring
    · have hc : #{u, u, x, y} = 3 := by
        rw [insert_eq_of_mem (mem_insert_self _ _)]
        exact card_eq_three.2 ⟨u, x, y, hvx, huy, h2, rfl⟩
      rw [accept3]
      simp only [hc, hvx, huy, h2, Sym2.eq_iff, true_or, ite_true, ite_false, Nat.reduceEqDiff,
        and_false, false_and, or_self]
      push_cast
      congr 1
      ring
  · by_cases h2 : x = y
    · subst h2
      have hc : #{u, v, x, x} = 3 := by
        rw [pair_eq_singleton]
        exact card_eq_three.2 ⟨u, v, x, h1, huy, hvx, rfl⟩
      rw [accept3]
      simp only [hc, h1, hvx, huy, Sym2.eq_iff, or_true, ite_true, ite_false, Nat.reduceEqDiff,
        and_false, false_and, or_self, and_true]
      push_cast
      congr 1
      ring
    · by_cases h3 : u = x
      · subst h3
        by_cases h4 : v = y
        · subst h4
          have hc : #{u, v, u, v} = 2 := by
            rw [show ({u, v, u, v} : Finset V) = {u, v} by ext; simp]
            exact card_pair h1
          rw [accept3]
          simp only [hc, h1, Sym2.eq_iff, ite_true, ite_false, Nat.reduceEqDiff, and_self,
            or_self]
          rw [mul_one, Nat.cast_choose_two]
          push_cast
          congr 1
          ring
        · have hc : #{u, v, u, y} = 3 := by
            rw [show ({u, v, u, y} : Finset V) = {u, v, y} by ext; simp; tauto]
            exact card_eq_three.2 ⟨u, v, y, h1, huy, h4, rfl⟩
          rw [accept3]
          simp only [hc, h1, h2, h4, Sym2.eq_iff, ite_true, ite_false, Nat.reduceEqDiff, and_false,
            false_and, or_self, true_or]
          push_cast
          congr 1
          ring
      · by_cases h4 : v = y
        · subst h4
          have hc : #{u, v, x, v} = 3 := by
            rw [show ({u, v, x, v} : Finset V) = {u, v, x} by ext; simp; tauto]
            exact card_eq_three.2 ⟨u, v, x, h1, h3, hvx, rfl⟩
          rw [accept3]
          simp only [hc, h1, h2, h3, Sym2.eq_iff, ite_true, ite_false, Nat.reduceEqDiff,
            false_and, or_self, or_true]
          push_cast
          congr 1
          ring
        · have hc : #{u, v, x, y} = 4 :=
            card_eq_four.2 ⟨u, v, x, y, h1, h3, huy, hvx, h4, h2, rfl⟩
          rw [accept3]
          simp only [hc, h1, h2, h3, h4, huy, Sym2.eq_iff, ite_true, ite_false, false_and, or_self]
          push_cast
          congr 1
          ring

omit [Fintype V] in
theorem accept3_le_one (G : LoopyMultigraph V) (u v x y : V) : accept3 G u v x y ≤ 1 := by
  rw [accept3]
  split_ifs <;> first | exact min_le_left _ _ | exact zero_le_one

omit [Fintype V] in
theorem accept3_nonneg (G : LoopyMultigraph V) (u v x y : V) : 0 ≤ accept3 G u v x y := by
  have h : (0 : ℝ) ≤ weight G u v * (weight G u v - 1) := by
    rcases Nat.eq_zero_or_pos (weight G u v) with h | h
    · rw [h]; simp
    · have : (1 : ℝ) ≤ weight G u v := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  rw [accept3]
  split_ifs
  all_goals first
    | exact le_rfl
    | exact le_min zero_le_one (by positivity)
    | exact le_min zero_le_one (div_nonneg (by positivity) (by linarith))

omit [Fintype V] in
theorem isSwapFunction_accept3 : IsSwapFunction (accept3 (α := V)) where
  flip G u v x y := by
    have hc : ({v, u, y, x} : Finset V) = {u, v, x, y} := by ext; simp; tauto
    simp only [accept3, hc, weight_comm G v u, weight_comm G y x, eq_comm (a := v) (b := u),
      eq_comm (a := y) (b := x)]
    by_cases h : u = v ∧ x = y
    · obtain ⟨rfl, rfl⟩ := h
      rfl
    · simp only [h, ite_false]
      ring_nf
  exchange G u v x y := by
    have hc : ({x, y, u, v} : Finset V) = {u, v, x, y} := by ext; simp; tauto
    simp only [accept3, hc, weight_comm G x u, weight_comm G y v, or_comm (a := x = y),
      and_comm (a := x = y)]
    by_cases h : #{u, v, x, y} = 2 ∧ ¬ (u = v ∨ x = y)
    · obtain ⟨h1, h2⟩ := h
      rw [not_or] at h2
      have h3 : s(x, y) = s(u, v) := by
        have h4 : ({u, v} : Finset V) = {u, v, x, y} := eq_of_subset_of_card_le
          (by intro a; simp; tauto) (by rw [h1, card_pair h2.1])
        have h5 : ({x, y} : Finset V) = {u, v, x, y} := eq_of_subset_of_card_le
          (by intro a; simp; tauto) (by rw [h1, card_pair h2.2])
        have h6 := h5.trans h4.symm
        have hx : x = u ∨ x = v := by
          have := h6 ▸ mem_insert_self x {y}
          simpa using this
        have hy : y = u ∨ y = v := by
          have := h6 ▸ mem_insert_of_mem (a := y) (b := x) (mem_singleton_self y)
          simpa using this
        rw [Sym2.eq_iff]
        grind
      have hw : weight G x y = weight G u v := by rw [weight, weight, h3]
      rcases Sym2.eq_iff.1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · simp only [h1, h2.1, h2.2, hw, or_self, ite_false, Nat.reduceEqDiff, false_and]
        ring_nf
    · by_cases h2 : #{u, v, x, y} = 2
      · have h3 : u = v ∨ x = y := by tauto
        simp only [h2, h3, ite_true, ite_false, Nat.reduceEqDiff]
        ring_nf
      · simp only [h2, ite_false]
        ring_nf

theorem min_one_div_mul {a b : ℕ} (ha : 0 < a) :
    min 1 ((b : ℝ) / a) * a = min (a : ℝ) b := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rw [min_mul_of_nonneg _ _ ha'.le, one_mul, div_mul_cancel₀ _ ha'.ne']

omit [Fintype V] in
/-- **Supplementary materials** (`alg_vertex_complex_symm`). The algorithm of the supplementary
materials has a doubly stochastic transition matrix on any space. -/
theorem algorithm3_mem_doublyStochastic (S : Finset (LoopyMultigraph V)) :
    algorithm3 S ∈ doublyStochastic ℝ S := by
  refine swapChain_mem_doublyStochastic isSwapFunction_accept3
    (fun G _ u v x y _ => accept3_nonneg G u v x y) (fun G _ u v x y _ => accept3_le_one G u v x y)
    fun G _ u v x y h hG => ?_
  have hb := swap_swap h
  rw [accept3_eq h hG, accept3_eq hb.1 (by rw [hb.2]; exact hG.symm), hb.2,
    min_one_div_mul (swapsTo_pos h), min_one_div_mul (swapsTo_pos hb.1), min_comm]

omit [Fintype V] in
/-- **Supplementary materials** (`alg_vertex_complex_apply`). The probability of a transition `G →
G'`, `G ≠ G'`, is that of the less frequent of the swap and its reverse. -/
theorem algorithm3_apply {S : Finset (LoopyMultigraph V)} {G G' : S} (hne : G ≠ G') {u v x y : V}
    (h : {s(u, v), s(x, y)} ≤ (G : LoopyMultigraph V))
    (h' : (G' : LoopyMultigraph V) = swap G u v x y) :
    algorithm3 S G G' =
      min (swapsTo G.1 u v x y) (swapsTo G'.1 u x v y) / (G.1.card * (G.1.card - 1) : ℝ) := by
  have hG : swap G.1 u v x y ≠ G := fun h1 => hne (Subtype.ext (h'.trans h1).symm)
  rw [algorithm3, swapChain_apply_of_ne isSwapFunction_accept3 hne h h', accept3_eq h hG, h',
    min_one_div_mul (swapsTo_pos h), Nat.cast_min]

omit [Fintype V] in
/-- **Section 2.4** (`alg3_ge_alg2`). The algorithm of the supplementary materials is more efficient
than Algorithm 2: it makes every transition to another graph with at least the same probability. -/
theorem algorithm2_le_algorithm3 {S : Finset (LoopyMultigraph V)} {G G' : S} (hne : G ≠ G') :
    algorithm2 S G G' ≤ algorithm3 S G G' := by
  classical
  rw [algorithm2_apply_of_ne hne]
  by_cases h : IsSwap (G : LoopyMultigraph V) G'
  · rw [ite_eq_left h]
    obtain ⟨u, v, x, y, hle, heq⟩ := h
    rw [algorithm3_apply hne hle heq]
    have hc : (2 : ℝ) ≤ G.1.card := by exact_mod_cast (by simpa using Multiset.card_le_card hle)
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg (by linarith) (by linarith))
    have h1 : (1 : ℝ) ≤ swapsTo G.1 u v x y := by exact_mod_cast swapsTo_pos hle
    have h2 : (1 : ℝ) ≤ swapsTo G'.1 u x v y := by
      rw [heq]; exact_mod_cast swapsTo_pos (swap_swap hle).1
    rw [Nat.cast_min]
    exact le_min h1 h2
  · rw [ite_eq_right h, algorithm3, swapChain_apply_eq_zero hne h]

/-- **Supplementary materials** (`alg_vertex_complex_any`). For any nonempty space `S` of graphs
with degree sequence `k` whose graph of vertex-labeled graphs is strongly connected, the algorithm
of the supplementary materials samples uniformly from `S`. -/
theorem isUniformSampler_algorithm3 {S : Finset (LoopyMultigraph V)}
    (hS : S ⊆ vertexSpace .loopyMultigraph k) (hne : S.Nonempty)
    (hconn : StronglyConnected (vertexGraphOfGraphs k S)) :
    IsUniformSampler (algorithm3 S) := by
  refine isUniformSampler_swapChain hS hne (algorithm3_mem_doublyStochastic S) hconn
    (fun hM => aperiodic_vertexGraphOfGraphs hS hM hne)
    (fun G _ u v x y _ => accept3_nonneg G u v x y)
    (fun G _ u v x y _ => accept3_le_one G u v x y) fun G _ u v x y h hG => ?_
  rw [accept3_eq h hG]
  have h1 : (0 : ℝ) < swapsTo G u v x y := by exact_mod_cast swapsTo_pos h
  have h2 : (0 : ℝ) < swapsTo (swap G u v x y) u x v y := by
    exact_mod_cast swapsTo_pos (swap_swap h).1
  exact lt_min one_pos (div_pos h2 h1)

/-- **Supplementary materials** (`alg_vertex_complex`). The algorithm samples uniformly from the
spaces of vertex-labeled simple graphs, multigraphs and loopy multigraphs, for every degree sequence
that has such graphs. -/
theorem isUniformSampler_algorithm3_vertexSpace {κ : Kind}
    (hκ : κ = .loopyMultigraph ∨ κ = .multigraph ∨ κ = .simple)
    (h : (vertexSpace κ k).Nonempty) : IsUniformSampler (algorithm3 (vertexSpace κ k)) := by
  refine isUniformSampler_algorithm3 (vertexSpace_subset κ k) h ?_
  rcases hκ with rfl | rfl | rfl
  exacts [(lemma2_14 k).1, (lemma2_14 k).2.1, (lemma2_14 k).2.2]

end Fosdick2018
