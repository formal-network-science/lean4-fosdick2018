module

public import Fosdick2018.Graph.Matchings
public import Fosdick2018.Graph.Swaps

/-! # The entries of the adjacency matrix with a doubled diagonal

`adjacency` counts a self-loop twice, so that its row sums are the degrees and its entries add up
when vertices are merged. -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

omit [Fintype V] in
/-- An edge `(a,b)` adds one to the entry `A_ab` and one to the entry `A_ba`, which are the same
entry for a self-loop. -/
theorem adjacency_cons (a b : V) (G : LoopyMultigraph V) (i j : V) :
    adjacency (s(a, b) ::ₘ G) i j =
      ((if i = a ∧ j = b then 1 else 0) + if i = b ∧ j = a then 1 else 0) + adjacency G i j := by
  unfold adjacency weight
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, Multiset.count_cons, Sym2.eq_iff]
    by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb] <;> grind
  · simp only [hij, ite_false, Multiset.count_cons, Sym2.eq_iff]
    by_cases h1 : i = a ∧ j = b <;> by_cases h2 : i = b ∧ j = a <;> grind

omit [Fintype V] in
@[simp] theorem adjacency_zero (i j : V) : adjacency (0 : LoopyMultigraph V) i j = 0 := by
  simp [adjacency, weight]

omit [Fintype V] in
theorem adjacency_of_ne (G : LoopyMultigraph V) {i j : V} (h : i ≠ j) :
    adjacency G i j = weight G i j := ite_eq_right h

omit [Fintype V] in
theorem adjacency_self (G : LoopyMultigraph V) (i : V) :
    adjacency G i i = 2 * weight G i i := ite_eq_left rfl

theorem sum_adjacency (G : LoopyMultigraph V) (i : V) : ∑ j, adjacency G i j = degree G i := by
  rw [degree_eq_sum, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (weight G i) (mem_univ i),
    adjacency_self, sum_congr rfl fun j hj => adjacency_of_ne G (ne_of_mem_erase hj).symm]
  ring

omit [Fintype V] in
theorem adjacency_of_allows_simple {G : LoopyMultigraph V} (hG : Kind.simple.Allows G) (i j : V) :
    adjacency G i j = if s(i, j) ∈ G then 1 else 0 := by
  obtain ⟨h1, h2⟩ := allows_simple.1 hG
  by_cases hij : i = j
  · subst hij
    have h : s(i, i) ∉ G := fun h => h1 _ h (Sym2.mk_isDiag_iff.2 rfl)
    rw [adjacency_self, weight, Multiset.count_eq_zero_of_notMem h, ite_eq_right h]
  · rw [adjacency_of_ne _ hij, weight, Multiset.count_eq_of_nodup h2]

/-- When the vertices are merged into classes, the entries of the adjacency matrix add up over the
classes. -/
theorem sum_adjacency_map {W : Type*} [DecidableEq W] (f : V → W) (G : LoopyMultigraph V)
    (c c' : W) :
    ∑ i with f i = c, ∑ j with f j = c', adjacency G i j =
      adjacency (G.map (Sym2.map f)) c c' := by
  induction G using Multiset.induction_on with
  | empty => simp
  | cons e G ih =>
    induction e with
    | h a b =>
      have key : ∀ a b : V, ∑ i with f i = c, ∑ j with f j = c',
          (if i = a ∧ j = b then 1 else 0) = if c = f a ∧ c' = f b then 1 else 0 := by
        intro a b
        simp only [ite_and, sum_ite_eq', sum_ite_irrel, sum_const_zero]
        grind
      rw [Multiset.map_cons, Sym2.map_mk, adjacency_cons, ← ih, ← key a b, ← key b a]
      simp only [adjacency_cons, sum_add_distrib]

/-- The entry `A_ij` of a stub-labeled graph is the sum over the stubs of `i` and of `j`. -/
theorem adjacency_unlabel (E : LoopyMultigraph (Stub k)) (i j : V) :
    adjacency (unlabel E) i j = ∑ p, ∑ q, adjacency E ⟨i, p⟩ ⟨j, q⟩ := by
  have key : ∀ (i : V) (f : Stub k → ℕ), ∑ s with s.1 = i, f s = ∑ p, f ⟨i, p⟩ := by
    intro i f
    rw [sum_filter, Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [unlabel, ← sum_adjacency_map, key]
  exact sum_congr rfl fun p _ => key j _

/-! ### The expected number of edges of stub-labeled loopy multigraphs -/

omit [DecidableEq V] in
theorem two_mul_numEdges (heven : Even (∑ i, k i)) : 2 * numEdges k = ∑ i, k i :=
  Nat.two_mul_div_two_of_even heven

/-- Two different stubs are connected in one stub-labeled loopy multigraph in `2M - 1`, and no stub
is connected to itself. -/
theorem sum_adjacency_stubSpace (a b : Stub k) :
    ∑ E ∈ stubSpace .loopyMultigraph k, (adjacency E a b : ℝ) =
      (if a = b then (0 : ℝ) else #(stubSpace .loopyMultigraph k)) / ((∑ i, k i : ℕ) - 1 : ℝ) := by
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, zero_div]
    refine sum_eq_zero fun E hE => ?_
    have h1 := (mem_stubSpace.1 hE).1 a
    rw [degree_eq_sum, ← add_sum_erase _ _ (mem_univ a)] at h1
    rw [adjacency_self, show weight E a a = 0 by omega]
    simp
  · rw [ite_eq_right hab]
    have h1 : ∀ E ∈ stubSpace .loopyMultigraph k,
        (adjacency E a b : ℝ) = if s(a, b) ∈ E then 1 else 0 := by
      intro E hE
      rw [adjacency_of_ne E hab]
      split_ifs with h
      · rw [weight_eq_one (mem_stubSpace.1 hE).1 h, Nat.cast_one]
      · rw [weight, Multiset.count_eq_zero_of_notMem h, Nat.cast_zero]
    rw [sum_congr rfl h1, sum_boole]
    have h2 := card_stubSpace_mem hab
    have h3 : 1 < ∑ i, k i := by
      have := Finset.card_le_univ ({a, b} : Finset (Stub k))
      rw [card_pair hab] at this
      have h : 2 ≤ ∑ i, k i := by simpa using this
      omega
    have h4 : ((∑ i, k i : ℕ) - 1 : ℝ) ≠ 0 := by
      have : (1 : ℝ) < (∑ i, k i : ℕ) := by exact_mod_cast h3
      linarith
    rw [eq_div_iff h4, ← h2, Nat.cast_mul, Nat.cast_sub h3.le, Nat.cast_one]

end Fosdick2018
