module

public import Fosdick2018.Graph.Matchings
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Cast

/-! # Sections 1.3 and 3.1: stub matching and rejection sampling -/

@[expose] public section

open Finset

namespace Fosdick2018

section Matching

variable {α : Type*} [DecidableEq α]

/-- The perfect matchings of `A` that contain an edge `e` are those of the other elements of `A`,
with `e` added. -/
theorem mat_erase_mem_matchings {A : Finset α} {E : LoopyMultigraph α} {e : Sym2 α} (he : e ∈ E)
    (hA : e ∈ A.sym2) (hd : ¬ e.IsDiag) :
    E.erase e ∈ matchings (A \ e.toFinset) ↔ E ∈ matchings A := by
  induction e with
  | h a b =>
    rw [Sym2.toFinset_mk_eq, ← add_mem_matchings (P := {s(a, b)}) _ (singleton_mem_matchings hd),
      add_comm, Multiset.singleton_add, Multiset.cons_erase he]
    rw [mk_mem_sym2_iff] at hA
    grind

variable [Fintype α]

theorem mat_two_mul_card_of_mem_matchings {A : Finset α} {E : LoopyMultigraph α}
    (hE : E ∈ matchings A) : 2 * E.card = #A := by
  rw [← sum_degree, sum_congr rfl fun s _ => hE s]; simp

open Classical in
/-- The stub-matching process on a set of `2m` stubs produces each of their perfect matchings with
probability `1 / (2m - 1)!!`, and nothing else. A perfect matching is produced through any one of
its `m` edges first, so that this probability `p(m)` is `m / C(2m,2) = 1 / (2m - 1)` times
`p(m-1)`. -/
theorem mat_matchProb_eq_ite {n : ℕ} {A : Finset α} (hA : #A ≤ n) (heven : Even #A)
    (E : LoopyMultigraph α) : matchProb n A E =
      if E ∈ matchings A then 1 / ((#A - 1).doubleFactorial : ℝ) else 0 := by
  induction n generalizing A E with
  | zero =>
    obtain rfl := card_eq_zero.1 (Nat.le_zero.1 hA)
    simp [matchProb, matchings_empty]
  | succ n ih =>
    rw [matchProb]
    by_cases h2 : #A < 2
    · obtain rfl := card_eq_zero.1 (show #A = 0 by obtain ⟨m, hm⟩ := heven; omega)
      simp [matchings_empty]
    rw [ite_eq_right h2]
    have hc : ∀ e ∈ A.sym2, ¬ e.IsDiag → #(A \ e.toFinset) = #A - 2 := fun e he hd => by
      rw [card_sdiff_of_subset, Sym2.card_toFinset_of_not_isDiag e hd]
      exact fun s hs => mem_sym2_iff.1 he s (Sym2.mem_toFinset.1 hs)
    have hstep : ∀ e ∈ A.sym2.filter (¬ ·.IsDiag), (1 / ((#A).choose 2 : ℝ) *
        if e ∈ E then matchProb n (A \ e.toFinset) (E.erase e) else 0) =
        if e ∈ E then 1 / ((#A).choose 2 : ℝ) *
          (if E ∈ matchings A then 1 / ((#A - 3).doubleFactorial : ℝ) else 0) else 0 := by
      intro e he
      obtain ⟨he, hd⟩ := mem_filter.1 he
      split_ifs with h3 h4
      · rw [ih (by rw [hc e he hd]; omega)
          (by rw [hc e he hd]; exact (Nat.even_sub (by omega)).2 (by simp [heven])),
          ite_eq_left ((mat_erase_mem_matchings h3 he hd).2 h4), hc e he hd, Nat.sub_sub]
      · rw [ih (by rw [hc e he hd]; omega)
          (by rw [hc e he hd]; exact (Nat.even_sub (by omega)).2 (by simp [heven])),
          ite_eq_right (mt (mat_erase_mem_matchings h3 he hd).1 ‹_›)]
      · rw [mul_zero]
    rw [sum_congr rfl hstep, ← sum_filter, sum_const, nsmul_eq_mul]
    split_ifs with hE
    · have hf : {e ∈ A.sym2.filter (¬ ·.IsDiag) | e ∈ E} = E.toFinset := by
        ext e
        rw [mem_filter, mem_filter, Multiset.mem_toFinset, and_iff_right_iff_imp]
        intro he
        induction e with
        | h a b =>
          obtain ⟨h3, h4⟩ := ends_of_mem_matchings hE he
          exact ⟨mk_mem_sym2_iff.2 h4, h3⟩
      have hm := mat_two_mul_card_of_mem_matchings hE
      obtain ⟨m, hm'⟩ : ∃ m, E.card = m + 1 := ⟨E.card - 1, by omega⟩
      rw [hf, Multiset.toFinset_card_of_nodup (nodup_of_mem_matchings hE), ← hm, hm',
        Nat.cast_choose_two, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
        show 2 * (m + 1) - 3 = 2 * m - 1 by omega, Nat.doubleFactorial_add_one]
      have h5 : ((2 * m - 1).doubleFactorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
      push_cast
      rw [show 2 * (m + 1 : ℝ) - 1 = 2 * m + 1 by ring]
      have h6 : (2 * m + 1 : ℝ) ≠ 0 := by positivity
      field_simp
    · simp

/-- **Section 1.3** (`matching_uniform`). When the number of stubs is even, stub matching produces
each perfect matching of the stubs with the same probability, `1 / (2M - 1)!!`. -/
theorem matchProb_eq (heven : Even (Fintype.card α)) {E : LoopyMultigraph α}
    (hE : ∀ s, degree E s = 1) :
    matchProb (Fintype.card α) univ E = 1 / ((Fintype.card α - 1).doubleFactorial : ℝ) := by
  classical
  rw [← card_univ] at heven ⊢
  rw [mat_matchProb_eq_ite le_rfl heven, ite_eq_left (by simpa [mem_matchings] using hE)]

end Matching

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-- **Section 1.3** (`card_stub`). There are `(2M - 1)!!` stub-labeled loopy multigraphs. The paper
does not state this number, on which the probability of a stub matching depends. -/
theorem card_stubSpace_loopyMultigraph (h : Even (∑ i, k i)) :
    #(stubSpace .loopyMultigraph k) = (∑ i, k i - 1).doubleFactorial := by
  rw [← Set.ncard_coe_finset, coe_stubSpace_loopyMultigraph, ← card_univ_stub] at *
  exact ncard_matchings h

/-- **Section 1.3** (`matching_even`). Stub-labeled graphs with the degree sequence `k` exist if and
only if the total number of stubs is even. -/
theorem stubSpace_nonempty_iff : (stubSpace .loopyMultigraph k).Nonempty ↔ Even (∑ i, k i) := by
  constructor
  · intro h
    by_contra hodd
    exact h.ne_empty (stubSpace_eq_empty hodd)
  · intro h
    rw [← card_pos, card_stubSpace_loopyMultigraph h]
    exact Nat.doubleFactorial_pos _

/-- **Sections 1.3 and 3.1** (`stub_matching`). Stub matching requires only that the number of stubs
be even, and samples uniformly from the space of stub-labeled loopy multigraphs. -/
theorem stubMatching_uniform (h : Even (∑ i, k i)) (E : LoopyMultigraph (Stub k)) :
    matchProb (∑ i, k i) univ E =
      if E ∈ stubSpace .loopyMultigraph k then 1 / (#(stubSpace .loopyMultigraph k) : ℝ)
      else 0 := by
  classical
  rw [card_stubSpace_loopyMultigraph h]
  rw [← card_univ_stub] at h ⊢
  rw [mat_matchProb_eq_ite le_rfl h]
  simp only [← coe_stubSpace_loopyMultigraph, mem_coe]

/-- **Section 1.3** (`matching_degrees`). Stub matching creates a loopy multigraph with exactly the
specified degree sequence. -/
theorem degree_of_matchProb_pos (h : Even (∑ i, k i)) {E : LoopyMultigraph (Stub k)}
    (hE : 0 < matchProb (∑ i, k i) univ E) : unlabel E ∈ vertexSpace .loopyMultigraph k := by
  rw [stubMatching_uniform h] at hE
  split_ifs at hE with h1
  · exact mem_vertexSpace.2 ⟨degree_unlabel_of_forall_eq_one (mem_stubSpace.1 h1).1,
      allows_loopyMultigraph _⟩
  · exact absurd hE (lt_irrefl _)

/-! ### Rejection sampling -/

/-- **Section 3.1** (`rejection_uniform`). Rejection sampling: samples of stub matching are drawn
until one is in the space `S`. Each graph `E` of `S` is returned with probability `1 / |S|`. The
`n`-th term is the probability that `n` samples are rejected and that the next one is `E`. -/
theorem rejection_uniform {S : Finset (LoopyMultigraph (Stub k))}
    (hS : S ⊆ stubSpace .loopyMultigraph k) {E : LoopyMultigraph (Stub k)} (hE : E ∈ S) :
    HasSum (fun n : ℕ => (1 - ∑ F ∈ S, matchProb (∑ i, k i) univ F) ^ n *
      matchProb (∑ i, k i) univ E) (1 / (#S : ℝ)) := by
  have h : Even (∑ i, k i) := stubSpace_nonempty_iff.1 ⟨E, hS hE⟩
  have hp : ∀ F ∈ S, matchProb (∑ i, k i) univ F = 1 / (#(stubSpace .loopyMultigraph k) : ℝ) :=
    fun F hF => by rw [stubMatching_uniform h, ite_eq_left (hS hF)]
  have h1 : (0 : ℝ) < #S := by exact_mod_cast card_pos.2 ⟨E, hE⟩
  have h2 : (#S : ℝ) ≤ #(stubSpace .loopyMultigraph k) := by exact_mod_cast card_le_card hS
  rw [sum_congr rfl hp, hp E hE, sum_const, nsmul_eq_mul, mul_one_div]
  have h3 := (hasSum_geometric_of_lt_one (r := 1 - (#S : ℝ) / #(stubSpace .loopyMultigraph k))
    (sub_nonneg.2 ((div_le_one (h1.trans_le h2)).2 h2))
    (sub_lt_self _ (div_pos h1 (h1.trans_le h2)))).mul_right
      (1 / (#(stubSpace .loopyMultigraph k) : ℝ))
  convert h3 using 1
  have := (h1.trans_le h2).ne'
  have := h1.ne'
  rw [sub_sub_cancel]
  field_simp

/-! ### The degree sequence of a star -/

/-- The stubs of the center of a star. -/
def mat_centerStub {n : ℕ} (i : Fin n) : Stub (starDegrees n) := ⟨none, i⟩

/-- The only stub of a leaf of a star. -/
def mat_leafStub {n : ℕ} (j : Fin n) : Stub (starDegrees n) := ⟨some j, (0 : Fin 1)⟩

theorem mat_centerStub_inj {n : ℕ} {i j : Fin n} : mat_centerStub i = mat_centerStub j ↔ i = j :=
  ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => h ▸ rfl⟩

theorem mat_leafStub_inj {n : ℕ} {i j : Fin n} : mat_leafStub i = mat_leafStub j ↔ i = j :=
  ⟨fun h => Option.some.inj (Sigma.mk.inj h).1, fun h => h ▸ rfl⟩

theorem mat_centerStub_ne_leafStub {n : ℕ} (i j : Fin n) : mat_centerStub i ≠ mat_leafStub j :=
  fun h => Option.some_ne_none j (Sigma.mk.inj h).1.symm

theorem mat_centerStub_or_leafStub {n : ℕ} (s : Stub (starDegrees n)) :
    (∃ i, mat_centerStub i = s) ∨ ∃ j, mat_leafStub j = s := by
  obtain ⟨_ | j, t⟩ := s
  · exact .inl ⟨t, rfl⟩
  · exact .inr ⟨j, congrArg (Sigma.mk (some j)) (Subsingleton.elim (α := Fin 1) 0 t)⟩

/-- The graph on the stubs of a star that matches the stubs of the center with the leaves by a
permutation. -/
def mat_starMatching (n : ℕ) (σ : Equiv.Perm (Fin n)) : LoopyMultigraph (Stub (starDegrees n)) :=
  (univ : Finset (Fin n)).val.map fun i => s(mat_centerStub i, mat_leafStub (σ i))

theorem mat_sum_starDegrees (n : ℕ) : ∑ i, starDegrees n i = 2 * n := by
  rw [Fintype.sum_option]
  simp [starDegrees, two_mul]

theorem mat_mem_starMatching {n : ℕ} {σ : Equiv.Perm (Fin n)} {e : Sym2 (Stub (starDegrees n))} :
    e ∈ mat_starMatching n σ ↔ ∃ i : Fin n, s(mat_centerStub i, mat_leafStub (σ i)) = e := by
  simp [mat_starMatching]

theorem mat_starMatching_mem (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    mat_starMatching n σ ∈ stubSpace .simple (starDegrees n) := by
  refine mem_stubSpace.2 ⟨fun s => ?_, allows_simple.2 ⟨fun e he => ?_, ?_⟩⟩
  · rw [degree, mat_starMatching, Multiset.map_map]
    change ∑ i : Fin n, s(mat_centerStub i, mat_leafStub (σ i)).toMultiset.count s = 1
    simp only [count_toMultiset_mk, sum_add_distrib]
    rcases mat_centerStub_or_leafStub s with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · simp [mat_centerStub_inj, mat_centerStub_ne_leafStub]
    · have h1 : ∀ i, j = σ i ↔ σ.symm j = i := fun i => σ.symm_apply_eq.symm
      simp [mat_leafStub_inj, (mat_centerStub_ne_leafStub _ _).symm, h1]
  · obtain ⟨e', he', rfl⟩ := Multiset.mem_map.1 he
    obtain ⟨i, rfl⟩ := mat_mem_starMatching.1 he'
    simp [mat_centerStub, mat_leafStub]
  · rw [unlabel, mat_starMatching, Multiset.map_map]
    refine Multiset.Nodup.map (fun i j h => ?_) (Finset.nodup _)
    simpa [mat_centerStub, mat_leafStub] using h

theorem mat_exists_starMatching {n : ℕ} {E : LoopyMultigraph (Stub (starDegrees n))}
    (hE : E ∈ stubSpace .simple (starDegrees n)) : ∃ σ, mat_starMatching n σ = E := by
  obtain ⟨hd, hs⟩ := mem_stubSpace.1 hE
  have hm : E ∈ matchings univ := by simpa [mem_matchings] using hd
  have hf : ∀ i : Fin n, ∃ j : Fin n, s(mat_centerStub i, mat_leafStub j) ∈ E := by
    intro i
    obtain ⟨t, ht⟩ := exists_mem_of_degree_pos (G := E) (i := mat_centerStub i) (by rw [hd]; simp)
    rcases mat_centerStub_or_leafStub t with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact absurd rfl ((allows_simple.1 hs).1 _ (Multiset.mem_map_of_mem _ ht))
    · exact ⟨j, ht⟩
  choose f hf using hf
  have hinj : Function.Injective f := by
    intro i j h
    have h1 := hf i
    have h2 := hf j
    rw [Sym2.eq_swap] at h1 h2
    rw [← h] at h2
    exact mat_centerStub_inj.1 (eq_of_mem_matchings hm h1 h2)
  set σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  have hd' := (mem_stubSpace.1 (mat_starMatching_mem n σ)).1
  have hm' : mat_starMatching n σ ∈ matchings univ := by simpa [mem_matchings] using hd'
  refine ⟨σ, Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset
    (nodup_of_mem_matchings hm')).2 fun e he => ?_) ?_⟩
  · obtain ⟨i, rfl⟩ := mat_mem_starMatching.1 he
    exact hf i
  · rw [card_eq_numEdges hd, card_eq_numEdges hd']

theorem mat_starMatching_injective (n : ℕ) : Function.Injective (mat_starMatching n) := by
  intro σ τ h
  ext i : 1
  have h1 : s(mat_centerStub i, mat_leafStub (σ i)) ∈ mat_starMatching n τ :=
    h ▸ mat_mem_starMatching.2 ⟨i, rfl⟩
  have hm : mat_starMatching n τ ∈ matchings univ := by
    simpa [mem_matchings] using (mem_stubSpace.1 (mat_starMatching_mem n τ)).1
  exact mat_leafStub_inj.1 (eq_of_mem_matchings hm h1 (mat_mem_starMatching.2 ⟨i, rfl⟩))

/-- The simple graphs with the degree sequence `{n, 1, …, 1}` match the stubs of the center with the
leaves, in one of `n!` ways. -/
theorem mat_card_stubSpace_star (n : ℕ) : #(stubSpace .simple (starDegrees n)) = n.factorial := by
  have h : univ.image (mat_starMatching n) = stubSpace .simple (starDegrees n) := by
    ext E
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨σ, h⟩ => h ▸ mat_starMatching_mem n σ, mat_exists_starMatching⟩
  rw [← h, card_image_of_injective _ (mat_starMatching_injective n), card_univ, Fintype.card_perm,
    Fintype.card_fin]

/-- **Section 3.1** (`rejection_star`). For the degree sequence `{n, 1, …, 1}` a proportion
`n! / (2n - 1)!!` of the stub-labeled loopy multigraphs is simple. -/
theorem star_proportion (n : ℕ) :
    (#(stubSpace .simple (starDegrees n)) : ℝ) / #(stubSpace .loopyMultigraph (starDegrees n)) =
      n.factorial / (2 * n - 1).doubleFactorial := by
  rw [mat_card_stubSpace_star, card_stubSpace_loopyMultigraph, mat_sum_starDegrees]
  rw [mat_sum_starDegrees]; exact even_two_mul n

/-- **Section 3.1** (`rejection_exponential`). Rejection sampling for simple graphs can take
exponential time: for the degree sequence `{n, 1, …, 1}` a sample is accepted with probability at
most `(2/3)^(n-1)`, so that the expected number of samples is at least `(3/2)^(n-1)`. -/
theorem rejection_exponential (n : ℕ) :
    0 < #(stubSpace .simple (starDegrees n)) ∧
      (3 / 2 : ℝ) ^ (n - 1) ≤
        #(stubSpace .loopyMultigraph (starDegrees n)) / #(stubSpace .simple (starDegrees n)) := by
  rw [mat_card_stubSpace_star,
    card_stubSpace_loopyMultigraph (mat_sum_starDegrees n ▸ even_two_mul n), mat_sum_starDegrees]
  refine ⟨n.factorial_pos, ?_⟩
  rw [le_div_iff₀ (by exact_mod_cast n.factorial_pos)]
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.doubleFactorial_add_one,
        Nat.factorial_succ, Nat.add_sub_cancel]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel] at ih
      push_cast at ih ⊢
      have h0 : (0 : ℝ) ≤ (3 / 2) ^ m * ((m + 1).factorial : ℝ) := by positivity
      have hm : (0 : ℝ) ≤ m := m.cast_nonneg
      calc (3 / 2 : ℝ) ^ (m + 1) * ((m + 1 + 1) * ((m + 1).factorial : ℝ))
          = (3 / 2 * (m + 1 + 1)) * ((3 / 2) ^ m * ((m + 1).factorial : ℝ)) := by ring
        _ ≤ (2 * (m + 1) + 1) * ((3 / 2) ^ m * ((m + 1).factorial : ℝ)) := by
            gcongr; linarith
        _ ≤ _ := by gcongr

end Fosdick2018
