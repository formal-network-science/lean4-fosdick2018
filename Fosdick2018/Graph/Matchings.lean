module

public import Fosdick2018.Graph.Paths
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Set.Card.Arithmetic

/-! # Perfect matchings of a finite set

The stub-labeled loopy multigraphs are the perfect matchings of the stubs. -/

@[expose] public section

open Finset

namespace Fosdick2018

section Matchings

variable {α : Type*} [DecidableEq α]

/-- The perfect matchings of a finite set `A`: the sets of edges between elements of `A` such that
each element of `A` is in one edge. -/
def matchings (A : Finset α) : Set (LoopyMultigraph α) :=
  {E | ∀ s, degree E s = if s ∈ A then 1 else 0}

theorem mem_matchings {A : Finset α} {E : LoopyMultigraph α} :
    E ∈ matchings A ↔ ∀ s, degree E s = if s ∈ A then 1 else 0 := Iff.rfl

theorem matchings_empty : matchings (∅ : Finset α) = {0} := by
  ext E
  simp only [mem_matchings, notMem_empty, ite_false, Set.mem_singleton_iff]
  refine ⟨fun h => Multiset.eq_zero_of_forall_notMem fun e he => ?_, fun h s => by simp [h]⟩
  induction e with
  | h a b => exact (degree_pos_of_mem he).ne' (h a)

theorem singleton_mem_matchings {a b : α} (hab : a ≠ b) :
    ({s(a, b)} : LoopyMultigraph α) ∈ matchings {a, b} := fun s => by
  rw [degree_singleton, count_toMultiset_mk]
  by_cases h1 : s = a
  · subst h1; simp [hab]
  · by_cases h2 : s = b
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- Two perfect matchings, of a part `B` of `A` and of the rest, make one of `A`, and conversely the
rest of a perfect matching of `A` that contains one of `B` is one of `A \ B`. -/
theorem add_mem_matchings {A B : Finset α} (hB : B ⊆ A) {P E : LoopyMultigraph α}
    (hP : P ∈ matchings B) : E + P ∈ matchings A ↔ E ∈ matchings (A \ B) := by
  simp only [mem_matchings, degree_add, hP _, mem_sdiff]
  refine forall_congr' fun s => ?_
  by_cases h1 : s ∈ B
  · simp [h1, hB h1]
  · simp [h1]

/-- The two ends of an edge of a perfect matching of `A` are different elements of `A`. -/
theorem ends_of_mem_matchings {A : Finset α} {E : LoopyMultigraph α} (hE : E ∈ matchings A)
    {a b : α} (h : s(a, b) ∈ E) : a ≠ b ∧ a ∈ A ∧ b ∈ A := by
  have hd : ∀ s, _ := fun s => degree_mono (Multiset.singleton_le.2 h) s
  simp only [degree_singleton, count_toMultiset_mk, hE _] at hd
  have ha := hd a
  have hb := hd b
  grind

/-- An element of `A` is on one edge of a perfect matching of `A`. -/
theorem eq_of_mem_matchings {A : Finset α} {E : LoopyMultigraph α} (hE : E ∈ matchings A)
    {a b c : α} (hb : s(a, b) ∈ E) (hc : s(a, c) ∈ E) : b = c := by
  by_contra hne
  have hle : ({s(a, b), s(a, c)} : LoopyMultigraph α) ≤ E :=
    pair_le_iff.2 ⟨hb, (Multiset.mem_erase_of_ne fun h => hne (Sym2.congr_right.1 h).symm).2 hc⟩
  have hd := degree_mono hle a
  rw [degree_pair, count_toMultiset_mk, count_toMultiset_mk, hE] at hd
  grind

/-- A perfect matching has no edge twice. -/
theorem nodup_of_mem_matchings {A : Finset α} {E : LoopyMultigraph α} (hE : E ∈ matchings A) :
    E.Nodup := by
  refine Multiset.nodup_iff_le.2 fun e he => ?_
  induction e with
  | h a b =>
    have hd := degree_mono he a
    rw [degree_cons, degree_cons, count_toMultiset_mk, hE] at hd
    grind

theorem finite_matchings (A : Finset α) : (matchings A).Finite := by
  refine (A.sym2.val.powerset.toFinset.finite_toSet).subset fun E hE => ?_
  rw [mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset,
    Multiset.le_iff_subset (nodup_of_mem_matchings hE)]
  intro e he
  induction e with
  | h a b => exact mk_mem_sym2_iff.2 (ends_of_mem_matchings hE he).2

/-- The number of the perfect matchings of `A` that contain a given perfect matching of a part `B`
of `A`. -/
theorem ncard_matchings_le {A B : Finset α} (hB : B ⊆ A) {P : LoopyMultigraph α}
    (hP : P ∈ matchings B) :
    {E ∈ matchings A | P ≤ E}.ncard = (matchings (A \ B)).ncard := by
  rw [← Set.ncard_image_of_injective (matchings (A \ B)) (add_left_injective P)]
  congr 1
  ext E
  constructor
  · rintro ⟨hE, hPE⟩
    exact ⟨E - P, (add_mem_matchings hB hP).1 (by rwa [Multiset.sub_add_cancel hPE]),
      Multiset.sub_add_cancel hPE⟩
  · rintro ⟨F, hF, rfl⟩
    exact ⟨(add_mem_matchings hB hP).2 hF, Multiset.le_add_left _ _⟩

/-- A set of `2m` elements has `(2m - 1)!!` perfect matchings. -/
theorem ncard_matchings {A : Finset α} (h : Even #A) :
    (matchings A).ncard = (#A - 1).doubleFactorial := by
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp [matchings_empty]
    · have hU : matchings A = ⋃ b ∈ (A.erase a : Set α), {E ∈ matchings A | {s(a, b)} ≤ E} := by
        ext E
        simp only [Set.mem_iUnion, exists_prop, mem_coe, Set.mem_ofPred_eq, Multiset.singleton_le]
        refine ⟨fun hE => ?_, fun ⟨_, _, hE, _⟩ => hE⟩
        obtain ⟨b, hb⟩ := exists_mem_of_degree_pos (G := E) (i := a) (by rw [hE]; simp [ha])
        obtain ⟨h1, -, h2⟩ := ends_of_mem_matchings hE hb
        exact ⟨b, mem_erase.2 ⟨h1.symm, h2⟩, hE, hb⟩
      have hc : ∀ b ∈ A.erase a, {E ∈ matchings A | {s(a, b)} ≤ E}.ncard =
          (#A - 3).doubleFactorial := by
        intro b hb
        obtain ⟨hba, hbA⟩ := mem_erase.1 hb
        have hs : {a, b} ⊆ A := by grind
        have h2 : #({a, b} : Finset α) = 2 := card_pair hba.symm
        have h3 := card_le_card hs
        rw [ncard_matchings_le hs (singleton_mem_matchings hba.symm), ih _
          (sdiff_ssubset hs ⟨a, by simp⟩), card_sdiff_of_subset hs, h2, Nat.sub_sub]
        rw [card_sdiff_of_subset hs, h2]
        exact (Nat.even_sub (h2 ▸ h3)).2 (by simp [h])
      rw [hU, Set.Finite.ncard_biUnion (finite_toSet _)
        (fun b _ => (finite_matchings A).subset (Set.sep_subset _ _)), finsum_mem_coe_finset,
        sum_congr rfl hc, sum_const, card_erase_of_mem ha, smul_eq_mul]
      · have hpos := card_pos.2 ⟨a, ha⟩
        obtain ⟨m, hm⟩ := h
        obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        rw [hm, show m + 1 + (m + 1) - 1 = 2 * m + 1 by omega,
          show m + 1 + (m + 1) - 3 = 2 * m - 1 by omega, Nat.doubleFactorial_add_one]
      · intro b _ c _ hbc
        refine Set.disjoint_left.2 fun E hE hE' => hbc ?_
        exact eq_of_mem_matchings hE.1 (Multiset.singleton_le.1 hE.2)
          (Multiset.singleton_le.1 hE'.2)

end Matchings

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

theorem coe_stubSpace_loopyMultigraph (k : V → ℕ) :
    (stubSpace .loopyMultigraph k : Set (LoopyMultigraph (Stub k))) = matchings univ := by
  ext E
  simp [mem_stubSpace, mem_matchings]

omit [DecidableEq V] in
theorem card_univ_stub (k : V → ℕ) : #(univ : Finset (Stub k)) = ∑ i, k i := by simp

/-- When the number of stubs is odd, they have no perfect matching. -/
theorem stubSpace_eq_empty (h : ¬ Even (∑ i, k i)) : stubSpace .loopyMultigraph k = ∅ := by
  refine eq_empty_of_forall_notMem fun E hE => h ?_
  have := sum_degree E
  simp only [(mem_stubSpace.1 hE).1, sum_const, card_univ_stub, smul_eq_mul, mul_one] at this
  exact this ▸ even_two_mul _

/-- The number of the stub-labeled loopy multigraphs that contain a perfect matching `P` of a set
`B` of stubs. -/
theorem card_stubSpace_le (h : Even (∑ i, k i)) {B : Finset (Stub k)}
    {P : LoopyMultigraph (Stub k)} (hP : P ∈ matchings B) (hB : Even #B) :
    #{E ∈ stubSpace .loopyMultigraph k | P ≤ E} = (∑ i, k i - #B - 1).doubleFactorial := by
  have hc : #(univ \ B) = ∑ i, k i - #B := by
    rw [card_sdiff_of_subset (subset_univ B), card_univ_stub]
  have hle : #B ≤ ∑ i, k i := card_univ_stub k ▸ card_le_card (subset_univ B)
  rw [← Set.ncard_coe_finset, coe_filter, ← hc, ← ncard_matchings, ← ncard_matchings_le
    (subset_univ B) hP, ← coe_stubSpace_loopyMultigraph]
  · rfl
  · rw [hc, Nat.even_sub hle]; simp [h, hB]

/-- Two different stubs are connected in one stub-labeled loopy multigraph in `2M - 1`. -/
theorem card_stubSpace_mem {a b : Stub k} (hab : a ≠ b) :
    #{E ∈ stubSpace .loopyMultigraph k | s(a, b) ∈ E} * (∑ i, k i - 1) =
      #(stubSpace .loopyMultigraph k) := by
  by_cases h : Even (∑ i, k i)
  · have h0 := card_stubSpace_le h (P := 0) (B := ∅) (by simp [matchings_empty]) (by simp)
    have h1 := card_stubSpace_le h (singleton_mem_matchings hab) (by simp [card_pair hab])
    have h2 : 2 ≤ ∑ i, k i := by
      rw [← card_univ_stub, ← card_pair hab]; exact card_le_card (subset_univ _)
    simp only [Multiset.zero_le, filter_true, card_empty, Multiset.singleton_le,
      card_pair hab] at h0 h1
    obtain ⟨m, hm⟩ : ∃ m, ∑ i, k i = m + 2 := ⟨_, (Nat.sub_add_cancel h2).symm⟩
    rw [h0, h1, hm, show m + 2 - 0 - 1 = m + 1 by omega, Nat.doubleFactorial_add_one, mul_comm]
    rfl
  · simp [stubSpace_eq_empty h]

/-- Two given pairs of stubs, all different, are both connected in one stub-labeled loopy multigraph
in `(2M - 1) (2M - 3)`. -/
theorem card_stubSpace_mem_mem {a b c d : Stub k} (h : [a, b, c, d].Nodup) :
    #{E ∈ stubSpace .loopyMultigraph k | s(a, b) ∈ E ∧ s(c, d) ∈ E} *
        ((∑ i, k i - 1) * (∑ i, k i - 3)) =
      #(stubSpace .loopyMultigraph k) := by
  by_cases he : Even (∑ i, k i)
  · simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true] at h
    obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := h
    have hc : #({a, b, c, d} : Finset (Stub k)) = 4 := by
      simp [card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
    have hs : ({a, b, c, d} : Finset (Stub k)) \ {c, d} = {a, b} := by
      ext s; simp only [mem_sdiff, mem_insert, mem_singleton]; grind
    have hP : ({s(a, b)} + {s(c, d)} : LoopyMultigraph (Stub k)) ∈ matchings {a, b, c, d} := by
      refine (add_mem_matchings (fun s hs => ?_) (singleton_mem_matchings hcd)).2 ?_
      · simp only [mem_insert, mem_singleton] at hs ⊢; exact .inr (.inr hs)
      · rw [hs]; exact singleton_mem_matchings hab
    have h0 := card_stubSpace_le he (P := 0) (B := ∅) (by simp [matchings_empty]) (by simp)
    have h1 := card_stubSpace_le he hP (by rw [hc]; decide)
    have h2 : 4 ≤ ∑ i, k i := by
      rw [← card_univ_stub, ← hc]; exact card_le_card (subset_univ _)
    have hne : s(c, d) ≠ s(a, b) := by simp; grind
    have h3 : ∀ E : LoopyMultigraph (Stub k), ({s(a, b)} + {s(c, d)} : LoopyMultigraph (Stub k)) ≤ E
        ↔ s(a, b) ∈ E ∧ s(c, d) ∈ E := fun E => by
      rw [Multiset.singleton_add, ← Multiset.insert_eq_cons, pair_le_iff,
        Multiset.mem_erase_of_ne hne]
    simp only [Multiset.zero_le, filter_true, card_empty, h3, hc] at h0 h1
    obtain ⟨m, hm⟩ : ∃ m, ∑ i, k i = m + 4 := ⟨_, (Nat.sub_add_cancel h2).symm⟩
    rw [h0, h1, hm, show m + 4 - 0 - 1 = (m + 1) + 2 by omega, Nat.doubleFactorial_add_two,
      Nat.doubleFactorial_add_one, mul_comm, mul_assoc]
    rfl
  · simp [stubSpace_eq_empty he]

end Fosdick2018
