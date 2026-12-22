module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-! # The positive entries of the powers of a nonnegative matrix

Whether an entry of a power of a nonnegative matrix is positive depends only on the graph of the
positive entries of the matrix: there is a walk of length `n` from `i` to `j` in this graph if and
only if `0 < (A ^ n) i j`. -/

@[expose] public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {R R' : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [CommSemiring R'] [LinearOrder R'] [IsStrictOrderedRing R']

theorem pow_nonneg_apply {A : Matrix n n R'} (hA : ∀ i j, 0 ≤ A i j) (m : ℕ) (i j : n) :
    0 ≤ (A ^ m) i j := by
  induction m generalizing j with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih l) (hA l j)

theorem pow_succ_apply_pos_iff {A : Matrix n n R'} (hA : ∀ i j, 0 ≤ A i j) {m : ℕ} {i j : n} :
    0 < (A ^ (m + 1)) i j ↔ ∃ l, 0 < (A ^ m) i l ∧ 0 < A l j := by
  rw [pow_succ, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg
    fun l _ => mul_nonneg (pow_nonneg_apply hA m i l) (hA l j)]
  simp only [Finset.mem_univ, true_and]
  refine exists_congr fun l => ⟨fun h => ?_, fun h => mul_pos h.1 h.2⟩
  constructor
  · exact (pow_nonneg_apply hA m i l).lt_of_ne fun h0 => by simp [← h0] at h
  · exact (hA l j).lt_of_ne fun h0 => by simp [← h0] at h

/-- A map of the indices that sends the positive entries of `A` to positive entries of `B` sends the
walks of length `m` to walks of length `m`. -/
theorem pow_apply_pos_map {R₁ R₂ n' : Type*} [CommSemiring R₁] [LinearOrder R₁]
    [IsStrictOrderedRing R₁] [CommSemiring R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂]
    [Fintype n'] [DecidableEq n'] {A : Matrix n n R₁} {B : Matrix n' n' R₂} (g : n → n')
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (h : ∀ i j, 0 < A i j → 0 < B (g i) (g j))
    {m : ℕ} {i j : n} (hm : 0 < (A ^ m) i j) : 0 < (B ^ m) (g i) (g j) := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at hm ⊢
    split_ifs at hm with hij
    · rw [hij, ite_eq_left rfl]; exact zero_lt_one
    · exact absurd hm (lt_irrefl _)
  | succ m ih =>
    obtain ⟨l, h1, h2⟩ := (pow_succ_apply_pos_iff hA).1 hm
    exact (pow_succ_apply_pos_iff hB).2 ⟨g l, ih h1, h l j h2⟩

theorem exists_pow_apply_pos_of_reflTransGen {A : Matrix n n R'} (hA : ∀ i j, 0 ≤ A i j) {i j : n}
    (h : Relation.ReflTransGen (fun a b => 0 < A a b) i j) : ∃ m, 0 < (A ^ m) i j := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | tail _ h ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + 1, (pow_succ_apply_pos_iff hA).2 ⟨_, hm, h⟩⟩

theorem reflTransGen_of_pow_apply_pos {A : Matrix n n R'} (hA : ∀ i j, 0 ≤ A i j) {m : ℕ} {i j : n}
    (h : 0 < (A ^ m) i j) : Relation.ReflTransGen (fun a b => 0 < A a b) i j := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at h
    split_ifs at h with hij
    · rw [hij]
    · exact absurd h (lt_irrefl _)
  | succ m ih =>
    obtain ⟨l, h1, h2⟩ := (pow_succ_apply_pos_iff hA).1 h
    exact (ih h1).tail h2

/-- A nonnegative matrix without zero rows is irreducible if and only if each index can be reached
from each other in the graph of its positive entries. -/
theorem isIrreducible_iff_reflTransGen {A : Matrix n n R} (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∃ j, 0 < A i j) :
    A.IsIrreducible ↔ ∀ i j, Relation.ReflTransGen (fun a b => 0 < A a b) i j := by
  rw [isIrreducible_iff_exists_pow_pos hA]
  constructor
  · intro h i j
    obtain ⟨m, -, hm⟩ := h i j
    exact reflTransGen_of_pow_apply_pos hA hm
  · intro h i j
    obtain ⟨l, hl⟩ := hrow i
    obtain ⟨m, hm⟩ := exists_pow_apply_pos_of_reflTransGen hA (h l j)
    refine ⟨1 + m, by omega, ?_⟩
    rw [pow_add, pow_one, Matrix.mul_apply]
    exact Finset.sum_pos' (fun a _ => mul_nonneg (hA i a) (pow_nonneg_apply hA m a j))
      ⟨l, Finset.mem_univ l, mul_pos hl hm⟩

end Matrix
