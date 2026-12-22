module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Common

/-! # Sums over the subsets of a finite type of products of `p` and `1 - p`

The weights `∏ i, if i ∈ s then p i else 1 - p i` of the subsets `s` are the probabilities of a
random subset that contains each `i` independently with probability `p i`. -/

@[expose] public section

namespace Finset

variable {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R]

/-- The probabilities of the subsets add up to one. -/
theorem sum_prod_ite_mem_one_sub (p : ι → R) :
    ∑ s : Finset ι, ∏ i, (if i ∈ s then p i else 1 - p i) = 1 := by
  have h := prod_add p (fun i => 1 - p i) univ
  simp only [add_sub_cancel, prod_const_one, powerset_univ] at h
  refine Eq.trans (sum_congr rfl fun s _ => ?_) h.symm
  rw [prod_ite, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff]

/-- The random subset contains `a` with probability `p a`. -/
theorem sum_prod_ite_mem_one_sub_mul (p : ι → R) (a : ι) :
    ∑ s : Finset ι, (∏ i, if i ∈ s then p i else 1 - p i) * (if a ∈ s then 1 else 0) = p a := by
  have h := prod_add p (fun i => if i = a then 0 else 1 - p i) univ
  rw [← mul_prod_erase _ _ (mem_univ a), ite_eq_left rfl, add_zero,
    prod_eq_one fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi), add_sub_cancel], mul_one,
    powerset_univ] at h
  rw [h]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_ite, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff, mul_assoc]
  congr 1
  split_ifs with ha
  · rw [mul_one]
    refine prod_congr rfl fun i hi => (ite_eq_right ?_).symm
    rintro rfl; exact (mem_sdiff.1 hi).2 ha
  · have h3 : ∏ i ∈ univ \ s, (if i = a then 0 else 1 - p i) = 0 :=
      prod_eq_zero (mem_sdiff.2 ⟨mem_univ a, ha⟩) (ite_eq_left rfl)
    rw [mul_zero, h3]

end Finset
