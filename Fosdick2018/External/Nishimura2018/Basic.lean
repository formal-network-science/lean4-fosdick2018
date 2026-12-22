module

public import Fosdick2018.External.Nishimura2018.Defs

/-! # Degrees of loopy graphs, and the swaps that keep them

The degree of a vertex is the number of its neighbors, itself included when it has a self-loop, plus
one for a self-loop. The double edge swap and the triangle-loop swap keep every degree, and each is
undone by a swap of the same kind. -/

@[expose] public section

open Finset

namespace External.Nishimura2018

variable {V : Type*} [DecidableEq V]

/-- The number of ends of the edge `ab` at `i`. -/
theorem nish_count_mk (a b i : V) :
    s(a, b).toMultiset.count i = (if i = a then 1 else 0) + if i = b then 1 else 0 := by
  change Multiset.count i (a ::ₘ {b}) = _
  rw [Multiset.count_cons, Multiset.count_singleton, add_comm]

section Degree

variable [Fintype V]

/-- The neighbors of a vertex in a loopy graph, among them the vertex itself when it has a
self-loop. -/
def nish_nbr (G : Finset (Sym2 V)) (i : V) : Finset V := {j | s(i, j) ∈ G}

theorem nish_mem_nbr {G : Finset (Sym2 V)} {i j : V} : j ∈ nish_nbr G i ↔ s(i, j) ∈ G := by
  simp [nish_nbr]

/-- The degree of a vertex is the number of its neighbors, itself included when it has a self-loop,
plus one for a self-loop. -/
theorem nish_degree_eq (G : Finset (Sym2 V)) (i : V) :
    degree G i = #(nish_nbr G i) + if s(i, i) ∈ G then 1 else 0 := by
  have hcount : ∀ e : Sym2 V, e.toMultiset.count i =
      (if i ∈ e then 1 else 0) + if e = s(i, i) then 1 else 0 := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      rw [nish_count_mk]
      simp only [Sym2.mem_iff, Sym2.eq_iff]
      grind
  have himg : (nish_nbr G i).image (fun j => s(i, j)) = {e ∈ G | i ∈ e} := by
    ext e
    simp only [mem_image, nish_mem_nbr, mem_filter]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hj, Sym2.mem_mk_left i j⟩
    · rintro ⟨he, j, rfl⟩
      exact ⟨j, he, rfl⟩
  have hinj : Function.Injective (fun j => s(i, j)) := fun a b h => Sym2.congr_right.1 h
  rw [degree, sum_congr rfl fun e _ => hcount e, sum_add_distrib, sum_ite_eq', ← card_filter,
    ← himg, card_image_of_injective _ hinj]

end Degree

section Swaps

variable {G H : Finset (Sym2 V)}

/-- Replacing a set of edges of `G` by a set of new edges with the same end points keeps the
degrees. -/
theorem nish_degree_replace {P Q : Finset (Sym2 V)} (hP : P ⊆ G) (hQ : Disjoint G Q) (i : V)
    (h : ∑ e ∈ P, e.toMultiset.count i = ∑ e ∈ Q, e.toMultiset.count i) :
    degree ((G \ P) ∪ Q) i = degree G i := by
  rw [degree, sum_union (hQ.mono_left sdiff_subset), ← h, sum_sdiff hP, degree]

/-- A double edge swap keeps every degree. -/
theorem nish_doubleSwap_degree (h : DoubleSwap G H) (i : V) : degree H i = degree G i := by
  obtain ⟨u, v, x, y, h1, h2, h3, h4, h5, h6, rfl⟩ := h
  refine nish_degree_replace (by simp [insert_subset_iff, h1, h2]) (by simp [h4, h5]) i ?_
  rw [sum_pair h3, sum_pair h6]
  simp only [nish_count_mk]
  omega

/-- A double edge swap is undone by a double edge swap. -/
theorem nish_doubleSwap_symm (h : DoubleSwap G H) : DoubleSwap H G := by
  obtain ⟨u, v, x, y, h1, h2, h3, h4, h5, h6, rfl⟩ := h
  have a1 : s(u, v) ≠ s(u, x) := fun e => h4 (e ▸ h1)
  have a2 : s(u, v) ≠ s(v, y) := fun e => h5 (e ▸ h1)
  have a3 : s(x, y) ≠ s(u, x) := fun e => h4 (e ▸ h2)
  have a4 : s(x, y) ≠ s(v, y) := fun e => h5 (e ▸ h2)
  refine ⟨u, x, v, y, by simp, by simp, h6, by simp [a1, a2], by simp [a3, a4], h3, ?_⟩
  ext e
  simp only [mem_union, mem_sdiff, mem_insert, mem_singleton]
  grind

/-- The replacement of three loops by a triangle keeps every degree. -/
theorem nish_loopsToTriangle_degree (h : LoopsToTriangle G H) (i : V) :
    degree H i = degree G i := by
  obtain ⟨u, v, w, huv, hvw, hwu, h1, h2, h3, h4, h5, h6, rfl⟩ := h
  refine nish_degree_replace (by simp [insert_subset_iff, h1, h2, h3]) (by simp [h4, h5, h6]) i ?_
  rw [sum_insert (by simp [huv, hwu.symm]), sum_pair (by simp [hvw]),
    sum_insert (by simp [huv, hwu.symm, hvw]), sum_pair (by simp [huv.symm, hvw])]
  simp only [nish_count_mk]
  omega

end Swaps

end External.Nishimura2018
