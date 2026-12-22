module

public import Fosdick2018.Graph.Paths

/-! # Listing the graphs with a small degree sequence

`listGraphs m k` computes the loopy multigraphs with `m` edges and the degree sequence `k` on `Fin
n`: the first vertex of positive degree has an edge to some vertex, and the other edges have the
degrees that remain. `vertexSpace_eq_filter` turns a statement on the space of a given small degree
sequence into one that `decide` checks. -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {n : ℕ}

/-- The loopy multigraphs with `m` edges and the degree sequence `k`. -/
def listGraphs : ℕ → (Fin n → ℕ) → Finset (LoopyMultigraph (Fin n))
  | 0, k => if ∀ i, k i = 0 then {0} else ∅
  | m + 1, k =>
    match (List.finRange n).find? fun i => 0 < k i with
    | none => ∅
    | some i => univ.biUnion fun j =>
      if ∀ l, (s(i, j) : Sym2 (Fin n)).toMultiset.count l ≤ k l then
        (listGraphs m fun l => k l - (s(i, j) : Sym2 (Fin n)).toMultiset.count l).image
          (s(i, j) ::ₘ ·)
      else ∅

theorem mem_listGraphs {m : ℕ} {k : Fin n → ℕ} {G : LoopyMultigraph (Fin n)} :
    G ∈ listGraphs m k ↔ (∀ i, degree G i = k i) ∧ G.card = m := by
  induction m generalizing k G with
  | zero =>
    rw [listGraphs, Multiset.card_eq_zero]
    constructor
    · intro h
      split_ifs at h with h0
      · rw [mem_singleton] at h
        subst h
        exact ⟨fun i => (h0 i).symm, rfl⟩
      · exact absurd h (notMem_empty _)
    · rintro ⟨h, rfl⟩
      rw [ite_eq_left (show ∀ i, k i = 0 from fun i => (h i).symm), mem_singleton]
  | succ m ih =>
    rw [listGraphs]
    split
    · rename_i hnone
      rw [List.find?_eq_none] at hnone
      constructor
      · exact fun h => absurd h (notMem_empty _)
      · rintro ⟨h, hc⟩
        have h0 := sum_degree G
        rw [sum_eq_zero fun i _ => by
          have := hnone i (List.mem_finRange i)
          rw [h]; simpa using this, hc] at h0
        omega
    · rename_i i hi
      have hki : 0 < k i := by simpa using List.find?_some hi
      simp only [mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨j, hj⟩
        split_ifs at hj with hle
        · obtain ⟨G', hG', rfl⟩ := mem_image.1 hj
          obtain ⟨h1, h2⟩ := ih.1 hG'
          refine ⟨fun l => ?_, by rw [Multiset.card_cons, h2]⟩
          rw [degree_cons, h1]
          exact Nat.add_sub_cancel' (hle l)
        · exact absurd hj (notMem_empty _)
      · rintro ⟨h, hc⟩
        obtain ⟨j, hj⟩ := exists_mem_of_degree_pos (G := G) (i := i) (by rw [h]; exact hki)
        refine ⟨j, ?_⟩
        have hdeg : ∀ l, (s(i, j) : Sym2 (Fin n)).toMultiset.count l +
            degree (G.erase s(i, j)) l = k l := fun l => by
          rw [← degree_cons, Multiset.cons_erase hj, h]
        rw [ite_eq_left fun l => (Nat.le_add_right _ _).trans (hdeg l).le]
        refine mem_image.2 ⟨G.erase s(i, j), ih.2 ⟨fun l => ?_, ?_⟩, Multiset.cons_erase hj⟩
        · exact Nat.eq_sub_of_add_eq' (hdeg l)
        · rw [Multiset.card_erase_of_mem hj, hc]; rfl

theorem vertexSpace_eq_filter (κ : Kind) (k : Fin n → ℕ) :
    vertexSpace κ k = {G ∈ listGraphs (numEdges k) k | κ.Allows G} := by
  ext G
  rw [mem_vertexSpace, mem_filter, mem_listGraphs]
  exact ⟨fun h => ⟨⟨h.1, card_eq_numEdges h.1⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

theorem vertexSpace_loopyMultigraph_eq (k : Fin n → ℕ) :
    vertexSpace .loopyMultigraph k = listGraphs (numEdges k) k := by
  rw [vertexSpace_eq_filter, filter_true_of_mem fun G _ => allows_loopyMultigraph G]

end Fosdick2018
