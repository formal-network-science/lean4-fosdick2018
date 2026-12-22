module

public import Fosdick2018.Graph.Swaps

/-! # Paths of double edge swaps

Swaps that stay in a space, the lift of a vertex-labeled swap to the stub-labeled graphs, and the
edges that two graphs with the same degrees do not share. -/

@[expose] public section

open Finset

namespace Fosdick2018

section Paths

variable {α : Type*} [DecidableEq α] {S : Finset (LoopyMultigraph α)} {G H K : LoopyMultigraph α}

theorem SwapsWithin.mem (h : SwapsWithin S G H) (hG : G ∈ S) : H ∈ S := by
  induction h with
  | refl => exact hG
  | tail _ h _ => exact h.2

theorem SwapsWithin.symm (h : SwapsWithin S G H) (hG : G ∈ S) : SwapsWithin S H G := by
  induction h with
  | refl => exact .refl
  | tail h1 h2 ih => exact .head ⟨h2.1.symm, SwapsWithin.mem h1 hG⟩ ih

theorem SwapsWithin.mono {T : Finset (LoopyMultigraph α)} (hST : S ⊆ T) (h : SwapsWithin S G H) :
    SwapsWithin T G H :=
  Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, hST h.2⟩) _ _ h

theorem SwapsWithin.degree_eq (h : SwapsWithin S G H) (i : α) : degree H i = degree G i := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact (h.1.degree_eq i).trans ih

theorem exists_mem_of_degree_pos {i : α} (h : 0 < degree G i) : ∃ j, s(i, j) ∈ G := by
  obtain ⟨n, hn, h0⟩ : ∃ n ∈ G.map fun e => e.toMultiset.count i, n ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h.ne' (Multiset.sum_eq_zero hc)
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hn
  rw [Multiset.count_ne_zero] at h0
  obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.1 (Sym2.mem_toMultiset.1 h0)
  exact ⟨j, he⟩

theorem degree_pos_of_mem {i j : α} (h : s(i, j) ∈ G) : 0 < degree G i := by
  refine lt_of_lt_of_le ?_ (degree_mono (Multiset.singleton_le.2 h) i)
  rw [degree_singleton, count_toMultiset_mk, ite_eq_left rfl]; omega

theorem degree_erase {i j : α} (h : s(i, j) ∈ G) (hij : i ≠ j) :
    degree (G.erase s(i, j)) i + 1 = degree G i := by
  conv_rhs => rw [← Multiset.cons_erase h, degree_cons, count_toMultiset_mk]
  simp [hij]; ring

/-! ### The edges that two graphs do not share -/

theorem sub_add_inter (G H : LoopyMultigraph α) : (G - H) + G ∩ H = G := by
  ext e
  rw [Multiset.count_add, Multiset.count_sub, Multiset.count_inter]
  omega

/-- Two graphs with the same degrees have the same degrees outside of their common edges. -/
theorem degree_sub_eq (h : ∀ i, degree G i = degree H i) (i : α) :
    degree (G - H) i = degree (H - G) i := by
  have h1 := congrArg (degree · i) (sub_add_inter G H)
  have h2 := congrArg (degree · i) (sub_add_inter H G)
  simp only [degree_add, Multiset.inter_comm H G] at h1 h2
  have := h i
  omega

theorem notMem_sub_of_mem {e : Sym2 α} (h : e ∈ G - H) : e ∉ H - G := by
  rw [← Multiset.count_pos, Multiset.count_sub] at h ⊢
  omega

/-- When the graphs `G` and `H` with the same number of edges are not equal, `H` has an edge that
`G` does not. -/
theorem exists_mem_sub (hc : G.card = H.card) (h : G ≠ H) : ∃ e, e ∈ H - G := by
  refine Multiset.exists_mem_of_ne_zero fun h0 => h ?_
  rw [tsub_eq_zero_iff_le] at h0
  exact (Multiset.eq_of_le_of_card_le h0 hc.le).symm

/-- For an edge `(u,v)` of `H` that `G` does not have, `G` has two edges `(u,x)` and `(v,y)` that
`H` does not have. -/
theorem exists_pair_le_sub (hd : ∀ i, degree G i = degree H i) {u v : α} (h : s(u, v) ∈ H - G) :
    ∃ x y, {s(u, x), s(v, y)} ≤ G - H := by
  have hu := degree_sub_eq hd u
  have hv := degree_sub_eq hd v
  have hn : s(u, v) ∉ G - H := notMem_sub_of_mem h
  by_cases huv : u = v
  · subst huv
    have h2 : 2 ≤ degree (H - G) u := by
      refine le_trans ?_ (degree_mono (Multiset.singleton_le.2 h) u)
      simp [count_toMultiset_mk]
    obtain ⟨x, hx⟩ := exists_mem_of_degree_pos (G := G - H) (i := u) (by omega)
    have hux : u ≠ x := by rintro rfl; exact hn hx
    have := degree_erase hx hux
    obtain ⟨y, hy⟩ := exists_mem_of_degree_pos (G := (G - H).erase s(u, x)) (i := u) (by omega)
    exact ⟨x, y, pair_le_iff.2 ⟨hx, hy⟩⟩
  · obtain ⟨x, hx⟩ := exists_mem_of_degree_pos (G := G - H) (i := u)
      (hu ▸ degree_pos_of_mem h)
    obtain ⟨y, hy⟩ := exists_mem_of_degree_pos (G := G - H) (i := v)
      (hv ▸ degree_pos_of_mem (Sym2.eq_swap ▸ h))
    refine ⟨x, y, pair_le_iff.2 ⟨hx, (Multiset.mem_erase_of_ne fun he => ?_).2 hy⟩⟩
    rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact huv h1.symm
    · subst h1; exact hn hx

/-- A swap of edges that `H` does not have, which makes an edge that `H` has and `G` does not,
brings `G` closer to `H`. -/
theorem card_inter_lt {u v x y : α} (h : s(u, v) ∈ H - G) (hP : {s(u, x), s(v, y)} ≤ G - H) :
    (G ∩ H).card < (swap G u x v y ∩ H).card := by
  refine lt_of_lt_of_le (Nat.lt_succ_self _) ?_
  rw [Nat.succ_eq_add_one, ← Multiset.card_cons s(u, v)]
  refine Multiset.card_le_card (Multiset.le_inter ?_ ?_)
  · have h1 : G ∩ H ≤ G - {s(u, x), s(v, y)} := by
      refine (le_tsub_iff_left (hP.trans tsub_le_self)).2 ?_
      calc {s(u, x), s(v, y)} + G ∩ H ≤ (G - H) + G ∩ H := by gcongr
        _ = G := sub_add_inter G H
    rw [swap, show ({s(u, v), s(x, y)} : LoopyMultigraph α) = s(u, v) ::ₘ {s(x, y)} from rfl,
      Multiset.add_cons]
    exact Multiset.cons_le_cons _ (h1.trans (Multiset.le_add_right _ _))
  · have h2 : (H - G) + G ∩ H = H := by rw [Multiset.inter_comm, sub_add_inter]
    calc s(u, v) ::ₘ (G ∩ H) = {s(u, v)} + G ∩ H := rfl
      _ ≤ (H - G) + G ∩ H := by gcongr; exact Multiset.singleton_le.2 h
      _ = H := h2

end Paths

/-! ### Vertices joined by a path of edges -/

section Joined

variable {W : Type*} {G H : LoopyMultigraph W} {i j : W}

theorem joined_symm (h : Joined G i j) : Joined G j i := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact .head (Sym2.eq_swap ▸ hab) ih

/-- When `H` joins the ends of every edge of `G`, it joins the vertices that `G` joins. -/
theorem joined_of_edges (h : ∀ a b, s(a, b) ∈ G → Joined H a b) (hij : Joined G i j) :
    Joined H i j := by
  induction hij with
  | refl => exact .refl
  | tail _ hab ih => exact ih.trans (h _ _ hab)

end Joined

end Fosdick2018
