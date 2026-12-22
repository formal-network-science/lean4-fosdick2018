module

public import Fosdick2018.External.Nishimura2018.Basic
public import Peixoto2012.External.Taylor1981.Basic

/-! # Double edge swaps and triangle-loop swaps connect the loopy graphs -/

@[expose] public section

open Finset
open scoped symmDiff

namespace External.Nishimura2018

variable {V : Type*} [DecidableEq V]

/-! ### Graphs with the same self-loops -/

section SameLoops

variable [Fintype V]

open Classical in
/-- The loopy graph with the edges of the simple graph `A` and the self-loops `D`. -/
noncomputable def nish_addLoops (D : Finset (Sym2 V)) (A : SimpleGraph V) : Finset (Sym2 V) :=
  ({e | e ∈ A.edgeSet} : Finset (Sym2 V)) ∪ D

theorem nish_mk_mem_addLoops {D : Finset (Sym2 V)} {A : SimpleGraph V} {i j : V} :
    s(i, j) ∈ nish_addLoops D A ↔ A.Adj i j ∨ s(i, j) ∈ D := by
  simp [nish_addLoops]

/-- A switching of simple graphs is a double edge swap of the graphs with added self-loops. -/
theorem nish_doubleSwap_of_switchStep {D : Finset (Sym2 V)} (hD : ∀ e ∈ D, e.IsDiag)
    {A B : SimpleGraph V} (h : External.Taylor1981.SwitchStep A B) :
    DoubleSwap (nish_addLoops D A) (nish_addLoops D B) := by
  obtain ⟨u, v, x, y, h⟩ := h
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := External.Taylor1981.samp_isSwitching_ne h
  have hadj := External.Taylor1981.samp_isSwitching_adj h
  obtain ⟨huv, hxy, -, -, huy, hxv, hne, -⟩ := h
  have hD' : ∀ {a b : V}, a ≠ b → s(a, b) ∉ D := fun hab hmem => hab (hD _ hmem)
  have hvx : ¬ A.Adj v x := fun e => hxv e.symm
  refine ⟨u, v, y, x, nish_mk_mem_addLoops.2 (.inl huv), nish_mk_mem_addLoops.2 (.inl hxy.symm),
    by rwa [Sym2.eq_swap (a := y)], ?_, ?_, by simp [n1, n2], ?_⟩
  · simp [nish_mk_mem_addLoops, huy, hD' n3]
  · simp [nish_mk_mem_addLoops, hvx, hD' n4]
  · ext e
    induction e using Sym2.ind with
    | _ i j =>
      have e1 : s(i, j) ∈ D → s(i, j) ≠ s(u, v) := fun hm he => hD' n1 (he ▸ hm)
      have e2 : s(i, j) ∈ D → s(i, j) ≠ s(x, y) := fun hm he => hD' n6 (he ▸ hm)
      simp only [mem_union, mem_sdiff, mem_insert, mem_singleton, nish_mk_mem_addLoops, hadj,
        Sym2.eq_swap (a := y) (b := x), Sym2.eq_swap (a := v) (b := x)]
      tauto

/-- Two loopy graphs with the same degrees and the same self-loops are joined by double edge swaps:
their other edges are joined by switchings (Taylor's theorem). -/
theorem nish_connected_of_loops {G H : Finset (Sym2 V)} (h : ∀ i, degree G i = degree H i)
    (hloop : ∀ i, s(i, i) ∈ G ↔ s(i, i) ∈ H) : Relation.ReflTransGen DoubleSwap G H := by
  classical
  set D : Finset (Sym2 V) := {e ∈ G | e.IsDiag} with hD
  have key : ∀ K : Finset (Sym2 V), (∀ i, s(i, i) ∈ K ↔ s(i, i) ∈ G) →
      nish_addLoops D (SimpleGraph.fromEdgeSet (K : Set (Sym2 V))) = K := by
    intro K hK
    ext e
    induction e using Sym2.ind with
    | _ i j =>
      rw [nish_mk_mem_addLoops, SimpleGraph.fromEdgeSet_adj, hD, mem_filter, Sym2.mk_isDiag_iff,
        mem_coe]
      by_cases hij : i = j
      · subst hij
        simp [hK]
      · simp [hij]
  have hcard : ∀ (K : Finset (Sym2 V)) (i : V),
      Nat.card ((SimpleGraph.fromEdgeSet (K : Set (Sym2 V))).neighborSet i) =
        #((nish_nbr K i).erase i) := by
    intro K i
    rw [← Nat.subtype_card ((nish_nbr K i).erase i) fun j => ?_]
    rw [mem_erase, nish_mem_nbr, SimpleGraph.mem_neighborSet, SimpleGraph.fromEdgeSet_adj, mem_coe,
      and_comm, ne_comm]
  have hdeg : ∀ (K : Finset (Sym2 V)) (i : V),
      degree K i = #((nish_nbr K i).erase i) + if s(i, i) ∈ K then 2 else 0 := by
    intro K i
    rw [nish_degree_eq]
    by_cases hi : s(i, i) ∈ K
    · have := card_erase_add_one (nish_mem_nbr.2 hi)
      simp only [hi, ite_true]
      omega
    · rw [erase_eq_of_notMem fun e => hi (nish_mem_nbr.1 e)]
      simp [hi]
  have hpath := External.Taylor1981.switching_connected
    (SimpleGraph.fromEdgeSet (G : Set (Sym2 V))) (SimpleGraph.fromEdgeSet (H : Set (Sym2 V)))
    fun i => by
      have h1 := h i
      rw [hdeg, hdeg] at h1
      rw [hcard, hcard]
      simp only [hloop i] at h1
      omega
  have hlift := hpath.lift (nish_addLoops D) fun A B hAB =>
    nish_doubleSwap_of_switchStep (fun e he => (mem_filter.1 he).2) hAB
  rwa [Function.onFun, key G fun _ => Iff.rfl, key H fun i => (hloop i).symm] at hlift

end SameLoops

/-! ### One swap that brings two graphs closer -/

/-- A set that loses the elements of `D` and gains at most those of `E` becomes smaller when `E` is
smaller than `D`. -/
theorem nish_card_lt {α : Type*} [DecidableEq α] {S T D E : Finset α} (hD : D ⊆ S)
    (hT : T ⊆ (S \ D) ∪ E) (hc : #E < #D) : #T < #S := by
  have h1 := (card_le_card hT).trans (card_union_le _ _)
  have h2 := card_sdiff_add_card_eq_card hD
  omega

/-- If the self-loop `v` is in `G` and not in `H`, one swap in `G` or in `H` makes the symmetric
difference of the two graphs smaller. -/
theorem nish_closer [Fintype V] {G H : Finset (Sym2 V)} (h : ∀ i, degree G i = degree H i) {v : V}
    (hvG : s(v, v) ∈ G) (hvH : s(v, v) ∉ H) :
    (∃ G', (DoubleSwap G G' ∨ LoopsToTriangle G G') ∧ #(G' ∆ H) < #(G ∆ H)) ∨
      ∃ H', DoubleSwap H H' ∧ #(G ∆ H') < #(G ∆ H) := by
  by_contra hcon
  rw [not_or, not_exists, not_exists] at hcon
  obtain ⟨hG, hH⟩ := hcon
  -- the neighbors of `v` in `H` and not in `G`, and those in `G` and not in `H`
  set K := nish_nbr H v \ nish_nbr G v with hK
  set A := nish_nbr G v \ nish_nbr H v with hA
  have memK : ∀ {x}, x ∈ K ↔ s(v, x) ∈ H ∧ s(v, x) ∉ G := by
    intro x
    rw [hK, mem_sdiff, nish_mem_nbr, nish_mem_nbr]
  have memA : ∀ {x}, x ∈ A ↔ s(v, x) ∈ G ∧ s(v, x) ∉ H := by
    intro x
    rw [hA, mem_sdiff, nish_mem_nbr, nish_mem_nbr]
  have hsplit : ∀ i, #(nish_nbr G i) + #(nish_nbr H i \ nish_nbr G i) =
      #(nish_nbr H i) + #(nish_nbr G i \ nish_nbr H i) := by
    intro i
    rw [← card_union_of_disjoint disjoint_sdiff, ← card_union_of_disjoint disjoint_sdiff,
      union_sdiff_self_eq_union, union_sdiff_self_eq_union, union_comm]
  have hcardK : #K = #A + 1 := by
    have h1 := hsplit v
    rw [← hK, ← hA] at h1
    have h2 := h v
    rw [nish_degree_eq, nish_degree_eq] at h2
    simp only [hvG, hvH, ite_true, ite_false] at h2
    omega
  have hvA : v ∈ A := memA.2 ⟨hvG, hvH⟩
  have hneK : ∀ {x}, x ∈ K → v ≠ x := by
    rintro x hx rfl
    exact hvH (memK.1 hx).1
  -- two such neighbors of `v` in `H` are joined in `H` and not in `G`
  have fact1 : ∀ {x y}, x ∈ K → y ∈ K → x ≠ y → s(x, y) ∈ H ∧ s(x, y) ∉ G := by
    intro x y hx hy hxy
    have hvx := hneK hx
    have hvy := hneK hy
    rw [memK] at hx hy
    have hD : ({s(v, v), s(v, x), s(v, y)} : Finset (Sym2 V)) ⊆ G ∆ H := by
      simp [insert_subset_iff, mem_symmDiff, hvG, hvH, hx, hy]
    have hDc : #({s(x, y)} : Finset (Sym2 V)) <
        #({s(v, v), s(v, x), s(v, y)} : Finset (Sym2 V)) := by
      rw [card_singleton, card_insert_of_notMem (by simp [hvx, hvy]),
        card_pair (by simp [hxy, hvx.symm])]
      omega
    by_contra hn
    by_cases hxyH : s(x, y) ∈ H
    · have hxyG : s(x, y) ∈ G := by
        by_contra hxyG
        exact hn ⟨hxyH, hxyG⟩
      refine hG _ ⟨.inl ⟨v, v, x, y, hvG, hxyG, by simp [hvx, hvy], hx.2, hy.2,
        by simp [hxy, hvx.symm], rfl⟩, nish_card_lt hD (fun e he => ?_) hDc⟩
      simp only [mem_symmDiff, mem_union, mem_sdiff, mem_insert, mem_singleton] at he ⊢
      grind
    · refine hH _ ⟨⟨v, x, v, y, hx.1, hy.1, by simp [hxy, hvx.symm], hvH, hxyH,
        by simp [hvx, hvy], rfl⟩, nish_card_lt hD (fun e he => ?_) hDc⟩
      simp only [mem_symmDiff, mem_union, mem_sdiff, mem_insert, mem_singleton] at he ⊢
      grind
  -- each of them has a self-loop in `G`
  have fact2 : ∀ {x}, x ∈ K → s(x, x) ∈ G := by
    intro x hx
    by_contra hxx
    have hvx := hneK hx
    have hx' := memK.1 hx
    have hsub : nish_nbr G x \ nish_nbr H x ⊆ A.erase v := by
      intro a ha
      rw [mem_sdiff, nish_mem_nbr, nish_mem_nbr] at ha
      have hax : a ≠ x := by
        rintro rfl
        exact hxx ha.1
      have hav : a ≠ v := by
        rintro rfl
        exact hx'.2 (Sym2.eq_swap ▸ ha.1)
      refine mem_erase.2 ⟨hav, memA.2 ?_⟩
      have hD : ({s(v, v), s(v, x), s(x, a)} : Finset (Sym2 V)) ⊆ G ∆ H := by
        simp [insert_subset_iff, mem_symmDiff, hvG, hvH, hx', ha]
      have hDc : #({s(v, a)} : Finset (Sym2 V)) <
          #({s(v, v), s(v, x), s(x, a)} : Finset (Sym2 V)) := by
        rw [card_singleton, card_insert_of_notMem (by simp [hvx, hav.symm]),
          card_pair (by simp [hvx, hav.symm])]
        omega
      by_contra hn
      by_cases hvaG : s(v, a) ∈ G
      · have hvaH : s(v, a) ∈ H := by
          by_contra hvaH
          exact hn ⟨hvaG, hvaH⟩
        refine hH _ ⟨⟨v, x, v, a, hx'.1, hvaH, by simp [hax.symm, hvx.symm], hvH, ha.2,
          by simp [hvx, hav.symm], rfl⟩, nish_card_lt hD (fun e he => ?_) hDc⟩
        simp only [mem_symmDiff, mem_union, mem_sdiff, mem_insert, mem_singleton] at he ⊢
        grind
      · refine hG _ ⟨.inl ⟨v, v, x, a, hvG, ha.1, by simp [hvx, hav.symm], hx'.2, hvaG,
          by simp [hax.symm, hvx.symm], rfl⟩, nish_card_lt hD (fun e he => ?_) hDc⟩
        simp only [mem_symmDiff, mem_union, mem_sdiff, mem_insert, mem_singleton] at he ⊢
        grind
    have hsup : insert v (K.erase x) ⊆ nish_nbr H x \ nish_nbr G x := by
      intro a ha
      rw [mem_sdiff, nish_mem_nbr, nish_mem_nbr]
      rcases mem_insert.1 ha with rfl | ha
      · rwa [Sym2.eq_swap]
      · exact fact1 hx (mem_of_mem_erase ha) (ne_of_mem_erase ha).symm
    have h1 := card_le_card hsub
    have h2 := card_le_card hsup
    rw [card_erase_of_mem hvA] at h1
    rw [card_insert_of_notMem fun hv => hneK (mem_of_mem_erase hv) rfl, card_erase_of_mem hx] at h2
    have h3 := hsplit x
    have h4 := h x
    rw [nish_degree_eq, nish_degree_eq] at h4
    simp only [hxx, ite_false] at h4
    have h5 : 0 < #A := card_pos.2 ⟨v, hvA⟩
    omega
  -- so `v` and two of them have self-loops in `G`, which a triangle-loop swap replaces
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < #K by
    have : 0 < #A := card_pos.2 ⟨v, hvA⟩
    omega)
  have hvx := hneK hx
  have hvy := hneK hy
  have hxyGH := fact1 hx hy hxy
  have hx' := memK.1 hx
  have hy' := memK.1 hy
  refine hG _ ⟨.inr ⟨v, x, y, hvx, hxy, hvy.symm, hvG, fact2 hx, fact2 hy, hx'.2, hxyGH.2,
    fun e => hy'.2 (Sym2.eq_swap ▸ e), rfl⟩,
    nish_card_lt (D := {s(v, v), s(v, x), s(v, y), s(x, y)}) (E := {s(x, x), s(y, y)}) ?_
      (fun e he => ?_) ?_⟩
  · simp [insert_subset_iff, mem_symmDiff, hvG, hvH, hx', hy', hxyGH]
  · simp only [mem_symmDiff, mem_union, mem_sdiff, mem_insert, mem_singleton,
      Sym2.eq_swap (a := y) (b := v)] at he ⊢
    grind
  · rw [card_pair (by simp [hxy]), card_insert_of_notMem (by simp [hvx, hvy]),
      card_insert_of_notMem (by simp [hvx, hvy, hxy]), card_pair (by simp [hvx, hxy.symm])]
    omega

/-- For every degree sequence, any loopy graph is transformed into any other by double edge swaps
and triangle-loop swaps.

Proof: an exchange argument of this formalization, by induction on the size of the symmetric
difference of the two graphs (the source derives the statement from its classification of the
graphs with the most self-loops). When the graphs have the same self-loops, it is Taylor's theorem
on simple graphs. Otherwise let the self-loop `v` be in `G` and not in `H`, and let `K` be the set
of the neighbors of `v` in `H` and not in `G`; it is larger by one than the set of those in `G` and
not in `H`, `v` included. Unless a double edge swap at `v` in one of the graphs brings them closer,
two vertices of `K` are joined in `H` and not in `G`, and a vertex `x` of `K` without a self-loop
in `G` has all its neighbors in `G` and not in `H` in common with `v`, too few for its degree. So
`v` and two vertices of `K` have self-loops in `G`, and a triangle-loop swap in `G` brings the
graphs closer. -/
theorem connected_tripleSwaps [Fintype V] {G H : Finset (Sym2 V)}
    (h : ∀ i, degree G i = degree H i) :
    Relation.ReflTransGen (fun A B => DoubleSwap A B ∨ TriangleLoopSwap A B) G H := by
  have hsymm : ∀ {A B : Finset (Sym2 V)}, (DoubleSwap A B ∨ TriangleLoopSwap A B) →
      DoubleSwap B A ∨ TriangleLoopSwap B A := fun h =>
    h.imp nish_doubleSwap_symm Or.symm
  have hdeg : ∀ {A B : Finset (Sym2 V)}, (DoubleSwap A B ∨ LoopsToTriangle A B) →
      ∀ i, degree B i = degree A i := fun h i =>
    h.elim (nish_doubleSwap_degree · i) (nish_loopsToTriangle_degree · i)
  obtain ⟨n, hn⟩ : ∃ n, #(G ∆ H) = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing G H with
  | _ n ih =>
  by_cases h1 : ∃ v, s(v, v) ∈ G ∧ s(v, v) ∉ H
  · obtain ⟨v, hvG, hvH⟩ := h1
    rcases nish_closer h hvG hvH with ⟨G', hs, hlt⟩ | ⟨H', hs, hlt⟩
    · exact .head (hs.imp_right .inl) (ih _ (hn ▸ hlt) (fun i => (hdeg hs i).trans (h i)) rfl)
    · exact (ih _ (hn ▸ hlt) (fun i => (h i).trans (hdeg (.inl hs) i).symm) rfl).tail
        (hsymm (.inl hs))
  by_cases h2 : ∃ v, s(v, v) ∈ H ∧ s(v, v) ∉ G
  · obtain ⟨v, hvH, hvG⟩ := h2
    rcases nish_closer (fun i => (h i).symm) hvH hvG with ⟨H', hs, hlt⟩ | ⟨G', hs, hlt⟩
    · rw [symmDiff_comm, symmDiff_comm H] at hlt
      exact (ih _ (hn ▸ hlt) (fun i => (h i).trans (hdeg hs i).symm) rfl).tail
        (hsymm (hs.imp_right .inl))
    · rw [symmDiff_comm, symmDiff_comm H] at hlt
      exact .head (.inl hs) (ih _ (hn ▸ hlt) (fun i => (hdeg (.inl hs) i).trans (h i)) rfl)
  · refine Relation.ReflTransGen.mono (fun _ _ => Or.inl) _ _
      (nish_connected_of_loops h fun i => ?_)
    exact ⟨fun hi => by_contra fun hi' => h1 ⟨i, hi, hi'⟩,
      fun hi => by_contra fun hi' => h2 ⟨i, hi, hi'⟩⟩

end External.Nishimura2018
