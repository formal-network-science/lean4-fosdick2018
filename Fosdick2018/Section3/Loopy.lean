module

public import Fosdick2018.Section2.Algorithm3
public import Fosdick2018.Section2.Remarks
public import Fosdick2018.Section3.LoopyGraph
public import Fosdick2018.Graph.SimpleGraph
public import Fosdick2018.External.Nishimura2018.DoubleSwaps

/-! # Section 3.2: loopy graphs -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

theorem vertexSpace_simple_subset_loopy (k : V → ℕ) :
    vertexSpace .simple k ⊆ vertexSpace .loopy k := fun _ hG =>
  mem_vertexSpace.2 ⟨(mem_vertexSpace.1 hG).1,
    allows_loopy.2 (allows_simple.1 (mem_vertexSpace.1 hG).2).2⟩

theorem stubSpace_nonempty {κ : Kind} (h : (vertexSpace κ k).Nonempty) :
    (stubSpace κ k).Nonempty := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨E, hE, rfl⟩ := exists_unlabel (mem_vertexSpace.1 hG).1
  exact ⟨E, mem_stubSpace.2 ⟨hE, (mem_vertexSpace.1 hG).2⟩⟩

/-- An edge between two vertex-labeled graphs is a double edge swap. -/
theorem isSwap_of_vertexGraphOfGraphs_pos {S : Finset (LoopyMultigraph V)} {A B : S} (hne : A ≠ B)
    (h : 0 < vertexGraphOfGraphs k S A B) : IsSwap A.1 B.1 := by
  rw [vertexGraphOfGraphs_apply_of_ne hne] at h
  obtain ⟨E, hE, h1⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  obtain ⟨F, hF⟩ := Set.nonempty_of_ncard_ne_zero h1
  have h3 := (id hF : _ ∧ _).1.unlabel
  rwa [(mem_filter.1 hE).2, (id hF : _ ∧ _).2] at h3

/-- The graph of the stub-labeled graphs of a space is strongly connected if and only if the graph
of its vertex-labeled graphs is. -/
theorem stronglyConnected_stubLabeled_iff_vertex {S : Finset (LoopyMultigraph V)}
    (hS : S ⊆ vertexSpace .loopyMultigraph k) :
    StronglyConnected (graphOfGraphs (stubLabeled k S)) ↔
      StronglyConnected (vertexGraphOfGraphs k S) := by
  refine ⟨stronglyConnected_vertexGraphOfGraphs hS, fun h => ?_⟩
  refine (stronglyConnected_stubLabeled_iff hS).2 fun G hG H hH => ?_
  have key : ∀ F : S, Relation.ReflTransGen (fun a b => 0 < vertexGraphOfGraphs k S a b) ⟨G, hG⟩ F →
      SwapsWithin S G F := by
    intro F hF
    induction hF with
    | refl => exact .refl
    | @tail A B _ hAB ih =>
      by_cases hne : A = B
      · exact hne ▸ ih
      · exact ih.tail ⟨isSwap_of_vertexGraphOfGraphs_pos hne hAB, B.2⟩
  exact key ⟨H, hH⟩ (h _ _)

/-- A space with a graph all of whose swaps leave it unchanged or leave the space, and with another
graph, is not connected. -/
theorem not_stronglyConnected_of_isolated {S : Finset (LoopyMultigraph V)}
    {G H : LoopyMultigraph V} (hG : G ∈ S) (hH : H ∈ S) (hne : G ≠ H)
    (h : ∀ F, IsSwap G F → G = F ∨ F ∉ S) :
    ¬ StronglyConnected (vertexGraphOfGraphs k S) := by
  intro hconn
  have key : ∀ F : S, Relation.ReflTransGen (fun a b => 0 < vertexGraphOfGraphs k S a b) ⟨G, hG⟩ F →
      F = ⟨G, hG⟩ := by
    intro F hF
    induction hF with
    | refl => rfl
    | @tail A B _ hAB ih =>
      subst ih
      by_contra hB
      have h2 : IsSwap G B.1 := isSwap_of_vertexGraphOfGraphs_pos (Ne.symm hB) hAB
      exact (h _ h2).elim (fun h3 => hB (Subtype.ext h3.symm)) fun h3 => h3 B.2
  exact hne (Subtype.ext_iff.1 (key ⟨H, hH⟩ (hconn _ _))).symm

/-- **Section 3.2** (`loopy_two_two_two`). The loopy graphs with the degree sequence `{2,2,2}` are
the triangle and the graph of three self-loops. -/
theorem loopy_two_two_two :
    vertexSpace .loopy ![2, 2, 2] =
      {{s(0, 1), s(1, 2), s(2, 0)}, {s(0, 0), s(1, 1), s(2, 2)}} := by
  rw [vertexSpace_eq_filter]
  decide +kernel

/-- **Section 3.2** (`loopy_two_two_two_multiedge`). On both loopy graphs with the degree sequence
`{2,2,2}` every double edge swap that changes the graph creates a multiedge, so that this space of
loopy graphs is not connected, whether stub- or vertex-labeled. -/
theorem not_stronglyConnected_two_two_two :
    (∀ G ∈ vertexSpace .loopy ![2, 2, 2], ∀ H, IsSwap G H → G = H ∨ ¬ H.Nodup) ∧
      ¬ StronglyConnected (vertexGraphOfGraphs ![2, 2, 2] (vertexSpace .loopy ![2, 2, 2])) ∧
      ¬ StronglyConnected (graphOfGraphs (stubSpace .loopy ![2, 2, 2])) := by
  have h1 : ∀ G ∈ vertexSpace .loopy ![2, 2, 2], ∀ H, IsSwap G H → G = H ∨ ¬ H.Nodup := by
    rw [loopy_two_two_two]
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_⟩ <;> rintro H ⟨u, v, x, y, h, rfl⟩ <;> revert u v x y <;> decide +kernel
  have h2 : ¬ StronglyConnected
      (vertexGraphOfGraphs ![2, 2, 2] (vertexSpace .loopy ![2, 2, 2])) := by
    refine not_stronglyConnected_of_isolated
      (G := {s(0, 1), s(1, 2), s(2, 0)}) (H := {s(0, 0), s(1, 1), s(2, 2)})
      (by rw [loopy_two_two_two]; simp) (by rw [loopy_two_two_two]; simp) (by decide) ?_
    intro F hF
    exact (h1 _ (by rw [loopy_two_two_two]; simp) F hF).imp_right fun h h' =>
      h (allows_loopy.1 (mem_vertexSpace.1 h').2)
  exact ⟨h1, h2, fun h => h2 (stronglyConnected_vertexGraphOfGraphs (vertexSpace_subset _ _) h)⟩

/-- **Section 3.2** (`loopy_connected`). The space of loopy graphs is connected for any degree
sequence that can wire a simple graph and whose positive degrees are neither all `2`, the degree
sequence of a cycle, nor all `n - 1`, the degree sequence of a clique, for `n` the number of
positive degrees (Nishimura 2018). The paper does not set aside the vertices of degree zero
(`loopy_disconnected_zero`), and calls the first exception the degree sequence of a path. -/
theorem loopy_connected (hgraph : (vertexSpace .simple k).Nonempty)
    (htwo : ¬ ∀ i, 0 < k i → k i = 2) (hclique : ¬ ∀ i, 0 < k i → k i + 1 = #{j | 0 < k j}) :
    StronglyConnected (graphOfGraphs (stubSpace .loopy k)) ∧
      StronglyConnected (vertexGraphOfGraphs k (vertexSpace .loopy k)) := by
  have key : ∀ G ∈ vertexSpace .loopy k, ∀ H ∈ vertexSpace .loopy k,
      SwapsWithin (vertexSpace .loopy k) G H := by
    intro G hG H hH
    obtain ⟨S, hS⟩ := hgraph
    obtain ⟨hG1, hG2⟩ := mem_vertexSpace.1 hG
    obtain ⟨hH1, hH2⟩ := mem_vertexSpace.1 hH
    obtain ⟨hS1, hS2⟩ := mem_vertexSpace.1 hS
    rw [allows_simple] at hS2
    have hdeg : ∀ i, External.Nishimura2018.degree ⟨G, allows_loopy.1 hG2⟩ i = k i := hG1
    refine (reflTransGen_val (fun _ _ => isSwap_val) (fun h => h.degree_eq)
      (External.Nishimura2018.connected_doubleSwaps (G := ⟨G, allows_loopy.1 hG2⟩)
        (H := ⟨H, allows_loopy.1 hH2⟩) (S := ⟨S, hS2.2⟩) (fun i => (hG1 i).trans (hH1 i).symm)
        hS2.1 (fun i => (hS1 i).trans (hG1 i).symm) ?_ ?_) hG).1
    · simpa only [hdeg] using htwo
    · simpa only [hdeg] using hclique
  have h1 : StronglyConnected (graphOfGraphs (stubSpace .loopy k)) :=
    (stronglyConnected_stubLabeled_iff (vertexSpace_subset _ k)).2 key
  exact ⟨h1, stronglyConnected_vertexGraphOfGraphs (vertexSpace_subset _ k) h1⟩

omit [DecidableEq V] in
theorem mem_pos {i : V} : i ∈ ({j | 0 < k j} : Finset V) ↔ 0 < k i := mem_filter_univ i

/-- In a simple graph a vertex is adjacent only to other vertices of positive degree. -/
theorem lt_card_pos {S : LoopyMultigraph V} (hS : S ∈ vertexSpace .simple k) {i : V}
    (hi : 0 < k i) : k i < #{j | 0 < k j} := by
  classical
  obtain ⟨hS1, hS2⟩ := mem_vertexSpace.1 hS
  obtain ⟨Γ, rfl⟩ := exists_ofSimpleGraph hS2
  rw [← hS1 i, degree_ofSimpleGraph, Nat.card_eq_fintype_card,
    SimpleGraph.card_neighborSet_eq_degree]
  refine card_lt_card ⟨fun j hj => ?_, fun h => ?_⟩
  · have hj' := (SimpleGraph.mem_neighborFinset _ _ _).1 hj
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [← hS1 j]
    exact degree_pos_of_mem (j := i) (mem_ofSimpleGraph.2 hj'.symm)
  · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).1 (h (mem_filter.2 ⟨mem_univ _, hi⟩)))
      (Γ.loopless.irrefl i)

/-- When the positive degrees are all `n - 1`, a simple graph has all the edges between the vertices
of positive degree. -/
theorem mem_of_clique {S : LoopyMultigraph V} (hS : S ∈ vertexSpace .simple k)
    (hc : ∀ i, 0 < k i → k i + 1 = #{j | 0 < k j}) {i j : V} (hi : 0 < k i) (hj : 0 < k j)
    (hij : i ≠ j) : s(i, j) ∈ S := by
  classical
  obtain ⟨hS1, hS2⟩ := mem_vertexSpace.1 hS
  obtain ⟨Γ, rfl⟩ := exists_ofSimpleGraph hS2
  have h1 : Γ.neighborFinset i ⊆ ({j | 0 < k j} : Finset V).erase i := fun l hl => by
    have hl' := (SimpleGraph.mem_neighborFinset _ _ _).1 hl
    refine mem_erase.2 ⟨hl'.ne', mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    rw [← hS1 l]
    exact degree_pos_of_mem (j := i) (mem_ofSimpleGraph.2 hl'.symm)
  have h2 : #(Γ.neighborFinset i) = k i := by
    rw [← hS1 i, degree_ofSimpleGraph, Nat.card_eq_fintype_card,
      SimpleGraph.card_neighborSet_eq_degree]
    rfl
  have h3 := eq_of_subset_of_card_le h1 (by
    rw [card_erase_of_mem (mem_pos.2 hi), h2, ← hc i hi]
    exact le_rfl)
  have h4 : j ∈ Γ.neighborFinset i := by
    rw [h3]; exact mem_erase.2 ⟨hij.symm, mem_filter.2 ⟨mem_univ _, hj⟩⟩
  exact mem_ofSimpleGraph.2 ((SimpleGraph.mem_neighborFinset _ _ _).1 h4)

theorem numEdges_lt_two {S : LoopyMultigraph V} (hS : S ∈ vertexSpace .simple k)
    (h : #{j | 0 < k j} < 3) : numEdges k < 2 := by
  have h1 : ∑ i, k i ≤ #{j | 0 < k j} * (#{j | 0 < k j} - 1) := by
    rw [← sum_filter_add_sum_filter_not univ fun i => 0 < k i, add_comm,
      sum_eq_zero fun i hi => Nat.eq_zero_of_not_pos (mem_filter.1 hi).2, zero_add]
    refine (sum_le_card_nsmul _ _ (#{j | 0 < k j} - 1) fun i hi => ?_).trans_eq (smul_eq_mul _ _)
    exact Nat.le_sub_one_of_lt (lt_card_pos hS (mem_filter.1 hi).2)
  rw [numEdges]
  interval_cases #{j | 0 < k j} <;> omega

/-- When all the positive degrees are two, each swap of the graph of self-loops makes a multiedge.
-/
theorem not_stronglyConnected_of_two {S : LoopyMultigraph V} (hS : S ∈ vertexSpace .simple k)
    (h3 : 3 ≤ #{j | 0 < k j}) (h2 : ∀ i, 0 < k i → k i = 2) :
    ¬ StronglyConnected (vertexGraphOfGraphs k (vertexSpace .loopy k)) := by
  classical
  set L : LoopyMultigraph V := (({j | 0 < k j} : Finset V).val.map fun i => s(i, i)) with hL
  have hmem : ∀ {a b}, s(a, b) ∈ L → a = b := fun {a b} h => by
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h
    rcases Sym2.eq_iff.1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [h1.symm.trans h2, h2.symm.trans h1]
  have hnd : L.Nodup := by
    refine Multiset.Nodup.map (fun i j hij => ?_) (Finset.nodup _)
    rcases Sym2.eq_iff.1 hij with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h1
  have hdeg : ∀ i, degree L i = k i := by
    intro i
    have h1 : degree L i = ∑ j with 0 < k j, if i = j then 2 else 0 := by
      rw [hL, degree, Multiset.map_map]
      refine sum_congr rfl fun j _ => ?_
      rw [Function.comp_apply, count_toMultiset_mk]
      split_ifs <;> rfl
    rw [h1, sum_ite_eq]
    by_cases hi : 0 < k i
    · rw [ite_eq_left (mem_pos.2 hi), h2 i hi]
    · rw [ite_eq_right fun h => hi (mem_pos.1 h), Nat.eq_zero_of_not_pos hi]
  refine not_stronglyConnected_of_isolated (G := L) (H := S)
    (mem_vertexSpace.2 ⟨hdeg, allows_loopy.2 hnd⟩) (vertexSpace_simple_subset_loopy k hS) ?_ ?_
  · intro hLS
    obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < #{j | 0 < k j})
    refine (allows_simple.1 (mem_vertexSpace.1 hS).2).1 s(i, i) ?_ (Sym2.mk_isDiag_iff.2 rfl)
    rw [← hLS]
    exact Multiset.mem_map.2 ⟨i, hi, rfl⟩
  · rintro F ⟨u, v, x, y, h, rfl⟩
    refine .inr fun hF => ?_
    have hF' := allows_loopy.1 (mem_vertexSpace.1 hF).2
    obtain ⟨huv, hxy⟩ := pair_le_iff.1 h
    obtain rfl := hmem huv
    obtain rfl := hmem (Multiset.mem_of_mem_erase hxy)
    have h1 := Multiset.nodup_iff_count_le_one.1 hF' s(u, x)
    rw [swap, Multiset.count_add] at h1
    have h2 : Multiset.count s(u, x) ({s(u, x), s(u, x)} : Multiset (Sym2 V)) = 2 := by simp
    omega

/-- When the positive degrees are all `n - 1`, each swap of the clique makes a multiedge. -/
theorem not_stronglyConnected_of_clique {S : LoopyMultigraph V} (hS : S ∈ vertexSpace .simple k)
    (h3 : 3 ≤ #{j | 0 < k j}) (hc : ∀ i, 0 < k i → k i + 1 = #{j | 0 < k j}) :
    ¬ StronglyConnected (vertexGraphOfGraphs k (vertexSpace .loopy k)) := by
  classical
  obtain ⟨hS1, hS2⟩ := mem_vertexSpace.1 hS
  obtain ⟨hS3, hS4⟩ := allows_simple.1 hS2
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := two_lt_card.1 (show 2 < #{j | 0 < k j} by omega)
  rw [mem_pos] at ha hb hc'
  have hpos : ∀ {i j}, s(i, j) ∈ S → 0 < k i := fun {i j} h => hS1 i ▸ degree_pos_of_mem h
  -- The clique with the triangle `a, b, c` replaced by self-loops.
  have hle : ({s(a, b), s(b, c), s(c, a)} : LoopyMultigraph V) ≤ S := by
    refine (Multiset.le_iff_subset ?_).2 fun e he => ?_
    · simp [hab, hac, hbc, hac.symm, hab.symm]
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      exacts [mem_of_clique hS hc ha hb hab, mem_of_clique hS hc hb hc' hbc,
        mem_of_clique hS hc hc' ha hac.symm]
  have hswap : IsTriangleLoopSwap id S
      (S - {s(a, b), s(b, c), s(c, a)} + {s(a, a), s(b, b), s(c, c)}) :=
    ⟨S - {s(a, b), s(b, c), s(c, a)}, a, a, b, b, c, c, rfl, rfl, rfl, hab, hbc, hac.symm,
      .inr ⟨(Multiset.sub_add_cancel hle).symm, rfl⟩⟩
  refine not_stronglyConnected_of_isolated (G := S)
    (H := S - {s(a, b), s(b, c), s(c, a)} + {s(a, a), s(b, b), s(c, c)})
    (vertexSpace_simple_subset_loopy k hS)
    (mem_vertexSpace.2 ⟨fun i => (hswap.degree_eq i).trans (hS1 i), allows_loopy.2 ?_⟩) ?_ ?_
  · refine Multiset.nodup_add.2 ⟨Multiset.nodup_of_le tsub_le_self hS4, by simp [hab, hac, hbc], ?_⟩
    refine Multiset.disjoint_left.2 fun he he' => hS3 _ (Multiset.mem_of_le tsub_le_self he) ?_
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at he'
    rcases he' with rfl | rfl | rfl <;> exact Sym2.mk_isDiag_iff.2 rfl
  · intro h
    refine hS3 s(a, a) ?_ (Sym2.mk_isDiag_iff.2 rfl)
    rw [h]
    simp
  · rintro F ⟨u, v, x, y, h, rfl⟩
    by_contra hcon
    rw [not_or, not_not] at hcon
    obtain ⟨hne, hF⟩ := hcon
    have hF' := allows_loopy.1 (mem_vertexSpace.1 hF).2
    obtain ⟨hvx, huy⟩ := ne_of_swap_ne h (Ne.symm hne)
    obtain ⟨huv, hxy⟩ := pair_le_iff.1 h
    have hxy' := Multiset.mem_of_mem_erase hxy
    have key : ∀ {u v x y : V}, {s(u, v), s(x, y)} ≤ S → v ≠ x → u ≠ y → u ≠ x →
        ¬ (swap S u v x y).Nodup := by
      intro u v x y h hvx huy hux hnd
      obtain ⟨huv, hxy⟩ := pair_le_iff.1 h
      have h1 := mem_of_clique hS hc (hpos huv) (hpos (Multiset.mem_of_mem_erase hxy)) hux
      have h2 : s(u, x) ∈ S - {s(u, v), s(x, y)} := by
        rw [← Multiset.count_pos, Multiset.count_sub,
          Multiset.count_eq_zero_of_notMem (a := s(u, x))
          (s := {s(u, v), s(x, y)}), Nat.sub_zero, Multiset.count_pos]
        · exact h1
        · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
            Sym2.eq_iff]
          grind
      have h3 := swap_creates_multiedge h2
      have h4 := Multiset.nodup_iff_count_le_one.1 hnd s(u, x)
      rw [weight] at h3
      omega
    by_cases hux : u = x
    · have hvy : v ≠ y := by
        rintro rfl
        subst hux
        have h1 := Multiset.count_le_of_le s(u, v) h
        have h2 := Multiset.nodup_iff_count_le_one.1 hS4 s(u, v)
        simp at h1
        omega
      refine key (u := v) (v := u) (x := y) (y := x) ?_ huy hvx hvy (by rwa [swap_flip])
      rwa [Sym2.eq_swap (a := v), Sym2.eq_swap (a := y)]
    · exact key h hvx huy hux hF'

/-- For at least three positive degrees the two exceptions of the connectivity of the loopy graphs
are necessary, for the vertex-labeled graphs. -/
theorem loopy_disconnected_iff_vertex (hgraph : (vertexSpace .simple k).Nonempty) :
    ¬ StronglyConnected (vertexGraphOfGraphs k (vertexSpace .loopy k)) ↔
      3 ≤ #{j | 0 < k j} ∧
        ((∀ i, 0 < k i → k i = 2) ∨ ∀ i, 0 < k i → k i + 1 = #{j | 0 < k j}) := by
  obtain ⟨S, hS⟩ := hgraph
  constructor
  · intro h
    by_contra hcon
    refine h ?_
    by_cases hex : (∀ i, 0 < k i → k i = 2) ∨ ∀ i, 0 < k i → k i + 1 = #{j | 0 < k j}
    · have hlt : #{j | 0 < k j} < 3 := by
        by_contra h3
        exact hcon ⟨not_lt.1 h3, hex⟩
      have hM : numEdges k < 2 := numEdges_lt_two hS hlt
      have h1 := card_vertexSpace_eq_one (vertexSpace_subset .loopy k) hM
        ⟨S, vertexSpace_simple_subset_loopy k hS⟩
      intro G H
      rw [card_eq_one] at h1
      obtain ⟨A, hA⟩ := h1
      have h2 : ∀ F : vertexSpace .loopy k, F.1 = A := fun F =>
        mem_singleton.1 (hA.le F.2)
      rw [Subtype.ext ((h2 G).trans (h2 H).symm)]
    · rw [not_or] at hex
      exact (loopy_connected ⟨S, hS⟩ hex.1 hex.2).2
  · rintro ⟨h3, h2 | hc⟩
    · exact not_stronglyConnected_of_two hS h3 h2
    · exact not_stronglyConnected_of_clique hS h3 hc

/-- **Section 3.2** (`loopy_exceptions`). For at least three positive degrees the two exceptions are
necessary: these are exactly the degree sequences of simple graphs whose space of loopy graphs is
not connected, whether stub- or vertex-labeled. -/
theorem loopy_disconnected_iff (hgraph : (vertexSpace .simple k).Nonempty) :
    (¬ StronglyConnected (graphOfGraphs (stubSpace .loopy k)) ↔
      3 ≤ #{j | 0 < k j} ∧
        ((∀ i, 0 < k i → k i = 2) ∨ ∀ i, 0 < k i → k i + 1 = #{j | 0 < k j})) ∧
    (¬ StronglyConnected (vertexGraphOfGraphs k (vertexSpace .loopy k)) ↔
      3 ≤ #{j | 0 < k j} ∧
        ((∀ i, 0 < k i → k i = 2) ∨ ∀ i, 0 < k i → k i + 1 = #{j | 0 < k j})) := by
  have hv := loopy_disconnected_iff_vertex hgraph
  refine ⟨?_, hv⟩
  rw [← hv]
  exact not_congr (stronglyConnected_stubLabeled_iff_vertex (vertexSpace_subset _ k))

/-- **Section 3.2** (`loopy_disconnected_zero`). The degree sequence `{2,2,2,0}` can wire a simple
graph and is not constant, and its space of loopy graphs is not connected. -/
theorem loopy_disconnected_zero :
    (vertexSpace .simple ![2, 2, 2, 0]).Nonempty ∧
      ¬ StronglyConnected (graphOfGraphs (stubSpace .loopy ![2, 2, 2, 0])) ∧
      ¬ StronglyConnected
        (vertexGraphOfGraphs ![2, 2, 2, 0] (vertexSpace .loopy ![2, 2, 2, 0])) := by
  have h : (vertexSpace .simple ![2, 2, 2, 0]).Nonempty :=
    ⟨{s(0, 1), s(1, 2), s(2, 0)}, mem_vertexSpace.2 ⟨by decide, allows_simple.2 (by decide)⟩⟩
  have h' := loopy_disconnected_iff h
  exact ⟨h, h'.1.2 ⟨by decide, .inl (by decide)⟩, h'.2.2 ⟨by decide, .inl (by decide)⟩⟩

/-- **Section 3.2** (`loopy_disconnected_nongraphical`). The degree sequences that no simple graph
has may have loopy graphs, and among them there are further exceptions: with the degrees
`{5,3,3,3}` no double edge swap leads from the graph with a self-loop at the first vertex only to
another loopy graph. -/
theorem loopy_disconnected_nongraphical :
    ¬ (vertexSpace .simple ![5, 3, 3, 3]).Nonempty ∧
      ¬ StronglyConnected (graphOfGraphs (stubSpace .loopy ![5, 3, 3, 3])) ∧
      ¬ StronglyConnected
        (vertexGraphOfGraphs ![5, 3, 3, 3] (vertexSpace .loopy ![5, 3, 3, 3])) := by
  have h : ¬ StronglyConnected
      (vertexGraphOfGraphs ![5, 3, 3, 3] (vertexSpace .loopy ![5, 3, 3, 3])) := by
    set G : LoopyMultigraph (Fin 4) :=
      {s(0, 0), s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)}
    set H : LoopyMultigraph (Fin 4) :=
      {s(0, 0), s(0, 1), s(0, 2), s(0, 3), s(1, 1), s(2, 2), s(3, 3)}
    have hG : G ∈ vertexSpace .loopy ![5, 3, 3, 3] := by
      rw [mem_vertexSpace]; decide +kernel
    have hH : H ∈ vertexSpace .loopy ![5, 3, 3, 3] := by
      rw [mem_vertexSpace]; decide +kernel
    have key : ∀ u v x y : Fin 4, {s(u, v), s(x, y)} ≤ G →
        G = swap G u v x y ∨ ¬ Kind.loopy.Allows (swap G u v x y) := by
      decide +kernel
    refine not_stronglyConnected_of_isolated hG hH (by decide +kernel) ?_
    rintro F ⟨u, v, x, y, h, rfl⟩
    exact (key u v x y h).imp_right fun h1 h2 => h1 (mem_vertexSpace.1 h2).2
  refine ⟨?_, fun h' =>
    h ((stronglyConnected_stubLabeled_iff_vertex (vertexSpace_subset _ _)).1 h'), h⟩
  rintro ⟨G, hG⟩
  obtain ⟨hdeg, hs⟩ := mem_vertexSpace.1 hG
  obtain ⟨H, rfl⟩ := exists_ofSimpleGraph hs
  classical
  have h0 := hdeg 0
  rw [degree_ofSimpleGraph, Nat.card_eq_fintype_card, H.card_neighborSet_eq_degree] at h0
  have h1 := H.degree_lt_card_verts 0
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- **Section 5.1, footnote** (`loopy_algorithms`). When the space of loopy graphs is connected
under double edge swaps, because the positive degrees are neither all two nor those of a clique, the
algorithms of Section 2 sample uniformly from it. -/
theorem isUniformSampler_loopy (hgraph : (vertexSpace .simple k).Nonempty)
    (htwo : ¬ ∀ i, 0 < k i → k i = 2) (hclique : ¬ ∀ i, 0 < k i → k i + 1 = #{j | 0 < k j}) :
    IsUniformSampler (algorithm1 (stubSpace .loopy k)) ∧
      IsUniformSampler (algorithm2 (vertexSpace .loopy k)) ∧
      IsUniformSampler (algorithm3 (vertexSpace .loopy k)) := by
  obtain ⟨h1, h2⟩ := loopy_connected hgraph htwo hclique
  have hne : (vertexSpace .loopy k).Nonempty := hgraph.mono (vertexSpace_simple_subset_loopy k)
  exact ⟨isUniformSampler_algorithm1 (stubSpace_subset _ k) (stubSpace_nonempty hne) h1,
    isUniformSampler_algorithm2 (vertexSpace_subset _ k) hne h2,
    isUniformSampler_algorithm3 (vertexSpace_subset _ k) hne h2⟩

/-! ### Triangle-loop swaps -/

/-- **Section 3.2** (`triangle_loop_connected`). Double edge swaps and triangle-loop swaps together
connect the space of loopy graphs, for every degree sequence (Nishimura 2018). -/
theorem triangleLoop_connected {G H : LoopyMultigraph V} (hG : G ∈ vertexSpace .loopy k)
    (hH : H ∈ vertexSpace .loopy k) :
    Relation.ReflTransGen (fun G H => (IsSwap G H ∨ IsTriangleLoopSwap id G H) ∧
      H ∈ vertexSpace .loopy k) G H := by
  obtain ⟨hG1, hG2⟩ := mem_vertexSpace.1 hG
  obtain ⟨hH1, hH2⟩ := mem_vertexSpace.1 hH
  exact (reflTransGen_val (r' := fun G H => IsSwap G H ∨ IsTriangleLoopSwap id G H)
    (fun _ _ h => h.imp isSwap_val isTriangleLoopSwap_val)
    (fun h => h.elim (fun h => h.degree_eq) fun h => h.degree_eq)
    (External.Nishimura2018.connected_tripleSwaps (G := ⟨G, allows_loopy.1 hG2⟩)
      (H := ⟨H, allows_loopy.1 hH2⟩) fun i => (hG1 i).trans (hH1 i).symm) hG).1

/-- The same for the stub-labeled loopy graphs: a path of vertex-labeled graphs lifts to a path of
stub-labeled ones, and double edge swaps join the stub-labeled graphs of one vertex-labeled graph.
-/
theorem triangleLoop_connected_stub {E F : LoopyMultigraph (Stub k)} (hE : E ∈ stubSpace .loopy k)
    (hF : F ∈ stubSpace .loopy k) :
    Relation.ReflTransGen (fun E F => (IsSwap E F ∨ IsTriangleLoopSwap Sigma.fst E F) ∧
      F ∈ stubSpace .loopy k) E F := by
  obtain ⟨hE1, hE2⟩ := mem_stubLabeled.1 hE
  obtain ⟨hF1, hF2⟩ := mem_stubLabeled.1 hF
  have key : ∀ {H}, Relation.ReflTransGen (fun G H => (IsSwap G H ∨ IsTriangleLoopSwap id G H) ∧
      H ∈ vertexSpace .loopy k) (unlabel E) H → ∃ E' ∈ stubSpace .loopy k, unlabel E' = H ∧
      Relation.ReflTransGen (fun E F => (IsSwap E F ∨ IsTriangleLoopSwap Sigma.fst E F) ∧
        F ∈ stubSpace .loopy k) E E' := by
    intro H hH
    induction hH with
    | refl => exact ⟨E, hE, rfl, .refl⟩
    | tail _ h ih =>
      obtain ⟨E', hE', rfl, hpath⟩ := ih
      have h1 := (mem_stubSpace.1 hE').1
      obtain ⟨F', h2, rfl⟩ : ∃ F', (IsSwap E' F' ∨ IsTriangleLoopSwap Sigma.fst E' F') ∧
          unlabel F' = _ := by
        rcases h.1 with h3 | h3
        · obtain ⟨F', h4, h5⟩ := exists_isSwap_lift h3
          exact ⟨F', .inl h4, h5⟩
        · obtain ⟨F', h4, h5⟩ := exists_isTriangleLoopSwap_lift h3
          exact ⟨F', .inr h4, h5⟩
      have h3 : F' ∈ stubSpace .loopy k := mem_stubLabeled.2 ⟨fun s => ?_, h.2⟩
      · exact ⟨F', h3, rfl, hpath.tail ⟨h2, h3⟩⟩
      · rcases h2 with h2 | h2
        exacts [(h2.degree_eq s).trans (h1 s), (h2.degree_fst s).trans (h1 s)]
  obtain ⟨E', hE', h, hpath⟩ := key (triangleLoop_connected hE2 hF2)
  refine hpath.trans ?_
  have h1 := swapsWithin_of_unlabel_eq (mem_stubSpace.1 hE').1 hF1 h
  refine Relation.ReflTransGen.mono (fun A B hAB => ⟨.inl hAB.1, ?_⟩) _ _ h1
  obtain ⟨h2, h3⟩ := mem_stubLabeled.1 hAB.2
  exact mem_stubLabeled.2 ⟨h2, (mem_singleton.1 h3).symm ▸ h ▸ hF2⟩

/-! ### Mixtures of two chains -/

theorem mix_mem_doublyStochastic {S : Type*} [Fintype S] [DecidableEq S] {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε < 1) {A T : Matrix S S ℝ} (hA : A ∈ doublyStochastic ℝ S)
    (hT : T ∈ doublyStochastic ℝ S) : (1 - ε) • A + ε • T ∈ doublyStochastic ℝ S :=
  convex_doublyStochastic hA hT (sub_pos.2 h1).le h0.le (sub_add_cancel _ _)

theorem mix_mem_rowStochastic {S : Type*} [Fintype S] [DecidableEq S] {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε < 1) {A T : Matrix S S ℝ} (hA : A ∈ Matrix.rowStochastic ℝ S)
    (hT : T ∈ doublyStochastic ℝ S) : (1 - ε) • A + ε • T ∈ Matrix.rowStochastic ℝ S := by
  obtain ⟨hA1, hA2⟩ := Matrix.mem_rowStochastic_iff_sum.1 hA
  obtain ⟨hT1, hT2, -⟩ := mem_doublyStochastic_iff_sum.1 hT
  refine Matrix.mem_rowStochastic_iff_sum.2 ⟨fun a b => ?_, fun a => ?_⟩
  · exact add_nonneg (mul_nonneg (sub_pos.2 h1).le (hA1 a b)) (mul_nonneg h0.le (hT1 a b))
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hA2, hT2]
    ring

/-- A chain that makes a step of one of two chains at random samples uniformly, when the two
transition matrices are doubly stochastic, the first chain is aperiodic, and the steps of the two
chains together connect the states. -/
theorem isUniformSampler_mix {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε < 1) {A T : Matrix S S ℝ} (hA : A ∈ doublyStochastic ℝ S)
    (hT : T ∈ doublyStochastic ℝ S) (haper : Aperiodic A)
    (hconn : ∀ s t, Relation.ReflTransGen (fun a b => 0 < A a b ∨ 0 < T a b) s t) :
    IsUniformSampler ((1 - ε) • A + ε • T) := by
  have hds := mix_mem_doublyStochastic h0 h1 hA hT
  have hA0 := (mem_doublyStochastic_iff_sum.1 hA).1
  have hT0 := (mem_doublyStochastic_iff_sum.1 hT).1
  have hds' := mem_doublyStochastic_iff_sum.1 hds
  have h1' : 0 < 1 - ε := sub_pos.2 h1
  have hposA : ∀ a b, 0 < A a b → 0 < ((1 - ε) • A + ε • T) a b := fun a b h => by
    have := mul_pos h1' h
    have := mul_nonneg h0.le (hT0 a b)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith
  have hposT : ∀ a b, 0 < T a b → 0 < ((1 - ε) • A + ε • T) a b := fun a b h => by
    have := mul_pos h0 h
    have := mul_nonneg h1'.le (hA0 a b)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith
  refine isUniformSampler_of_doublyStochastic hds
    ((Matrix.isIrreducible_iff_reflTransGen hds'.1 fun s => ?_).2 fun s t => ?_)
    (haper.mono hA0 hds'.1 hposA)
  · obtain ⟨t, -, h⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne (hds'.2.1 s) one_ne_zero)
    exact ⟨t, lt_of_le_of_ne (hds'.1 s t) h.symm⟩
  · exact Relation.ReflTransGen.mono (fun a b hab => hab.elim (hposA a b) (hposT a b)) _ _
      (hconn s t)

/-- A path that stays in `T`, as a path in the subtype. -/
theorem reflTransGen_subtype {β : Type*} {T : Finset β} {r : β → β → Prop} {q : T → T → Prop}
    (h : ∀ a b : T, r a b → a = b ∨ q a b) {a b : β}
    (hab : Relation.ReflTransGen (fun a b => r a b ∧ b ∈ T) a b) (ha : a ∈ T) (hb : b ∈ T) :
    Relation.ReflTransGen q ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction hab with
  | refl => exact .refl
  | @tail b c hab' hbc ih =>
    have hb' : b ∈ T := by
      cases hab' with
      | refl => exact ha
      | tail _ h => exact h.2
    rcases h ⟨b, hb'⟩ ⟨c, hb⟩ hbc.1 with h1 | h1
    · exact h1 ▸ ih hb'
    · exact (ih hb').tail h1

omit [DecidableEq V] [Fintype V] in
theorem triangleLoopChain_pos {α : Type*} [DecidableEq α] {f : α → V} {ways : ℕ} (hw : 0 < ways)
    {T : Finset (LoopyMultigraph α)} {G H : T} (h : IsTriangleLoopSwap f G.1 H.1) :
    0 < triangleLoopChain f ways T G H := by
  have hne : G ≠ H := fun h1 =>
    not_isTriangleLoopSwap_self (f := f) G.1 (by rw [← h1] at h; exact h)
  rw [triangleLoopChain, ite_eq_right hne, ite_eq_left h]
  obtain ⟨Q, hQ, -⟩ := h.exists_le
  have h3 : 0 < G.1.card.choose 3 := by
    rw [← Multiset.card_powersetCard]
    exact Multiset.card_pos_iff_exists_mem.2 ⟨Q, hQ⟩
  positivity

/-- Algorithm 2 takes, with positive probability, every step of the graph of graphs. -/
theorem algorithm2_pos {S : Finset (LoopyMultigraph V)} (hS : S ⊆ vertexSpace .loopyMultigraph k)
    (hM : 2 ≤ numEdges k) {G G' : S} (h : 0 < randomWalk (vertexGraphOfGraphs k S) G G') :
    0 < algorithm2 S G G' :=
  swapChain_pos (fun _ _ _ _ _ _ h => (accept2_pos h).le) (fun _ _ _ _ _ _ h => accept2_le_one h)
    (fun _ _ _ _ _ _ h _ => accept2_pos h) (randomWalk_vertexGraphOfGraphs hS hM ▸ h)

/-- **Section 3.2** (`triangle_loop_vertex`). Algorithm 2, modified to make a triangle-loop swap
occasionally, samples uniformly from the vertex-labeled loopy graphs, for every degree sequence. In
the source (Nishimura 2018, arXiv:1701.04888, Algorithm 2) the acceptance factor `1/2` of a swap
with a self-loop, which vertex-labeled graphs need, has the condition of the stub-labeled ones. -/
theorem isUniformSampler_triangleLoop_vertex {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    (hne : (vertexSpace .loopy k).Nonempty) :
    IsUniformSampler ((1 - ε) • algorithm2 (vertexSpace .loopy k) +
      ε • triangleLoopChain id 1 (vertexSpace .loopy k)) := by
  have : Nonempty (vertexSpace .loopy k) := hne.to_subtype
  have hT : triangleLoopChain id 1 (vertexSpace .loopy k) ∈ doublyStochastic ℝ _ := by
    refine triangleLoopChain_mem_doublyStochastic (m := 1) (f := id) le_rfl (fun e he => ?_) _
    rw [Sym2.map_id] at he
    induction e with
    | h a b =>
      obtain rfl := Sym2.mk_isDiag_iff.1 he
      simp
  have hA := algorithm2_mem_doublyStochastic (vertexSpace .loopy k)
  have hA' : algorithm2 (vertexSpace .loopy k) ∈ Matrix.rowStochastic ℝ _ :=
    have h := mem_doublyStochastic_iff_sum.1 hA
    Matrix.mem_rowStochastic_iff_sum.2 ⟨h.1, h.2.1⟩
  by_cases hM : 2 ≤ numEdges k
  · have hsub := vertexSpace_subset .loopy k
    have haper := ((aperiodic_randomWalk_iff _).2 (aperiodic_vertexGraphOfGraphs hsub hM hne)).mono
      (randomWalk_nonneg _) (mem_doublyStochastic_iff_sum.1 hA).1 fun _ _ => algorithm2_pos hsub hM
    refine isUniformSampler_mix h0 h1 hA hT haper ?_
    rintro ⟨G, hG⟩ ⟨H, hH⟩
    refine reflTransGen_subtype (fun A B h => ?_) (triangleLoop_connected hG hH) hG hH
    rcases h with h | h
    · by_cases hAB : A = B
      · exact .inl hAB
      · refine .inr (.inl ?_)
        have hcard : (2 : ℝ) ≤ A.1.card := by
          exact_mod_cast (card_eq_numEdges (mem_vertexSpace.1 A.2).1).symm ▸ hM
        rw [algorithm2_apply_of_ne hAB, ite_eq_left h]
        exact one_div_pos.2 (mul_pos (by linarith) (by linarith))
    · exact .inr (.inr (triangleLoopChain_pos one_pos h))
  · refine isUniformSampler_of_card_eq_one ?_ (mix_mem_rowStochastic h0 h1 hA' hT)
    rw [Fintype.card_coe]
    exact card_vertexSpace_eq_one (vertexSpace_subset _ k) (by omega) hne

/-- **Section 3.2** (`triangle_loop_stub`). Algorithm 1, modified to make a triangle-loop swap
occasionally, samples uniformly from the stub-labeled loopy graphs, for every degree sequence. Three
self-loops become one of eight stub-labeled triangles, and a triangle becomes them in one way, so
the swap of a triangle into three self-loops is accepted with probability `1/8` here; the source
(Nishimura 2018, arXiv:1701.04888, Algorithm 2) has no such factor. -/
theorem isUniformSampler_triangleLoop_stub {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    (hne : (stubSpace .loopy k).Nonempty) :
    IsUniformSampler ((1 - ε) • algorithm1 (stubSpace .loopy k) +
      ε • triangleLoopChain Sigma.fst 8 (stubSpace .loopy k)) := by
  have : Nonempty (stubSpace .loopy k) := hne.to_subtype
  have hT : triangleLoopChain Sigma.fst 8 (stubSpace .loopy k) ∈ doublyStochastic ℝ _ := by
    refine triangleLoopChain_mem_doublyStochastic (m := 2) (f := Sigma.fst) one_le_two
      (fun e _ => ?_) _
    exact (Multiset.toFinset_card_le _).trans_eq (card_orientations e)
  have hsub := stubSpace_subset .loopy k
  by_cases hM : 2 ≤ numEdges k
  · rw [algorithm1_eq_randomWalk hsub hM]
    refine isUniformSampler_mix h0 h1 (randomWalk_mem_doublyStochastic ?_ (regular_of_subset hsub))
      hT ((aperiodic_randomWalk_iff _).2 (aperiodic_of_subset hsub hM hne)) ?_
    · exact Nat.mul_pos (by omega) (by omega)
    rintro ⟨E, hE⟩ ⟨F, hF⟩
    refine reflTransGen_subtype (fun A B h => ?_) (triangleLoop_connected_stub hE hF) hE hF
    rcases h with h | h
    · by_cases hAB : A = B
      · exact .inl hAB
      · refine .inr (.inl ?_)
        rw [randomWalk_pos_iff, graphOfGraphs_apply_of_ne hAB,
          ite_eq_left h]
        exact one_pos
    · exact .inr (.inr (triangleLoopChain_pos (by norm_num) h))
  · refine isUniformSampler_of_card_eq_one ?_ (mix_mem_rowStochastic h0 h1
      (swapChain_mem_rowStochastic (fun _ _ _ _ _ _ _ => zero_le_one)
        fun _ _ _ _ _ _ _ => le_rfl) hT)
    rw [Fintype.card_coe]
    exact card_eq_one_of_subset hsub (by omega) hne

end Fosdick2018
