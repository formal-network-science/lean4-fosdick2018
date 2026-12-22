module

public import Fosdick2018.External.Nishimura2018.TripleSwaps
public import Fosdick2018.External.Nishimura2018.Emulation
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # The degree sequences for which double edge swaps connect the loopy graphs -/

@[expose] public section

open Finset

namespace External.Nishimura2018

variable {V : Type*} [DecidableEq V]

/-- Double edge swaps replace three self-loops by a triangle when the degrees are those of a simple
graph, and the positive degrees are neither all `2` nor all `n - 1`, for `n` the number of vertices
of positive degree.

Proof: an argument of this formalization, but for the count over `L` below, which is the inequality
of Erdős and Gallai that the source applies in its corollary on simple graphical degrees. Suppose
that no emulation by double edge swaps (`nish_reach_of_mixed`, `nish_reach_of_far_edge`,
`nish_reach_of_open`, `nish_reach_of_pendant`, `nish_reach_of_loop`) applies to the self-loops `x`,
`y`, `z` of `G`. Then the other vertices joined to one of `x`, `y`, `z` are joined to all of them,
and form a clique `R`; a vertex outside `R` and `x`, `y`, `z` is joined only to vertices of `R`
with a self-loop, and to all of `R` if it has a self-loop itself. Let `L` be the set of the
vertices of `R` with a self-loop. Every vertex has at least as many neighbors in `L` in `G` as in
the simple graph, so the degrees in `G` of the vertices of `L`, which count their self-loops
besides, are too large unless `L` is empty. If `R` is empty, all the edges of `G` are self-loops
and the positive degrees are `2`; otherwise the vertices of positive degree are `x`, `y`, `z` and
`R`, all of degree `n - 1`. -/
theorem nish_reach_of_simple [Fintype V] {G S : Finset (Sym2 V)} {x y z : V}
    (hl : nish_Loops G x y z) (hS : ∀ e ∈ S, ¬ e.IsDiag) (hdeg : ∀ i, degree S i = degree G i)
    (htwo : ¬ ∀ i, 0 < degree G i → degree G i = 2)
    (hclique : ¬ ∀ i, 0 < degree G i → degree G i + 1 = #{j | 0 < degree G j}) :
    nish_Reach G x y z := by
  by_contra hno
  have hyx : s(y, x) ∉ G := Sym2.eq_swap ▸ hl.xy_notMem
  have hzy : s(z, y) ∉ G := Sym2.eq_swap ▸ hl.yz_notMem
  have hxz : s(x, z) ∉ G := Sym2.eq_swap ▸ hl.zx_notMem
  -- the vertices joined to `x`, `y` and `z`
  set R : Finset V := {p | p ≠ x ∧ p ≠ y ∧ p ≠ z ∧ s(p, x) ∈ G} with hR
  have memR : ∀ {p}, p ∈ R ↔ p ≠ x ∧ p ≠ y ∧ p ≠ z ∧ s(p, x) ∈ G := by simp [hR]
  have hall : ∀ {p}, p ∈ R → s(p, x) ∈ G ∧ s(p, y) ∈ G ∧ s(p, z) ∈ G := by
    intro p hp
    obtain ⟨hx, hy, hz, hpx⟩ := memR.1 hp
    by_contra hn
    exact hno (nish_reach_of_mixed hl hx hy hz hn fun h => h.1 hpx)
  have hnone : ∀ {p}, p ≠ x → p ≠ y → p ≠ z → p ∉ R →
      s(p, x) ∉ G ∧ s(p, y) ∉ G ∧ s(p, z) ∉ G := by
    intro p hx hy hz hp
    have hpx : s(p, x) ∉ G := fun h => hp (memR.2 ⟨hx, hy, hz, h⟩)
    by_contra hn
    exact hno (nish_reach_of_mixed hl hx hy hz (fun h => hpx h.1) hn)
  have hR_clique : ∀ {p q}, p ∈ R → q ∈ R → p ≠ q → s(p, q) ∈ G := by
    intro p q hp hq hpq
    obtain ⟨hx, hy, hz, -⟩ := memR.1 hp
    obtain ⟨hx', hy', hz', -⟩ := memR.1 hq
    by_contra hn
    exact hno (nish_reach_of_open hl hx hy hz hx' hy' hz' hpq hn (hall hp).1 (hall hp).2.1
      (hall hq).1 (hall hq).2.2)
  -- the other vertices
  have hfar : ∀ {p q}, p ≠ x → p ≠ y → p ≠ z → p ∉ R → s(p, q) ∈ G → p ≠ q →
      q ∈ R ∧ s(q, q) ∈ G := by
    intro p q hx hy hz hp hpq hne
    obtain ⟨h1, h2, h3⟩ := hnone hx hy hz hp
    have hx' : q ≠ x := by
      rintro rfl
      exact h1 hpq
    have hy' : q ≠ y := by
      rintro rfl
      exact h2 hpq
    have hz' : q ≠ z := by
      rintro rfl
      exact h3 hpq
    have hq : q ∈ R := by
      by_contra hq
      exact hno (nish_reach_of_far_edge hl hx hy hz hx' hy' hz' hne hpq h1 h2 h3
        (hnone hx' hy' hz' hq).1)
    refine ⟨hq, ?_⟩
    by_contra hqq
    exact hno (nish_reach_of_pendant hl hx hy hz hx' hy' hz' hne hpq h1 h2 h3 (hall hq).1 hqq)
  have hfar_loop : ∀ {p q}, p ≠ x → p ≠ y → p ≠ z → p ∉ R → s(p, p) ∈ G → q ∈ R →
      s(p, q) ∈ G := by
    intro p q hx hy hz hp hpp hq
    obtain ⟨h1, h2, h3⟩ := hnone hx hy hz hp
    obtain ⟨hx', hy', hz', -⟩ := memR.1 hq
    by_contra hpq
    exact hno (nish_reach_of_loop hl hx hy hz hx' hy' hz' (fun e => hp (e ▸ hq)) hpq h1 h2 h3
      (hall hq).1 hpp)
  -- no vertex of `R` has a self-loop
  have hR_loop : ∀ {q}, q ∈ R → s(q, q) ∉ G := by
    set L : Finset V := {q ∈ R | s(q, q) ∈ G} with hL
    have memL : ∀ {q}, q ∈ L ↔ q ∈ R ∧ s(q, q) ∈ G := by simp [hL]
    have hdegS : ∀ i, degree S i = #(nish_nbr S i) := by
      intro i
      rw [nish_degree_eq, ite_eq_right fun h => hS _ h (Sym2.mk_isDiag_iff.2 rfl), add_zero]
    have hle : ∀ j, #{u ∈ L | s(u, j) ∈ S} ≤ #{u ∈ L | s(u, j) ∈ G} := by
      intro j
      by_cases hj : ∀ u ∈ L, s(u, j) ∈ G
      · rw [filter_true_of_mem hj]
        exact card_filter_le _ _
      have hjx : j ≠ x := by
        rintro rfl
        exact hj fun u hu => (hall (memL.1 hu).1).1
      have hjy : j ≠ y := by
        rintro rfl
        exact hj fun u hu => (hall (memL.1 hu).1).2.1
      have hjz : j ≠ z := by
        rintro rfl
        exact hj fun u hu => (hall (memL.1 hu).1).2.2
      have hjR : j ∉ R := by
        refine fun hjR => hj fun u hu => ?_
        by_cases huj : u = j
        · subst huj
          exact (memL.1 hu).2
        · exact hR_clique (memL.1 hu).1 hjR huj
      have hjj : s(j, j) ∉ G := fun hjj => hj fun u hu =>
        Sym2.eq_swap ▸ hfar_loop hjx hjy hjz hjR hjj (memL.1 hu).1
      calc #{u ∈ L | s(u, j) ∈ S} ≤ #(nish_nbr S j) := card_le_card fun u hu => by
            rw [nish_mem_nbr, Sym2.eq_swap]
            exact (mem_filter.1 hu).2
        _ = #(nish_nbr G j) := by
            rw [← hdegS, hdeg, nish_degree_eq, ite_eq_right hjj, add_zero]
        _ ≤ #{u ∈ L | s(u, j) ∈ G} := card_le_card fun u hu => by
            rw [nish_mem_nbr] at hu
            have hju : j ≠ u := by
              rintro rfl
              exact hjj hu
            exact mem_filter.2 ⟨memL.2 (hfar hjx hjy hjz hjR hu hju), Sym2.eq_swap ▸ hu⟩
    have hdouble : ∀ K : Finset (Sym2 V),
        ∑ u ∈ L, #(nish_nbr K u) = ∑ j, #{u ∈ L | s(u, j) ∈ K} := fun K =>
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun u j => s(u, j) ∈ K)
    have hsum : ∑ u ∈ L, (#(nish_nbr G u) + 1) ≤ ∑ u ∈ L, #(nish_nbr G u) :=
      calc ∑ u ∈ L, (#(nish_nbr G u) + 1) = ∑ u ∈ L, #(nish_nbr S u) :=
            sum_congr rfl fun u hu => by
              rw [← hdegS, hdeg, nish_degree_eq, ite_eq_left (memL.1 hu).2]
        _ ≤ ∑ u ∈ L, #(nish_nbr G u) := by
            rw [hdouble, hdouble]
            exact sum_le_sum fun j _ => hle j
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hsum
    have hL0 : L = ∅ := card_eq_zero.1 (by omega)
    exact fun {_} hq hqq => notMem_empty _ (hL0 ▸ memL.2 ⟨hq, hqq⟩)
  have hfar_self : ∀ {p q}, p ≠ x → p ≠ y → p ≠ z → p ∉ R → s(p, q) ∈ G → p = q := by
    intro p q hx hy hz hp hpq
    by_contra hne
    obtain ⟨hq, hqq⟩ := hfar hx hy hz hp hpq hne
    exact hR_loop hq hqq
  have hzero : ∀ {i}, nish_nbr G i = ∅ → degree G i = 0 := by
    intro i hi
    have hii : s(i, i) ∉ G := fun h => notMem_empty i (hi ▸ nish_mem_nbr.2 h)
    rw [nish_degree_eq, hi, ite_eq_right hii, card_empty]
  rcases R.eq_empty_or_nonempty with hRe | ⟨q, hq⟩
  · -- all the edges are self-loops
    refine htwo fun i hi => ?_
    have hself : ∀ j, s(i, j) ∈ G → i = j := by
      intro j hij
      by_contra hne
      have hj : j ∉ R := hRe ▸ notMem_empty j
      have hi' : i ∉ R := hRe ▸ notMem_empty i
      by_cases h : i ≠ x ∧ i ≠ y ∧ i ≠ z
      · exact hne (hfar_self h.1 h.2.1 h.2.2 hi' hij)
      by_cases h' : j ≠ x ∧ j ≠ y ∧ j ≠ z
      · exact hne (hfar_self h'.1 h'.2.1 h'.2.2 hj (Sym2.eq_swap ▸ hij)).symm
      have h1 := hl.xy_notMem
      have h2 := hl.yz_notMem
      have h3 := hl.zx_notMem
      grind
    have hii : s(i, i) ∈ G := by
      by_contra hii
      refine hi.ne' (hzero (eq_empty_of_forall_notMem fun j hj => ?_))
      have hij := nish_mem_nbr.1 hj
      have := hself j hij
      subst this
      exact hii hij
    have hnbr : nish_nbr G i = {i} := by
      ext j
      rw [nish_mem_nbr, mem_singleton]
      refine ⟨fun h => (hself j h).symm, ?_⟩
      rintro rfl
      exact hii
    rw [nish_degree_eq, hnbr, ite_eq_left hii, card_singleton]
  · -- the vertices of positive degree are `x`, `y`, `z` and `R`
    set U : Finset V := insert x (insert y (insert z R)) with hU
    have memU : ∀ {i}, i ∈ U ↔ i = x ∨ i = y ∨ i = z ∨ i ∈ R := by simp [hU]
    have hout : ∀ i, i ∉ U → degree G i = 0 := by
      intro i hi
      rw [memU, not_or, not_or, not_or] at hi
      obtain ⟨hx, hy, hz, hi⟩ := hi
      refine hzero (eq_empty_of_forall_notMem fun j hj => ?_)
      have hij := nish_mem_nbr.1 hj
      have := hfar_self hx hy hz hi hij
      subst this
      have := hfar_self hx hy hz hi (hfar_loop hx hy hz hi hij hq)
      subst this
      exact hi hq
    have hin : ∀ i ∈ U, degree G i + 1 = #U := by
      have hthree : ∀ a b c, a ∈ U → b ∈ U → c ∈ U → a ≠ b → b ≠ c → c ≠ a → s(a, a) ∈ G →
          s(a, b) ∉ G → s(a, c) ∉ G → (∀ p, p ∈ U → p ≠ b → p ≠ c → s(a, p) ∈ G) →
          (∀ p, s(a, p) ∈ G → p ∈ U) → degree G a + 1 = #U := by
        intro a b c _ hb hc _ hbc _ haa hab hac h1 h2
        have hnbr : nish_nbr G a = (U.erase b).erase c := by
          ext p
          rw [nish_mem_nbr, mem_erase, mem_erase]
          refine ⟨fun hp => ⟨?_, ?_, h2 p hp⟩, fun hp => h1 p hp.2.2 hp.2.1 hp.1⟩
          · rintro rfl
            exact hac hp
          · rintro rfl
            exact hab hp
        have h3 := card_erase_add_one hb
        have h4 := card_erase_add_one (mem_erase.2 ⟨hbc.symm, hc⟩)
        rw [nish_degree_eq, hnbr, ite_eq_left haa]
        omega
      have hUadj : ∀ {a p}, a ∈ U → s(a, p) ∈ G → p ∈ U := by
        intro a p ha hap
        by_contra hp
        have h1 := hout p hp
        rw [nish_degree_eq, add_eq_zero, card_eq_zero] at h1
        exact notMem_empty a (h1.1 ▸ nish_mem_nbr.2 (Sym2.eq_swap ▸ hap))
      have hxU : x ∈ U := memU.2 (.inl rfl)
      have hyU : y ∈ U := memU.2 (.inr (.inl rfl))
      have hzU : z ∈ U := memU.2 (.inr (.inr (.inl rfl)))
      intro i hi
      rcases memU.1 hi with rfl | rfl | rfl | hiR
      · refine hthree i y z hi hyU hzU hl.xy hl.yz hl.zx hl.xx_mem hl.xy_notMem hxz
          (fun p hp h1 h2 => ?_) fun p => hUadj hi
        rcases memU.1 hp with rfl | rfl | rfl | hp
        · exact hl.xx_mem
        · exact absurd rfl h1
        · exact absurd rfl h2
        · exact Sym2.eq_swap ▸ (hall hp).1
      · refine hthree i z x hi hzU hxU hl.yz hl.zx hl.xy hl.yy_mem hl.yz_notMem hyx
          (fun p hp h1 h2 => ?_) fun p => hUadj hi
        rcases memU.1 hp with rfl | rfl | rfl | hp
        · exact absurd rfl h2
        · exact hl.yy_mem
        · exact absurd rfl h1
        · exact Sym2.eq_swap ▸ (hall hp).2.1
      · refine hthree i x y hi hxU hyU hl.zx hl.xy hl.yz hl.zz_mem hl.zx_notMem hzy
          (fun p hp h1 h2 => ?_) fun p => hUadj hi
        rcases memU.1 hp with rfl | rfl | rfl | hp
        · exact absurd rfl h1
        · exact absurd rfl h2
        · exact hl.zz_mem
        · exact Sym2.eq_swap ▸ (hall hp).2.2
      · have hnbr : nish_nbr G i = U.erase i := by
          ext p
          rw [nish_mem_nbr, mem_erase]
          refine ⟨fun hp => ⟨?_, hUadj hi hp⟩, fun ⟨hne, hp⟩ => ?_⟩
          · rintro rfl
            exact hR_loop hiR hp
          · rcases memU.1 hp with rfl | rfl | rfl | hp
            · exact (hall hiR).1
            · exact (hall hiR).2.1
            · exact (hall hiR).2.2
            · exact hR_clique hiR hp hne.symm
        rw [nish_degree_eq, hnbr, ite_eq_right (hR_loop hiR), add_zero, card_erase_add_one hi]
    refine hclique fun i hi => ?_
    have hP : ({j | 0 < degree G j} : Finset V) = U := by
      ext j
      rw [mem_filter_univ]
      refine ⟨fun hj => by_contra fun h => hj.ne' (hout j h), fun hj => ?_⟩
      have h1 := hin j hj
      have h2 : 1 < #U := one_lt_card.2 ⟨x, memU.2 (.inl rfl), y, memU.2 (.inr (.inl rfl)), hl.xy⟩
      omega
    rw [hP]
    exact hin i (by_contra fun h => hi.ne' (hout i h))

/-- When the degrees are those of a simple graph `S`, and the positive degrees are not all `2` and
not all `n - 1`, for `n` the number of vertices of positive degree, any loopy graph is transformed
into any other by double edge swaps. The corollary of the source does
not set aside the vertices of degree zero; its algorithm counts only the positive degrees.

Proof: an argument of this formalization. Double edge swaps and triangle-loop swaps transform `G`
into `H` (`connected_tripleSwaps`), and each triangle-loop swap is a sequence of double edge swaps
(`nish_reach_of_simple`). The source instead classifies the graphs with the most self-loops in
their component. -/
theorem connected_doubleSwaps [Fintype V] {G H S : Finset (Sym2 V)}
    (h : ∀ i, degree G i = degree H i) (hS : ∀ e ∈ S, ¬ e.IsDiag)
    (hdeg : ∀ i, degree S i = degree G i) (htwo : ¬ ∀ i, 0 < degree G i → degree G i = 2)
    (hclique : ¬ ∀ i, 0 < degree G i → degree G i + 1 = #{j | 0 < degree G j}) :
    Relation.ReflTransGen DoubleSwap G H := by
  have hreach : ∀ {A B : Finset (Sym2 V)}, (∀ i, degree A i = degree G i) → LoopsToTriangle A B →
      Relation.ReflTransGen DoubleSwap A B := by
    rintro A B hA ⟨u, v, w, huv, hvw, hwu, h1, h2, h3, h4, h5, h6, rfl⟩
    simp only [← hA] at hdeg htwo hclique
    exact nish_reach_of_simple ⟨huv, hvw, hwu, h1, h2, h3, h4, h5, h6⟩ hS hdeg htwo hclique
  have : Std.Symm (DoubleSwap (V := V)) := ⟨fun _ _ => nish_doubleSwap_symm⟩
  suffices hmain : ∀ B,
      Relation.ReflTransGen (fun A B => DoubleSwap A B ∨ TriangleLoopSwap A B) G B →
      Relation.ReflTransGen DoubleSwap G B ∧ ∀ i, degree B i = degree G i from
    (hmain H (connected_tripleSwaps h)).1
  intro B hB
  induction hB with
  | refl => exact ⟨.refl, fun _ => rfl⟩
  | tail _ hstep ih =>
    obtain ⟨hpath, hB⟩ := ih
    rcases hstep with hstep | hstep | hstep
    · exact ⟨hpath.tail hstep, fun i => (nish_doubleSwap_degree hstep i).trans (hB i)⟩
    · exact ⟨hpath.trans (hreach hB hstep),
        fun i => (nish_loopsToTriangle_degree hstep i).trans (hB i)⟩
    · have hC := fun i => (nish_loopsToTriangle_degree hstep i).symm.trans (hB i)
      exact ⟨hpath.trans (Std.Symm.symm _ _ (hreach hC hstep)), hC⟩

end External.Nishimura2018
