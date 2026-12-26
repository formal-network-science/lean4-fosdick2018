module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card
public import NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching

/-! # Connected graphs with the same degrees are joined by switchings through connected graphs

R. Taylor, *Constrained switchings in graphs*, Combinatorial Mathematics VIII, Lecture Notes in
Mathematics 884, Springer, 1981, 314-336; D. Bienstock and O. Günlük, *A degree sequence problem
related to network design*, Networks 24 (1994), 195-205. -/

@[expose] public section

namespace External.Taylor1981

open Finset

variable {V : Type*}

section Reachable

variable {D D' : SimpleGraph V}

/-- A graph in which the ends of every edge of `D` are joined joins all that `D` joins. -/
theorem tay_reachable_of_adj (h : ∀ a b, D.Adj a b → D'.Reachable a b) {a b : V}
    (hab : D.Reachable a b) : D'.Reachable a b := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hab
  induction hab with
  | refl => exact .refl _
  | tail _ hbc ih => exact ih.trans (h _ _ hbc)

/-- If `x` and `y` are joined and `x` has more neighbours than `y`, then `x` has a neighbour `z`
that is neither `y` nor a neighbour of `y`, and `x` and `y` are joined without the edge `xz`.

If `x` and `y` are adjacent or have a common neighbour, any neighbour `z` of `x` that is neither `y`
nor a neighbour of `y` will do. Otherwise no neighbour of `x` is a neighbour of `y`, and `z` is any
neighbour of `x` that is not the second vertex of a path from `x` to `y`. -/
theorem tay_exists_exchange [Finite V] {x y : V} (hxy : x ≠ y) (hr : D.Reachable x y)
    (hlt : (D.neighborSet y).ncard < (D.neighborSet x).ncard) :
    ∃ z, D.Adj x z ∧ z ≠ y ∧ ¬ D.Adj z y ∧ (D.deleteEdges {s(x, z)}).Reachable x y := by
  by_cases hadj : D.Adj x y
  · obtain ⟨z, hz, hzy, hzy'⟩ : ∃ z, D.Adj x z ∧ z ≠ y ∧ ¬ D.Adj z y := by
      by_contra hcon
      push Not at hcon
      have hsub : insert x (D.neighborSet x \ {y}) ⊆ D.neighborSet y := by
        intro w hw
        rcases hw with rfl | ⟨hw, hwy⟩
        · exact hadj.symm
        · exact (hcon w hw hwy).symm
      have := Set.ncard_le_ncard hsub
      rw [Set.ncard_insert_of_notMem (fun h : x ∈ D.neighborSet x \ {y} => D.irrefl h.1),
        Set.ncard_sdiff_singleton_of_mem hadj] at this
      omega
    refine ⟨z, hz, hzy, hzy', SimpleGraph.Adj.reachable ?_⟩
    simp [SimpleGraph.deleteEdges_adj, hadj, hzy.symm, hxy.symm]
  · by_cases hc : ∃ c, D.Adj x c ∧ D.Adj c y
    · obtain ⟨c, hxc, hcy⟩ := hc
      obtain ⟨z, hz, hzy⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
      have hzy' : ¬ D.Adj z y := fun h => hzy h.symm
      have hzc : c ≠ z := fun h => hzy' (h ▸ hcy)
      refine ⟨z, hz, fun h => hadj (h ▸ hz), hzy', ?_⟩
      refine (SimpleGraph.Adj.reachable (v := c) ?_).trans (SimpleGraph.Adj.reachable ?_)
      · simp [SimpleGraph.deleteEdges_adj, hxc, hzc, hxc.ne']
      · simp [SimpleGraph.deleteEdges_adj, hcy, hxc.ne', hxy.symm]
    · obtain ⟨p, hp⟩ := hr.exists_isPath
      cases p with
      | nil => exact absurd rfl hxy
      | @cons _ c _ hxc q =>
        rw [SimpleGraph.Walk.cons_isPath_iff] at hp
        have hpos : 0 < (D.neighborSet y).ncard :=
          (Set.ncard_pos (Set.toFinite _)).2 (hr.nonempty_neighborSet_right hxy)
        obtain ⟨z, hz, hzc⟩ := Set.exists_ne_of_one_lt_ncard (s := D.neighborSet x) (by omega) c
        refine ⟨z, hz, fun h => hadj (h ▸ hz), fun h => hc ⟨z, hz, h⟩,
          SimpleGraph.reachable_deleteEdges_iff_exists_walk.2 ⟨.cons hxc q, ?_⟩⟩
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
        refine ⟨by simp [hzc, hxc.ne], fun h => hp.2 (q.fst_mem_support_of_mem_edges h)⟩

/-- Without an edge at a vertex `w` at the largest distance from `r`, the other vertices of the
component of `r` are joined to `r`: the shortest paths from them to `r` avoid `w`. -/
theorem tay_reachable_deleteEdges_of_dist_le {r w q : V}
    (hmax : ∀ v, D.Reachable v r → D.dist v r ≤ D.dist w r) {v : V} (p : D.Walk v r)
    (hp : p.length = D.dist v r) (hv : v ≠ w) : (D.deleteEdges {s(w, q)}).Reachable v r := by
  induction p with
  | nil => exact .refl _
  | @cons v v' r h p ih =>
    obtain ⟨p', hp'⟩ := p.reachable.exists_walk_length_eq_dist
    have h1 := SimpleGraph.dist_le (.cons h p')
    have h2 := SimpleGraph.dist_le p
    rw [SimpleGraph.Walk.length_cons] at hp h1
    have hv' : v' ≠ w := by
      rintro rfl
      have := hmax v (SimpleGraph.Walk.cons h p).reachable
      omega
    refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) (ih hmax (by omega) hv')
    simp [SimpleGraph.deleteEdges_adj, h, hv, hv']

/-- If `r` has a neighbour, and every other vertex joined to `r` has two neighbours, then the
component of `r` has an edge whose ends are joined without it: an edge at a vertex `w` at the
largest distance from `r`. -/
theorem tay_exists_edge_of_two_le [Finite V] {r : V} (hr : (D.neighborSet r).Nonempty)
    (hdeg : ∀ w, D.Reachable r w → w ≠ r → 2 ≤ (D.neighborSet w).ncard) :
    ∃ w q, D.Reachable r w ∧ D.Adj w q ∧ (D.deleteEdges {s(w, q)}).Reachable w q := by
  obtain ⟨c, hc⟩ := hr
  have : Nonempty {v // D.Reachable v r} := ⟨⟨r, .refl _⟩⟩
  obtain ⟨⟨w, hw⟩, hmax⟩ := Finite.exists_max fun v : {v // D.Reachable v r} => D.dist v.1 r
  have hwr : w ≠ r := by
    rintro rfl
    have h1 := hmax ⟨c, (SimpleGraph.Adj.reachable hc).symm⟩
    have h2 : D.dist c w = 1 := SimpleGraph.dist_eq_one_iff_adj.2 (SimpleGraph.Adj.symm hc)
    simp only [SimpleGraph.dist_self, h2] at h1
    omega
  obtain ⟨q, q', hq, hq', hne⟩ := (Set.one_lt_ncard_iff).1 (hdeg w hw.symm hwr)
  have hreach : ∀ v, D.Adj w v → (D.deleteEdges {s(w, q)}).Reachable v r := fun v hv => by
    obtain ⟨p, hp⟩ := ((SimpleGraph.Adj.reachable hv).symm.trans hw).exists_walk_length_eq_dist
    exact tay_reachable_deleteEdges_of_dist_le (fun v hv => hmax ⟨v, hv⟩) p hp
      (SimpleGraph.Adj.ne' hv)
  refine ⟨w, q, hw.symm, hq, SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable (v := q') ?_)
    ((hreach q' hq').trans (hreach q hq).symm)⟩
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.congr_right]
  exact ⟨hq', hne.symm⟩

end Reachable

section ConnectedOn

/-- The edges of `G` are between vertices of `s`, and `G` joins any two vertices of `s`. -/
def ConnectedOn (s : Finset V) (G : SimpleGraph V) : Prop :=
  (∀ a b, G.Adj a b → a ∈ s) ∧ ∀ a ∈ s, ∀ b ∈ s, G.Reachable a b

/-- A switching between two graphs that are connected on `s`. -/
def ConnectedStep (s : Finset V) (G H : SimpleGraph V) : Prop :=
  SimpleGraph.SwitchStep G H ∧ ConnectedOn s G ∧ ConnectedOn s H

variable {s : Finset V} {G G' H : SimpleGraph V} {u : V}

/-- A switching step is undone by a switching step. -/
theorem tay_switchStep_symm (h : SimpleGraph.SwitchStep G H) : SimpleGraph.SwitchStep H G := by
  obtain ⟨a, b, c, d, h⟩ := h
  exact ⟨a, d, c, b, h.symm⟩

/-- A sequence of switchings through connected graphs is undone by another. -/
theorem tay_reflTransGen_symm (h : Relation.ReflTransGen (ConnectedStep s) G H) :
    Relation.ReflTransGen (ConnectedStep s) H G := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head ⟨tay_switchStep_symm h.1, h.2.2, h.2.1⟩ ih

/-- A sequence of switchings keeps the degrees. -/
theorem tay_card_neighborSet (h : Relation.ReflTransGen (ConnectedStep s) G H) (i : V) :
    (H.neighborSet i).ncard = (G.neighborSet i).ncard := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨⟨a, b, c, d, h⟩, -⟩ := h
    exact (h.card_neighborSet i).trans ih

/-- The last graph of a sequence of switchings through connected graphs is connected. -/
theorem tay_connectedOn (h : Relation.ReflTransGen (ConnectedStep s) G H) (hG : ConnectedOn s G) :
    ConnectedOn s H := by
  cases h with
  | refl => exact hG
  | tail _ h => exact h.2.2

/-- A switching keeps the edges between the vertices of `s`. -/
theorem tay_mem_of_switchStep (h : SimpleGraph.SwitchStep G H) (hG : ∀ a b, G.Adj a b → a ∈ s)
    (a b : V) (hab : H.Adj a b) : a ∈ s := by
  obtain ⟨u, v, x, y, h⟩ := h
  have hadj := h.adj_iff a b
  obtain ⟨huv, hxy, -⟩ := h
  rcases hadj.1 hab with h | h | h
  · exact hG a b h.1
  · rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hG _ _ huv
    · exact hG _ _ hxy.symm
  · rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hG _ _ hxy
    · exact hG _ _ huv.symm

/-- The neighbours of a vertex other than `u`, when `u` is removed. -/
theorem tay_neighborSet_delete {i : V} (hi : i ≠ u) :
    (G.deleteIncidenceSet u).neighborSet i = G.neighborSet i \ {u} := by
  ext j
  simp [SimpleGraph.deleteIncidenceSet_adj, hi]

variable [DecidableEq V]

/-- A graph is connected when it is connected without a vertex `u` that has a neighbour. -/
theorem tay_connectedOn_of_delete (hG : ∀ a b, G.Adj a b → a ∈ s) {w : V} (hw : G.Adj u w)
    (h : ConnectedOn (s.erase u) (G.deleteIncidenceSet u)) : ConnectedOn s G := by
  have key : ∀ a ∈ s, G.Reachable a w := by
    intro a ha
    by_cases hau : a = u
    · rw [hau]; exact hw.reachable
    · exact (h.2 a (mem_erase.2 ⟨hau, ha⟩) w (mem_erase.2 ⟨hw.ne', hG _ _ hw.symm⟩)).mono
        (G.deleteIncidenceSet_le u)
  exact ⟨hG, fun a ha b hb => (key a ha).trans (key b hb).symm⟩

/-- The edges of the graph without `u` are between vertices of `s` other than `u`. -/
theorem tay_mem_erase_of_delete (hG : ∀ a b, G.Adj a b → a ∈ s) (a b : V)
    (h : (G.deleteIncidenceSet u).Adj a b) : a ∈ s.erase u := by
  rw [SimpleGraph.deleteIncidenceSet_adj] at h
  exact mem_erase.2 ⟨h.2.1, hG a b h.1⟩

/-- **Exchange of a neighbour of `u`.** If `G` is connected without `u`, `y` is a neighbour of `u`,
`x` is not, and the degree of `x` is at least that of `y`, then a switching gives `u` the neighbour
`x` in place of `y` and leaves the graph connected without `u`. -/
theorem tay_exists_exchange_step [Finite V] (hG : ∀ a b, G.Adj a b → a ∈ s)
    (hconn : ConnectedOn (s.erase u) (G.deleteIncidenceSet u)) {x y : V} (hx : x ∈ s) (hxu : x ≠ u)
    (hux : ¬ G.Adj u x) (huy : G.Adj u y)
    (hle : (G.neighborSet y).ncard ≤ (G.neighborSet x).ncard) :
    ∃ G', ConnectedStep s G G' ∧ ConnectedOn (s.erase u) (G'.deleteIncidenceSet u) ∧
      G'.neighborSet u = insert x (G.neighborSet u \ {y}) := by
  have hxy : x ≠ y := fun h => hux (h ▸ huy)
  have hys : y ∈ s := hG _ _ huy.symm
  have hr := hconn.2 x (mem_erase.2 ⟨hxu, hx⟩) y (mem_erase.2 ⟨huy.ne', hys⟩)
  obtain ⟨z, hxz, hzy, hzy', hr'⟩ := tay_exists_exchange hxy hr (by
    rw [tay_neighborSet_delete hxu, tay_neighborSet_delete huy.ne',
      Set.ncard_sdiff_singleton_of_mem huy.symm,
      Set.sdiff_singleton_eq_self fun h => hux (SimpleGraph.Adj.symm h)]
    have : 0 < (G.neighborSet y).ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨u, huy.symm⟩
    omega)
  rw [SimpleGraph.deleteIncidenceSet_adj] at hxz hzy'
  obtain ⟨hxz, -, hzu⟩ := hxz
  have hzy'' : ¬ G.Adj z y := fun h => hzy' ⟨h, hzu, huy.ne'⟩
  obtain ⟨G', hsw⟩ := SimpleGraph.exists_isSwitching (G := G) huy hxz.symm hxu.symm hzy hux hzy''
    (by simp [hzu.symm, hxu.symm])
  have hadj := hsw.adj_iff
  have hstep : SimpleGraph.SwitchStep G G' := ⟨_, _, _, _, hsw⟩
  have hG' := tay_mem_of_switchStep hstep hG
  have hux' : G'.Adj u x := (hadj u x).2 (Or.inr (Or.inl rfl))
  have hdel : ∀ a b, (G.deleteIncidenceSet u).Adj a b → s(a, b) ≠ s(x, z) →
      (G'.deleteIncidenceSet u).Adj a b := by
    intro a b hab hne
    rw [SimpleGraph.deleteIncidenceSet_adj] at hab ⊢
    refine ⟨(hadj a b).2 (Or.inl ⟨hab.1, ?_, fun h => hne (h.trans Sym2.eq_swap)⟩), hab.2⟩
    simp [hab.2.1, hab.2.2]
  have hconn' : ConnectedOn (s.erase u) (G'.deleteIncidenceSet u) := by
    refine ⟨tay_mem_erase_of_delete hG', fun a ha b hb =>
      tay_reachable_of_adj (fun a b hab => ?_) (hconn.2 a ha b hb)⟩
    by_cases hne : s(a, b) = s(x, z)
    · have hxz' : (G'.deleteIncidenceSet u).Reachable x z := by
        refine SimpleGraph.Reachable.trans (hr'.mono fun a b hab => ?_)
          (SimpleGraph.Adj.reachable ?_)
        · rw [SimpleGraph.deleteEdges_adj] at hab
          exact hdel a b hab.1 hab.2
        · rw [SimpleGraph.deleteIncidenceSet_adj]
          exact ⟨((hadj z y).2 (Or.inr (Or.inr rfl))).symm, huy.ne', hzu⟩
      rcases Sym2.eq_iff.1 hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxz'
      · exact hxz'.symm
    · exact (hdel a b hab hne).reachable
  refine ⟨G', ⟨hstep, tay_connectedOn_of_delete hG huy hconn,
    tay_connectedOn_of_delete hG' hux' hconn'⟩, hconn', ?_⟩
  ext j
  simp only [SimpleGraph.mem_neighborSet, hadj, Set.mem_insert_iff, Set.mem_sdiff,
    Set.mem_singleton_iff, Sym2.congr_right]
  have h1 : s(u, j) ≠ s(z, x) := by simp [hzu.symm, hxu.symm]
  have h2 : s(u, j) ≠ s(z, y) := by simp [hzu.symm, huy.ne]
  simp only [h1, h2, not_false_eq_true, and_true, or_false]
  exact or_comm

/-- **Connecting the graph without `u`.** If `G` is connected and not connected without a vertex `u`
of the smallest degree, then a switching that keeps the neighbours of `u` and leaves `G` connected
joins components of the graph without `u`: it switches an edge that lies on a cycle and an edge of
another component. -/
theorem tay_exists_join_step [Finite V] (hG : ConnectedOn s G) (hu : u ∈ s)
    (hmin : ∀ i ∈ s, (G.neighborSet u).ncard ≤ (G.neighborSet i).ncard)
    (hconn : ¬ ConnectedOn (s.erase u) (G.deleteIncidenceSet u)) :
    ∃ G', ConnectedStep s G G' ∧ G'.neighborSet u = G.neighborSet u ∧
      (∀ a b, (G.deleteIncidenceSet u).Reachable a b → (G'.deleteIncidenceSet u).Reachable a b) ∧
      ∃ a b, ¬ (G.deleteIncidenceSet u).Reachable a b ∧
        (G'.deleteIncidenceSet u).Reachable a b := by
  set D := G.deleteIncidenceSet u with hD
  have hDadj : ∀ {a b}, D.Adj a b ↔ G.Adj a b ∧ a ≠ u ∧ b ≠ u :=
    SimpleGraph.deleteIncidenceSet_adj
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ : ∃ a ∈ s.erase u, ∃ b ∈ s.erase u, ¬ D.Reachable a b := by
    by_contra hcon
    push Not at hcon
    exact hconn ⟨tay_mem_erase_of_delete hG.1, hcon⟩
  -- `u` has at least two neighbours
  have hdeg : 2 ≤ (G.neighborSet u).ncard := by
    by_contra hlt
    have hau := (mem_erase.1 ha₀).1
    obtain ⟨r, hr⟩ := (hG.2 u hu a₀ (mem_erase.1 ha₀).2).nonempty_neighborSet_left hau.symm
    have huniq : ∀ j, G.Adj u j → j = r := fun j hj =>
      (Set.ncard_le_one_iff (Set.toFinite _)).1 (by omega) hj hr
    have key : ∀ a b, G.Reachable a b →
        D.Reachable (if a = u then r else a) (if b = u then r else b) := by
      intro a b hab
      rw [SimpleGraph.reachable_iff_reflTransGen] at hab
      induction hab with
      | refl => exact .refl _
      | @tail b c _ hbc ih =>
        refine ih.trans ?_
        by_cases hb : b = u
        · subst hb
          rw [ite_eq_left rfl, ite_eq_right hbc.ne', huniq c hbc]
        · by_cases hc : c = u
          · subst hc
            rw [ite_eq_left rfl, ite_eq_right hb, huniq b hbc.symm]
          · rw [ite_eq_right hb, ite_eq_right hc]
            exact (hDadj.2 ⟨hbc, hb, hc⟩).reachable
    have := key a₀ b₀ (hG.2 _ (mem_erase.1 ha₀).2 _ (mem_erase.1 hb₀).2)
    rw [ite_eq_right hau, ite_eq_right (mem_erase.1 hb₀).1] at this
    exact hab₀ this
  -- the vertices other than `u` have a neighbour other than `u`
  have hnbr : ∀ i ∈ s, i ≠ u → (D.neighborSet i).Nonempty := by
    intro i hi hiu
    obtain ⟨j, hj, hju⟩ := Set.exists_ne_of_one_lt_ncard (hdeg.trans (hmin i hi)) u
    exact ⟨j, hDadj.2 ⟨hj, hiu, hju⟩⟩
  -- an edge `wq` whose ends are joined without it
  obtain ⟨w, q, hwq, hwq'⟩ : ∃ w q, D.Adj w q ∧ (D.deleteEdges {s(w, q)}).Reachable w q := by
    obtain ⟨r, hr⟩ : (G.neighborSet u).Nonempty := (Set.ncard_pos (Set.toFinite _)).1 (by omega)
    have hru : r ≠ u := SimpleGraph.Adj.ne' hr
    have hrs : r ∈ s := hG.1 _ _ (SimpleGraph.Adj.symm hr)
    obtain ⟨w, q, -, h⟩ := tay_exists_edge_of_two_le (hnbr r hrs hru) (by
      intro w hrw hwr
      obtain ⟨c, hc⟩ := hrw.nonempty_neighborSet_right hwr.symm
      have hwu : w ≠ u := (hDadj.1 hc).2.1
      have hws : w ∈ s := hG.1 _ _ (hDadj.1 hc).1
      have hle := hmin w hws
      rw [hD, tay_neighborSet_delete hwu]
      by_cases huw : G.Adj w u
      · rw [Set.ncard_sdiff_singleton_of_mem huw]
        by_contra hlt
        have h2 : (G.neighborSet u).ncard = 2 := by omega
        have hpair : G.neighborSet u = {r, w} := by
          refine (Set.eq_of_subset_of_ncard_le ?_ ?_).symm
          · rintro j (rfl | rfl)
            · exact hr
            · exact huw.symm
          · rw [h2, Set.ncard_pair hwr.symm]
        -- every vertex is joined to `r` without `u`
        have hstar : ∀ j, G.Adj u j → D.Reachable r j := by
          intro j hj
          have hj' : j ∈ G.neighborSet u := hj
          rw [hpair] at hj'
          rcases hj' with rfl | rfl
          · exact .refl _
          · exact hrw
        have key : ∀ a, G.Reachable u a → a ≠ u → D.Reachable r a := by
          intro a ha
          rw [SimpleGraph.reachable_iff_reflTransGen] at ha
          induction ha with
          | refl => exact fun h => absurd rfl h
          | @tail b c _ hbc ih =>
            intro hcu
            by_cases hbu : b = u
            · exact hstar c (hbu ▸ hbc)
            · exact (ih hbu).trans (hDadj.2 ⟨hbc, hbu, hcu⟩).reachable
        rw [mem_erase] at ha₀ hb₀
        exact hab₀ ((key a₀ (hG.2 _ hu _ ha₀.2) ha₀.1).symm.trans
          (key b₀ (hG.2 _ hu _ hb₀.2) hb₀.1))
      · rw [Set.sdiff_singleton_eq_self huw]
        omega)
    exact ⟨w, q, h⟩
  -- an edge `zt` of another component
  obtain ⟨z, hz, hwz⟩ : ∃ z ∈ s.erase u, ¬ D.Reachable w z := by
    by_contra hcon
    push Not at hcon
    exact hab₀ ((hcon a₀ ha₀).symm.trans (hcon b₀ hb₀))
  obtain ⟨t, hzt⟩ := hnbr z (mem_erase.1 hz).2 (mem_erase.1 hz).1
  have hzt : D.Adj z t := hzt
  have hwt : ¬ D.Reachable w t := fun h => hwz (h.trans hzt.symm.reachable)
  have hqz : ¬ D.Reachable q z := fun h => hwz (hwq.reachable.trans h)
  obtain ⟨hGwq, hwu, hqu⟩ := hDadj.1 hwq
  obtain ⟨hGzt, hzu, htu⟩ := hDadj.1 hzt
  have hwt' : w ≠ t := fun h => hwt (h ▸ .refl _)
  have hzq' : z ≠ q := fun h => hqz (h ▸ .refl _)
  have hwz' : w ≠ z := fun h => hwz (h ▸ .refl _)
  obtain ⟨G', hsw⟩ := SimpleGraph.exists_isSwitching (G := G) hGwq hGzt hwt' hzq'
    (fun h => hwt (hDadj.2 ⟨h, hwu, htu⟩).reachable)
    (fun h => hqz (hDadj.2 ⟨h, hzu, hqu⟩).symm.reachable) (by simp [hwz', hwt'])
  have hadj := hsw.adj_iff
  have hstep : SimpleGraph.SwitchStep G G' := ⟨_, _, _, _, hsw⟩
  have hG' := tay_mem_of_switchStep hstep hG.1
  have hD'adj : ∀ {a b}, (G'.deleteIncidenceSet u).Adj a b ↔ G'.Adj a b ∧ a ≠ u ∧ b ≠ u :=
    SimpleGraph.deleteIncidenceSet_adj
  have hD'wt : (G'.deleteIncidenceSet u).Adj w t :=
    hD'adj.2 ⟨(hadj w t).2 (Or.inr (Or.inl rfl)), hwu, htu⟩
  have hD'zq : (G'.deleteIncidenceSet u).Adj z q :=
    hD'adj.2 ⟨(hadj z q).2 (Or.inr (Or.inr rfl)), hzu, hqu⟩
  -- the edge `wq` is replaced by the walk that avoids it, which stays in the component of `w`
  have hD'wq : (G'.deleteIncidenceSet u).Reachable w q := by
    have key : ∀ v, (D.deleteEdges {s(w, q)}).Reachable w v →
        D.Reachable w v ∧ (G'.deleteIncidenceSet u).Reachable w v := by
      intro v hv
      rw [SimpleGraph.reachable_iff_reflTransGen] at hv
      induction hv with
      | refl => exact ⟨.refl _, .refl _⟩
      | @tail b c _ hbc ih =>
        rw [SimpleGraph.deleteEdges_adj] at hbc
        obtain ⟨hbc, hne⟩ := hbc
        refine ⟨ih.1.trans hbc.reachable, ih.2.trans (hD'adj.2 ⟨(hadj b c).2 (Or.inl
          ⟨(hDadj.1 hbc).1, hne, fun h => ?_⟩), (hDadj.1 hbc).2⟩).reachable⟩
        rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact hwz ih.1
        · exact hwt ih.1
    exact (key q hwq').2
  have hD'zt : (G'.deleteIncidenceSet u).Reachable z t :=
    hD'zq.reachable.trans (hD'wq.symm.trans hD'wt.reachable)
  have hmono : ∀ a b, D.Adj a b → (G'.deleteIncidenceSet u).Reachable a b := by
    intro a b hab
    by_cases h1 : s(a, b) = s(w, q)
    · rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hD'wq
      · exact hD'wq.symm
    · by_cases h2 : s(a, b) = s(z, t)
      · rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hD'zt
        · exact hD'zt.symm
      · exact (hD'adj.2 ⟨(hadj a b).2 (Or.inl ⟨(hDadj.1 hab).1, h1, h2⟩),
          (hDadj.1 hab).2⟩).reachable
  have hN : ∀ j, G'.Adj u j ↔ G.Adj u j := by
    intro j
    rw [hadj]
    simp [hwu.symm, hqu.symm, hzu.symm, htu.symm]
  refine ⟨G', ⟨hstep, hG, hG', fun a ha b hb => tay_reachable_of_adj (fun a b hab => ?_)
    (hG.2 a ha b hb)⟩, Set.ext hN, fun a b => tay_reachable_of_adj hmono,
    w, z, hwz, hD'wq.trans hD'zq.symm.reachable⟩
  by_cases hau : a = u
  · subst hau
    exact ((hN b).2 hab).reachable
  · by_cases hbu : b = u
    · subst hbu
      exact ((hN a).2 hab.symm).symm.reachable
    · exact (hmono a b (hDadj.2 ⟨hab, hau, hbu⟩)).mono (G'.deleteIncidenceSet_le u)

/-- Switchings through connected graphs that keep the neighbours of a vertex `u` of the smallest
degree make the graph without `u` connected. -/
theorem tay_exists_connectedOn_delete [Finite V] (hG : ConnectedOn s G) (hu : u ∈ s)
    (hmin : ∀ i ∈ s, (G.neighborSet u).ncard ≤ (G.neighborSet i).ncard) :
    ∃ G', Relation.ReflTransGen (ConnectedStep s) G G' ∧ G'.neighborSet u = G.neighborSet u ∧
      ConnectedOn (s.erase u) (G'.deleteIncidenceSet u) := by
  obtain ⟨n, hn⟩ : ∃ n, {p : V × V | ¬ (G.deleteIncidenceSet u).Reachable p.1 p.2}.ncard = n :=
    ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  by_cases hconn : ConnectedOn (s.erase u) (G.deleteIncidenceSet u)
  · exact ⟨G, .refl, rfl, hconn⟩
  · obtain ⟨G₁, hstep, hN, hmono, a, b, hab, hab'⟩ := tay_exists_join_step hG hu hmin hconn
    have hcard := tay_card_neighborSet (.single hstep)
    obtain ⟨G', h1, h2, h3⟩ := ih _ (by
      rw [← hn]
      refine Set.ncard_lt_ncard (Set.ssubset_iff_exists.2 ⟨?_, (a, b), hab, fun h => h hab'⟩)
      exact fun p hp h => hp (hmono _ _ h)) hstep.2.2
      (fun i hi => by rw [hcard, hcard]; exact hmin i hi) rfl
    exact ⟨G', .head hstep h1, h2.trans hN, h3⟩

/-- Two graphs with the same degrees, both connected without `u`, are changed by exchanges of
neighbours of `u` into graphs in which `u` has the same neighbours. -/
theorem tay_exists_neighborSet_eq [Finite V] (hG : ConnectedOn s G) (hH : ConnectedOn s H)
    (hG' : ConnectedOn (s.erase u) (G.deleteIncidenceSet u))
    (hH' : ConnectedOn (s.erase u) (H.deleteIncidenceSet u))
    (hdeg : ∀ i, (G.neighborSet i).ncard = (H.neighborSet i).ncard) :
    ∃ G₁ H₁, Relation.ReflTransGen (ConnectedStep s) G G₁ ∧
      Relation.ReflTransGen (ConnectedStep s) H H₁ ∧ G₁.neighborSet u = H₁.neighborSet u ∧
      ConnectedOn (s.erase u) (G₁.deleteIncidenceSet u) ∧
      ConnectedOn (s.erase u) (H₁.deleteIncidenceSet u) := by
  obtain ⟨n, hn⟩ : ∃ n, (G.neighborSet u \ H.neighborSet u).ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing G H with
  | _ n ih =>
  by_cases hsub : G.neighborSet u ⊆ H.neighborSet u
  · exact ⟨G, H, .refl, .refl, Set.eq_of_subset_of_ncard_le hsub (hdeg u).ge, hG', hH'⟩
  · obtain ⟨y, hy, hy'⟩ := Set.not_subset.1 hsub
    obtain ⟨x, hx, hx'⟩ : ∃ x ∈ H.neighborSet u, x ∉ G.neighborSet u := by
      by_contra hcon
      push Not at hcon
      exact hsub (Set.eq_of_subset_of_ncard_le hcon (hdeg u).le).ge
    have hlt : ((G.neighborSet u \ H.neighborSet u) \ {y}).ncard < n := by
      rw [← hn]
      exact Set.ncard_sdiff_singleton_lt_of_mem ⟨hy, hy'⟩
    rcases le_total (G.neighborSet y).ncard (G.neighborSet x).ncard with hle | hle
    · obtain ⟨G₂, hstep, hG₂, hN⟩ := tay_exists_exchange_step hG.1 hG'
        (hH.1 _ _ (SimpleGraph.Adj.symm hx)) (SimpleGraph.Adj.ne' hx) hx' hy hle
      have hcard := tay_card_neighborSet (.single hstep)
      obtain ⟨G₁, H₁, h1, h2, h3⟩ := ih _ (lt_of_le_of_lt (Set.ncard_le_ncard (by
        rw [hN]
        rintro j ⟨rfl | ⟨hj, hjy⟩, hj'⟩
        · exact absurd hx hj'
        · exact ⟨⟨hj, hj'⟩, hjy⟩)) hlt) hstep.2.2 hH hG₂ hH'
        (fun i => by rw [hcard, hdeg]) rfl
      exact ⟨G₁, H₁, .head hstep h1, h2, h3⟩
    · obtain ⟨H₂, hstep, hH₂, hN⟩ := tay_exists_exchange_step hH.1 hH'
        (hG.1 _ _ (SimpleGraph.Adj.symm hy)) (SimpleGraph.Adj.ne' hy) hy' hx
        (by rw [← hdeg, ← hdeg]; exact hle)
      have hcard := tay_card_neighborSet (.single hstep)
      obtain ⟨G₁, H₁, h1, h2, h3⟩ := ih _ (lt_of_le_of_lt (Set.ncard_le_ncard (by
        rw [hN]
        rintro j ⟨hj, hj'⟩
        have h1 : j ≠ y := fun h => hj' (Or.inl h)
        have h2 : j ≠ x := fun h => hx' (h ▸ hj)
        exact ⟨⟨hj, fun h => hj' (Or.inr ⟨h, h2⟩)⟩, h1⟩)) hlt) hG hstep.2.2 hG' hH₂
        (fun i => by rw [hcard, hdeg]) rfl
      exact ⟨G₁, H₁, h1, .head hstep h2, h3⟩

omit [DecidableEq V] in
/-- A switching of the graph without `u` is one of the graph, with the same neighbours of `u`. -/
theorem tay_exists_lift {B : SimpleGraph V}
    (h : SimpleGraph.SwitchStep (G.deleteIncidenceSet u) B) :
    ∃ G', SimpleGraph.SwitchStep G G' ∧ G'.deleteIncidenceSet u = B ∧
      G'.neighborSet u = G.neighborSet u := by
  obtain ⟨a, b, c, d, h⟩ := h
  have hB := h.adj_iff
  obtain ⟨hab, hcd, had, hcb, had', hcb', hne, -⟩ := h
  simp only [SimpleGraph.deleteIncidenceSet_adj] at hab hcd had' hcb' hB
  obtain ⟨hab, hau, hbu⟩ := hab
  obtain ⟨hcd, hcu, hdu⟩ := hcd
  obtain ⟨G', hsw⟩ := SimpleGraph.exists_isSwitching (G := G) hab hcd had hcb
    (fun h => had' ⟨h, hau, hdu⟩) (fun h => hcb' ⟨h, hcu, hbu⟩) hne
  have hadj := hsw.adj_iff
  refine ⟨G', ⟨_, _, _, _, hsw⟩, ?_, ?_⟩
  · ext i j
    rw [SimpleGraph.deleteIncidenceSet_adj, hadj, hB]
    have h1 : s(i, j) = s(a, d) → i ≠ u ∧ j ≠ u := fun h => by
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨hau, hdu⟩, ⟨hdu, hau⟩]
    have h2 : s(i, j) = s(c, b) → i ≠ u ∧ j ≠ u := fun h => by
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨hcu, hbu⟩, ⟨hbu, hcu⟩]
    tauto
  · ext j
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet, hadj]
    simp [hau.symm, hbu.symm, hcu.symm, hdu.symm]

/-- A graph is determined by the neighbours of `u` and the graph without `u`. -/
theorem tay_eq_of_delete (hN : G.neighborSet u = H.neighborSet u)
    (h : G.deleteIncidenceSet u = H.deleteIncidenceSet u) : G = H := by
  have hu : ∀ j, G.Adj u j ↔ H.Adj u j := fun j => Set.ext_iff.1 hN j
  ext i j
  by_cases hi : i = u
  · rw [hi, hu]
  by_cases hj : j = u
  · rw [hj, G.adj_comm, H.adj_comm, hu]
  have := congrArg (fun K : SimpleGraph V => K.Adj i j) h
  simpa [SimpleGraph.deleteIncidenceSet_adj, hi, hj] using this

/-- Two graphs that are connected on `s`, with the same degrees, are joined by switchings through
graphs that are connected on `s`: induction on `s`, by the removal of a vertex of the smallest
degree. -/
theorem tay_reflTransGen_connectedStep [Finite V] (hG : ConnectedOn s G) (hH : ConnectedOn s H)
    (hdeg : ∀ i, (G.neighborSet i).ncard = (H.neighborSet i).ncard) :
    Relation.ReflTransGen (ConnectedStep s) G H := by
  induction hn : #s using Nat.strong_induction_on generalizing s G H with
  | _ n ih =>
  have hbot : (∀ i ∈ s, G.neighborSet i = ∅) → G = H := by
    intro h
    have h1 : ∀ i j, ¬ G.Adj i j := fun i j hij => by
      have : j ∈ G.neighborSet i := hij
      rw [h i (hG.1 i j hij)] at this
      exact this
    have h2 : ∀ i j, ¬ H.Adj i j := fun i j hij => by
      have := hdeg i
      rw [h i (hH.1 i j hij), Set.ncard_empty, eq_comm, Set.ncard_eq_zero] at this
      exact (Set.ext_iff.1 this j).1 hij
    ext i j
    exact iff_of_false (h1 i j) (h2 i j)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [hbot (by simp)]
  obtain ⟨u, hu, hmin⟩ := exists_min_image s (fun i => (G.neighborSet i).ncard) hs
  by_cases h0 : G.neighborSet u = ∅
  · rw [hbot fun i hi => ?_]
    have : i = u := by
      by_contra hiu
      exact (hG.2 u hu i hi).nonempty_neighborSet_left (Ne.symm hiu) |>.ne_empty h0
    rw [this, h0]
  obtain ⟨G₁, hGG₁, hN₁, hG₁⟩ := tay_exists_connectedOn_delete hG hu hmin
  obtain ⟨H₁, hHH₁, -, hH₁⟩ := tay_exists_connectedOn_delete hH hu
    (fun i hi => by rw [← hdeg, ← hdeg]; exact hmin i hi)
  obtain ⟨G₂, H₂, hG₁₂, hH₁₂, hN, hG₂, hH₂⟩ := tay_exists_neighborSet_eq
    (tay_connectedOn hGG₁ hG) (tay_connectedOn hHH₁ hH) hG₁ hH₁
    (fun i => by rw [tay_card_neighborSet hGG₁, tay_card_neighborSet hHH₁, hdeg])
  have hGG₂ := hGG₁.trans hG₁₂
  have hHH₂ := hHH₁.trans hH₁₂
  have hpos : (G₂.neighborSet u).Nonempty := by
    rw [← Set.ncard_pos, tay_card_neighborSet hGG₂, Set.ncard_pos]
    exact Set.ne_empty_iff_nonempty.1 h0
  -- the graphs without `u`
  have hdel : Relation.ReflTransGen (ConnectedStep (s.erase u)) (G₂.deleteIncidenceSet u)
      (H₂.deleteIncidenceSet u) := by
    refine ih _ ?_ hG₂ hH₂ (fun i => ?_) rfl
    · rw [← hn]
      exact card_erase_lt_of_mem hu
    · by_cases hi : i = u
      · have : ∀ K : SimpleGraph V, (K.deleteIncidenceSet u).neighborSet u = ∅ := fun K => by
          ext j
          simp [SimpleGraph.deleteIncidenceSet_adj]
        rw [hi, this, this]
      · have hd : (G₂.neighborSet i).ncard = (H₂.neighborSet i).ncard := by
          rw [tay_card_neighborSet hGG₂, tay_card_neighborSet hHH₂, hdeg]
        have hiff : u ∈ G₂.neighborSet i ↔ u ∈ H₂.neighborSet i := by
          rw [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet, G₂.adj_comm, H₂.adj_comm]
          exact Set.ext_iff.1 hN i
        rw [tay_neighborSet_delete hi, tay_neighborSet_delete hi]
        by_cases hui : u ∈ G₂.neighborSet i
        · rw [Set.ncard_sdiff_singleton_of_mem hui, Set.ncard_sdiff_singleton_of_mem (hiff.1 hui),
            hd]
        · rw [Set.sdiff_singleton_eq_self hui, Set.sdiff_singleton_eq_self (hiff.not.1 hui), hd]
  -- the switchings without `u` are switchings with `u`
  have hlift : ∀ B, Relation.ReflTransGen (ConnectedStep (s.erase u)) (G₂.deleteIncidenceSet u) B →
      ∃ K, Relation.ReflTransGen (ConnectedStep s) G₂ K ∧ K.deleteIncidenceSet u = B ∧
        K.neighborSet u = G₂.neighborSet u := by
    intro B hB
    induction hB with
    | refl => exact ⟨G₂, .refl, rfl, rfl⟩
    | tail _ hstep ih' =>
      obtain ⟨K, hK, rfl, hKN⟩ := ih'
      obtain ⟨K', hKK', rfl, hN'⟩ := tay_exists_lift hstep.1
      have hKc := tay_connectedOn hK (tay_connectedOn hGG₂ hG)
      obtain ⟨w, hw⟩ := hpos
      have hw' : K'.Adj u w := by
        rw [← SimpleGraph.mem_neighborSet, hN', hKN]
        exact hw
      exact ⟨K', hK.tail ⟨hKK', hKc, tay_connectedOn_of_delete
        (tay_mem_of_switchStep hKK' hKc.1) hw' hstep.2.2⟩, rfl, hN'.trans hKN⟩
  obtain ⟨K, hK, hKdel, hKN⟩ := hlift _ hdel
  obtain rfl := tay_eq_of_delete (hKN.trans hN) hKdel
  exact (hGG₂.trans hK).trans (tay_reflTransGen_symm hHH₂)

end ConnectedOn

/-- Any connected simple graph is transformed into any other with the same degrees by switchings
through connected graphs.

Proof: an argument of this formalization, by induction on the number of vertices. Let `u` be a
vertex of the smallest degree. If the graph without `u` is not connected, then one of its components
has an edge on a cycle, and the switching of this edge and an edge of another component joins these
components and keeps the neighbours of `u` (`tay_exists_join_step`). When the graph without `u` is
connected, a neighbour `y` of `u` is replaced by a vertex `x` of at least the same degree: `x` has a
neighbour `z`, not adjacent to `y`, such that `x` and `y` remain joined without the edge `xz`, and
the switching of `uy`, `xz` into `ux`, `yz` leaves the graph without `u` connected
(`tay_exists_exchange_step`). One or the other of the two graphs is changed in this way until `u`
has the same neighbours in both, and then `u` is removed. -/
theorem connected_switching_connected [Finite V] {G H : SimpleGraph V} (hG : G.Connected)
    (hH : H.Connected) (hdeg : ∀ i, Nat.card (G.neighborSet i) = Nat.card (H.neighborSet i)) :
    Relation.ReflTransGen (fun A B => SimpleGraph.SwitchStep A B ∧ B.Connected) G H := by
  classical
  have := Fintype.ofFinite V
  have := hG.nonempty
  have hiff : ∀ K : SimpleGraph V, ConnectedOn univ K ↔ K.Connected := fun K =>
    ⟨fun h => ⟨fun a b => h.2 a (mem_univ _) b (mem_univ _)⟩,
      fun h => ⟨fun _ _ _ => mem_univ _, fun a _ b _ => h.preconnected a b⟩⟩
  exact Relation.ReflTransGen.mono (fun _ B h => ⟨h.1, (hiff B).1 h.2.2⟩) _ _
    (tay_reflTransGen_connectedStep ((hiff G).2 hG) ((hiff H).2 hH) hdeg)

end External.Taylor1981
