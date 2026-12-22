module

public import Fosdick2018.Graph.Paths
public import Fosdick2018.Section2.Connected

/-! # Section 3.2: double edge swaps connect the connected multigraphs

The paper asserts that any connected graph can be rewired to any other, and cites Taylor 1981 and
Bienstock and Günlük 1994. Taylor's theorem is for simple graphs, multigraphs and pseudographs. For
simple graphs it is `External/Taylor1981/Connected.lean`; for the graphs that may have multiedges it
is proved here, by an argument of this formalization. The argument grows a set `F` of edges that
both graphs have, and that connects a set `A` of vertices with a root. As long as `A` is not the set
of all the vertices, an edge `(u,v)` of the second graph leaves `A`, and a double edge swap of an
edge `(u,x)` and an edge `(v,y)` outside of `F` creates it in the first graph; for the right `(u,v)`
and `y` the graph stays connected (`con_extend`). When the swap would create a self-loop, `x = y`,
and self-loops are not allowed, two swaps with an edge `(p,q)` away from `x` avoid the self-loop
(`con_detour`). When `F` connects all the vertices, every graph that contains `F` is connected, and
the swaps of Lemmas 2.4 and 2.10 on the other edges transform the first graph into the second. -/

@[expose] public section

open Finset

namespace Fosdick2018

/-! ### Paths in a graph that loses and gains edges -/

section Joined

variable {W : Type*} {G H R P : LoopyMultigraph W} {i j : W}

theorem con_joined_mono (h : G ≤ H) (hij : Joined G i j) : Joined H i j :=
  joined_of_edges (fun _ _ hab => .single (Multiset.mem_of_le h hab)) hij

/-- A path of `R + P` is a path of `R`, or `R` joins its start to an end of an edge of `P`. -/
theorem con_joined_add (h : Joined (R + P) i j) :
    Joined R i j ∨ ∃ a b, s(a, b) ∈ P ∧ Joined R i a := by
  induction h with
  | refl => exact .inl .refl
  | @tail a b _ hab ih =>
    rcases ih with ih | ih
    · rcases Multiset.mem_add.1 hab with hab | hab
      · exact .inl (ih.tail hab)
      · exact .inr ⟨a, b, hab, ih⟩
    · exact .inr ih

/-- The last edge `(y,v)` of a path from `u` to `v`: the edges that do not meet `v` join `u` to
`y`. -/
theorem con_exists_last [DecidableEq W] {u v : W} (h : Joined R u v) (huv : u ≠ v) :
    ∃ y, y ≠ v ∧ s(y, v) ∈ R ∧ Joined (R.filter fun e => v ∉ e) u y := by
  have key : ∀ w, Joined R u w → (w ≠ v ∧ Joined (R.filter fun e => v ∉ e) u w) ∨
      ∃ y, y ≠ v ∧ s(y, v) ∈ R ∧ Joined (R.filter fun e => v ∉ e) u y := by
    intro w hw
    induction hw with
    | refl => exact .inl ⟨huv, .refl⟩
    | @tail a b _ hab ih =>
      rcases ih with ⟨hav, ih⟩ | ih
      · by_cases hbv : b = v
        · exact .inr ⟨a, hav, hbv ▸ hab, ih⟩
        · refine .inl ⟨hbv, ih.tail (Multiset.mem_filter.2 ⟨hab, ?_⟩)⟩
          rw [Sym2.mem_iff]
          exact fun hc => hc.elim (fun hc => hav hc.symm) fun hc => hbv hc.symm
      · exact .inr ih
  rcases key v h with ⟨hc, -⟩ | h
  · exact absurd rfl hc
  · exact h

/-- A graph stays connected when two edges are replaced, if the new graph joins their ends. -/
theorem con_isConnected_of_pair {Q : LoopyMultigraph W} {u x v y : W}
    (h : IsConnected (R + {s(u, x), s(v, y)})) (hux : Joined (R + Q) u x)
    (hvy : Joined (R + Q) v y) : IsConnected (R + Q) := by
  refine ⟨h.1, fun i j => joined_of_edges (fun a b hab => ?_) (h.2 i j)⟩
  rw [Multiset.mem_add, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
    Sym2.eq_iff, Sym2.eq_iff] at hab
  rcases hab with hab | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact .single (Multiset.mem_add.2 (.inl hab))
  · exact hux
  · exact joined_symm hux
  · exact hvy
  · exact joined_symm hvy

/-- Let `A` contain the root `r` of a connected graph. If every edge that leaves `A` ends at a
vertex of degree one, then every vertex outside of `A` has a neighbour in `A`. -/
theorem con_exists_adj [DecidableEq W] {A : W → Prop} {r : W} (hr : A r)
    (hG : ∀ w, Joined G r w) (h : ∀ u v, s(u, v) ∈ G → A u → ¬ A v → degree G v ≤ 1) (w : W) :
    A w ∨ ∃ a, A a ∧ s(a, w) ∈ G := by
  induction hG w with
  | refl => exact .inl hr
  | @tail b c _ hbc ih =>
    by_cases hb : A b
    · exact .inr ⟨b, hb, hbc⟩
    · obtain ⟨a, ha, hab⟩ := ih.resolve_left hb
      by_cases hca : c = a
      · exact .inl (hca ▸ ha)
      · exfalso
        have hne : a ≠ b := fun hc => hb (hc ▸ ha)
        have h1 := h a b hab ha hb
        rw [Sym2.eq_swap] at hab
        have h2 := degree_erase hab hne.symm
        have h3 : s(b, c) ∈ G.erase s(b, a) := (Multiset.mem_erase_of_ne fun he => by
          rcases Sym2.eq_iff.1 he with ⟨-, h3⟩ | ⟨h3, -⟩
          · exact hca h3
          · exact hne h3.symm).2 hbc
        have := degree_pos_of_mem h3
        omega

end Joined

/-! ### The degree of a vertex in a graph without self-loops -/

section Degree

variable {W : Type*} [DecidableEq W] {M : LoopyMultigraph W} {x : W}

theorem con_count_eq_zero {e : Sym2 W} (h : x ∉ e) : e.toMultiset.count x = 0 :=
  Multiset.count_eq_zero_of_notMem fun hc => h (Sym2.mem_toMultiset.1 hc)

theorem con_degree_le_card (h : ∀ e ∈ M, ¬ e.IsDiag) : degree M x ≤ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons e M ih =>
    rw [degree_cons, Multiset.card_cons]
    have h1 := ih fun e he => h e (Multiset.mem_cons_of_mem he)
    have h2 : e.toMultiset.count x ≤ 1 := by
      have := h e (Multiset.mem_cons_self _ _)
      induction e with
      | h u v =>
        have huv : u ≠ v := this
        rw [count_toMultiset_mk]
        split_ifs with h3 h4
        · exact absurd (h3.symm.trans h4) huv
        all_goals omega
    omega

/-- In a graph without self-loops, an edge away from `x` makes the degree of `x` less than the
number of edges. -/
theorem con_degree_lt_card (h : ∀ e ∈ M, ¬ e.IsDiag) {e : Sym2 W} (he : e ∈ M) (hx : x ∉ e) :
    degree M x < M.card := by
  obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem he
  rw [degree_cons, con_count_eq_zero hx, Multiset.card_cons]
  have := con_degree_le_card (x := x) fun e he => h e (Multiset.mem_cons_of_mem he)
  omega

/-- When the degree of `x` is less than the number of edges, some edge is away from `x`. -/
theorem con_exists_notMem (h : degree M x < M.card) : ∃ e ∈ M, x ∉ e := by
  by_contra hc
  push Not at hc
  refine absurd h (not_lt.2 ?_)
  clear h
  induction M using Multiset.induction_on with
  | empty => simp
  | cons e M ih =>
    rw [degree_cons, Multiset.card_cons]
    have h1 := ih fun e he => hc e (Multiset.mem_cons_of_mem he)
    have h2 : 0 < e.toMultiset.count x :=
      Multiset.count_pos.2 (Sym2.mem_toMultiset.2 (hc e (Multiset.mem_cons_self _ _)))
    omega

end Degree

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ} {κ : Kind}

theorem mem_connectedSpace {G : LoopyMultigraph V} :
    G ∈ connectedSpace κ k ↔ G ∈ vertexSpace κ k ∧ IsConnected G := by
  classical exact mem_filter

theorem connectedSpace_subset (κ : Kind) (k : V → ℕ) :
    connectedSpace κ k ⊆ vertexSpace .loopyMultigraph k := fun _ hG =>
  vertexSpace_subset _ _ (mem_connectedSpace.1 hG).1

/-! ### Swaps through connected multigraphs -/

/-- For a kind with multiedges, the connected graphs of the space are those with the degrees `k_i`
and, when self-loops are not allowed, without self-loops. -/
theorem con_mem (hκ : κ.multiedges = true) {G : LoopyMultigraph V} :
    G ∈ connectedSpace κ k ↔
      (∀ i, degree G i = k i) ∧ (κ.loops = false → ∀ e ∈ G, ¬ e.IsDiag) ∧ IsConnected G := by
  simp [mem_connectedSpace, Kind.Allows, hκ, and_assoc]

/-- The swap `(u,x), (v,y) ⇝ (u,v), (x,y)` stays in the space when the new graph is connected, and
the swap creates no self-loop that is not allowed. -/
theorem con_step (hκ : κ.multiedges = true) {R : LoopyMultigraph V} {u x v y : V}
    (hG : R + {s(u, x), s(v, y)} ∈ connectedSpace κ k)
    (hl : κ.loops = false → u ≠ v ∧ x ≠ y) (hc : IsConnected (R + {s(u, v), s(x, y)})) :
    SwapsWithin (connectedSpace κ k) (R + {s(u, x), s(v, y)}) (R + {s(u, v), s(x, y)}) := by
  have hs : IsSwap (R + {s(u, x), s(v, y)}) (R + {s(u, v), s(x, y)}) :=
    isSwap_iff_exists_add.2 ⟨R, u, x, v, y, rfl, rfl⟩
  rw [con_mem hκ] at hG
  refine .single ⟨hs, (con_mem hκ).2 ⟨fun i => (hs.degree_eq i).trans (hG.1 i), fun h0 e he => ?_,
    hc⟩⟩
  rw [Multiset.mem_add, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at he
  rcases he with he | rfl | rfl
  · exact hG.2.1 h0 e (Multiset.mem_add.2 (.inl he))
  · exact (hl h0).1
  · exact (hl h0).2

/-- The edges `(u,x), (v,x), (p,q)` become `(u,v), (p,x), (x,q)` by the swaps
`(u,x), (p,q) ⇝ (u,p), (x,q)` and `(u,p), (v,x) ⇝ (u,v), (p,x)`, through connected graphs without
new self-loops, when the other edges join `x` to `p` or to `u`. -/
theorem con_route (hκ : κ.multiedges = true) {R : LoopyMultigraph V} {u v x p q : V}
    (hG : R + {s(u, x), s(v, x), s(p, q)} ∈ connectedSpace κ k)
    (hc : IsConnected (R + {s(u, v), s(p, q)})) (huv : u ≠ v) (hpu : p ≠ u)
    (hpx : p ≠ x) (hqx : q ≠ x) (hx : Joined R x p ∨ Joined R x u) :
    SwapsWithin (connectedSpace κ k) (R + {s(u, x), s(v, x), s(p, q)})
      (R + {s(u, v), s(p, x), s(x, q)}) := by
  have e1 : R + {s(u, x), s(v, x), s(p, q)} = (s(v, x) ::ₘ R) + {s(u, x), s(p, q)} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  have e2 : (s(v, x) ::ₘ R) + {s(u, p), s(x, q)} = (s(x, q) ::ₘ R) + {s(u, p), s(v, x)} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  have e3 : R + {s(u, v), s(p, x), s(x, q)} = (s(x, q) ::ₘ R) + {s(u, v), s(p, x)} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  have hc2 : IsConnected (R + {s(u, v), s(p, x), s(x, q)}) :=
    con_isConnected_of_pair hc (.single (by simp)) (.tail (b := x) (.single (by simp)) (by simp))
  rw [e1] at hG ⊢
  rw [e3] at hc2 ⊢
  have hup : Joined ((s(v, x) ::ₘ R) + {s(u, p), s(x, q)}) u p := .single (by simp)
  have hxq : Joined ((s(v, x) ::ₘ R) + {s(u, p), s(x, q)}) x q := .single (by simp)
  have hle : R ≤ (s(v, x) ::ₘ R) + {s(u, p), s(x, q)} :=
    (Multiset.le_cons_self _ _).trans (Multiset.le_add_right _ _)
  have hxu : Joined ((s(v, x) ::ₘ R) + {s(u, p), s(x, q)}) x u := by
    rcases hx with hx | hx
    · exact (con_joined_mono hle hx).trans (joined_symm hup)
    · exact con_joined_mono hle hx
  have h1 := con_step hκ hG (fun _ => ⟨hpu.symm, hqx.symm⟩) (con_isConnected_of_pair
    (mem_connectedSpace.1 hG).2 (joined_symm hxu)
    ((joined_symm (hxu.trans hup)).trans hxq))
  have h2 := h1.mem hG
  refine h1.trans ?_
  rw [e2] at h2 ⊢
  exact con_step hκ h2 (fun _ => ⟨huv, hpx⟩) hc2

/-- The edges `(u,x), (v,x), (p,q)` become `(u,v), (p,x), (x,q)` by two double edge swaps through
connected graphs without new self-loops, when the swap `(u,x), (v,x) ⇝ (u,v), (x,x)` leaves the
graph connected. -/
theorem con_detour (hκ : κ.multiedges = true) {R : LoopyMultigraph V} {u v x p q : V}
    (hG : R + {s(u, x), s(v, x), s(p, q)} ∈ connectedSpace κ k)
    (hc : IsConnected (R + {s(u, v), s(p, q)})) (huv : u ≠ v) (hpq : p ≠ q) (hux : u ≠ x)
    (hpx : p ≠ x) (hqx : q ≠ x) :
    SwapsWithin (connectedSpace κ k) (R + {s(u, x), s(v, x), s(p, q)})
      (R + {s(u, v), s(p, x), s(x, q)}) := by
  -- The other routes exchange the names of `u` and `v`, or those of `p` and `q`.
  have r2 : (Joined R x q ∨ Joined R x u) → q ≠ u → SwapsWithin (connectedSpace κ k)
      (R + {s(u, x), s(v, x), s(p, q)}) (R + {s(u, v), s(p, x), s(x, q)}) := fun hx hqu => by
    have e : ({s(u, v), s(p, x), s(x, q)} : LoopyMultigraph V) = {s(u, v), s(q, x), s(x, p)} := by
      rw [Sym2.eq_swap (a := q), Sym2.eq_swap (a := x) (b := p)]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
    rw [e, Sym2.eq_swap (a := p) (b := q)]
    rw [Sym2.eq_swap (a := p) (b := q)] at hG hc
    exact con_route hκ hG hc huv hqu hqx hpx hx
  have e : ({s(u, x), s(v, x), s(p, q)} : LoopyMultigraph V) = {s(v, x), s(u, x), s(p, q)} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  have r3 : (Joined R x p ∨ Joined R x v) → p ≠ v → SwapsWithin (connectedSpace κ k)
      (R + {s(u, x), s(v, x), s(p, q)}) (R + {s(u, v), s(p, x), s(x, q)}) := fun hx hpv => by
    rw [e, Sym2.eq_swap (a := u) (b := v)]
    rw [e] at hG
    rw [Sym2.eq_swap (a := u) (b := v)] at hc
    exact con_route hκ hG hc huv.symm hpv hpx hqx hx
  have r4 : (Joined R x q ∨ Joined R x v) → q ≠ v → SwapsWithin (connectedSpace κ k)
      (R + {s(u, x), s(v, x), s(p, q)}) (R + {s(u, v), s(p, x), s(x, q)}) := fun hx hqv => by
    have e' : ({s(u, v), s(p, x), s(x, q)} : LoopyMultigraph V) = {s(v, u), s(q, x), s(x, p)} := by
      rw [Sym2.eq_swap (a := q), Sym2.eq_swap (a := x) (b := p), Sym2.eq_swap (a := v)]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
    rw [e, e', Sym2.eq_swap (a := p) (b := q)]
    rw [e, Sym2.eq_swap (a := p) (b := q)] at hG
    rw [Sym2.eq_swap (a := u) (b := v), Sym2.eq_swap (a := p) (b := q)] at hc
    exact con_route hκ hG hc huv.symm hqv hqx hpx hx
  have r1 := con_route hκ hG hc huv (hpx := hpx) (hqx := hqx)
  -- The edges of `R` join `x` to one of `u`, `v`, `p` and `q`.
  have hx : Joined R x u ∨ Joined R x v ∨ Joined R x p ∨ Joined R x q := by
    rcases con_joined_add (hc.2 x u) with h | ⟨a, b, hab, h⟩
    · exact .inl h
    · rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, Sym2.eq_iff,
        Sym2.eq_iff] at hab
      rcases hab with (⟨rfl, -⟩ | ⟨rfl, -⟩) | (⟨rfl, -⟩ | ⟨rfl, -⟩)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
  rcases hx with hx | hx | hx | hx
  · by_cases hpu : p = u
    · exact r2 (.inr hx) fun hqu => hpq (hpu.trans hqu.symm)
    · exact r1 hpu (.inr hx)
  · by_cases hpv : p = v
    · exact r4 (.inr hx) fun hqv => hpq (hpv.trans hqv.symm)
    · exact r3 (.inr hx) hpv
  · by_cases hpu : p = u
    · exact r3 (.inl hx) fun hpv => huv (hpu.symm.trans hpv)
    · exact r1 hpu (.inl hx)
  · by_cases hqu : q = u
    · exact r4 (.inl hx) fun hqv => huv (hqu.symm.trans hqv)
    · exact r2 (.inl hx) hqu

/-- The connected graphs `G` and `H` have the edges `F`, and `H` also has the edge `(u,v)`. If the
swap `(u,x), (v,y) ⇝ (u,v), (x,y)` of edges of `G` outside of `F` leaves `G` connected, then double
edge swaps through connected graphs of the same kind give `G` the edge `(u,v)`, and keep `F`. -/
theorem con_create (hκ : κ.multiedges = true) {F R H : LoopyMultigraph V} {u v x y : V}
    (hG : R + {s(u, x), s(v, y)} ∈ connectedSpace κ k) (hH : H ∈ connectedSpace κ k)
    (hR : F ≤ R) (hF : s(u, v) ::ₘ F ≤ H) (huv : u ≠ v) (hj : Joined R u y ∨ Joined R x v) :
    ∃ G', SwapsWithin (connectedSpace κ k) (R + {s(u, x), s(v, y)}) G' ∧ s(u, v) ::ₘ F ≤ G' := by
  have hG' := (con_mem hκ).1 hG
  have hH' := (con_mem hκ).1 hH
  have huv' : Joined (R + {s(u, v), s(x, y)}) u v := .single (by simp)
  have hxy' : Joined (R + {s(u, v), s(x, y)}) x y := .single (by simp)
  have hR' : R ≤ R + {s(u, v), s(x, y)} := Multiset.le_add_right _ _
  have hc : IsConnected (R + {s(u, v), s(x, y)}) := by
    rcases hj with hj | hj
    · have hj := con_joined_mono hR' hj
      exact con_isConnected_of_pair hG'.2.2 (hj.trans (joined_symm hxy'))
        ((joined_symm huv').trans hj)
    · have hj := con_joined_mono hR' hj
      exact con_isConnected_of_pair hG'.2.2 (huv'.trans (joined_symm hj))
        ((joined_symm hj).trans hxy')
  by_cases hl : κ.loops = false → u ≠ v ∧ x ≠ y
  · refine ⟨_, con_step hκ hG hl hc, ?_⟩
    calc s(u, v) ::ₘ F ≤ s(u, v) ::ₘ R := Multiset.cons_le_cons _ hR
      _ ≤ s(x, y) ::ₘ s(u, v) ::ₘ R := Multiset.le_cons_self _ _
      _ = R + {s(u, v), s(x, y)} := by
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  · -- The swap would create a self-loop at `x = y`; some edge `(p,q)` outside of `F` is not at `x`.
    push Not at hl
    obtain ⟨h0, hxy⟩ := hl
    obtain rfl := hxy huv
    have hGl := hG'.2.1 h0
    have hux : u ≠ x := hGl s(u, x) (by simp)
    have hvx : v ≠ x := hGl s(v, x) (by simp)
    obtain ⟨H', rfl⟩ := Multiset.le_iff_exists_add.1 hF
    obtain ⟨R', rfl⟩ := Multiset.le_iff_exists_add.1 hR
    have h1 : degree (s(u, v) ::ₘ H') x < (s(u, v) ::ₘ H').card := by
      refine con_degree_lt_card (e := s(u, v)) (fun e he => hH'.2.1 h0 e ?_) (by simp) ?_
      · simp only [Multiset.mem_add, Multiset.mem_cons] at he ⊢; tauto
      · rw [Sym2.mem_iff]; exact fun hc => hc.elim (hux.symm ·) (hvx.symm ·)
    have h2 : degree (R' + {s(u, x), s(v, x)}) x < (R' + {s(u, x), s(v, x)}).card := by
      have h3 := (hG'.1 x).trans (hH'.1 x).symm
      have h4 := (card_eq_numEdges hG'.1).trans (card_eq_numEdges hH'.1).symm
      simp only [degree_add, degree_cons, Multiset.card_add, Multiset.card_cons] at h1 h3 h4 ⊢
      omega
    obtain ⟨e, he, hxe⟩ := con_exists_notMem h2
    obtain ⟨p, q, rfl⟩ : ∃ p q, e = s(p, q) := by
      induction e with | h p q => exact ⟨p, q, rfl⟩
    rw [Sym2.mem_iff, not_or] at hxe
    have heR : s(p, q) ∈ R' := by
      refine (Multiset.mem_add.1 he).resolve_right fun hc => ?_
      rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, Sym2.eq_iff,
        Sym2.eq_iff] at hc
      tauto
    have hpq : p ≠ q := hGl s(p, q) (by simp [heR])
    obtain ⟨R', rfl⟩ := Multiset.exists_cons_of_mem heR
    have e1 : F + s(p, q) ::ₘ R' + {s(u, x), s(v, x)} =
        F + R' + {s(u, x), s(v, x), s(p, q)} := by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
    have hc' : IsConnected (F + R' + {s(u, v), s(p, q)}) := by
      refine ⟨hc.1, fun i j => joined_of_edges (fun a b hab => ?_) (hc.2 i j)⟩
      have hab : s(a, b) = s(x, x) ∨ s(a, b) ∈ F + R' + {s(u, v), s(p, q)} := by
        simp only [Multiset.mem_add, Multiset.insert_eq_cons, Multiset.mem_cons,
          Multiset.mem_singleton] at hab ⊢
        tauto
      rcases hab with hab | hab
      · obtain ⟨rfl, rfl⟩ : a = x ∧ b = x := by simpa using hab
        exact .refl
      · exact .single hab
    rw [e1] at hG ⊢
    refine ⟨_, con_detour hκ hG hc' huv hpq hux (Ne.symm hxe.1) (Ne.symm hxe.2), ?_⟩
    calc s(u, v) ::ₘ F ≤ s(u, v) ::ₘ F + (R' + {s(p, x), s(x, q)}) := Multiset.le_add_right _ _
      _ = F + R' + {s(u, v), s(p, x), s(x, q)} := by
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel

/-- Let `A` be the set of the vertices that the common edges `F` join to `r`, and let `(u,v)` be an
edge of `H` that leaves `A`. If `v` has degree at least two, or a neighbour in `A` in the graph `G`,
then double edge swaps through connected graphs of the same kind give `G` the edge `(u,v)`, and keep
`F`. -/
theorem con_extend (hκ : κ.multiedges = true) {F G H : LoopyMultigraph V} {r u v : V}
    (hG : G ∈ connectedSpace κ k) (hH : H ∈ connectedSpace κ k) (hFG : F ≤ G) (hFH : F ≤ H)
    (hF : ∀ a b, s(a, b) ∈ F → Joined F r a) (hu : Joined F r u) (hv : ¬ Joined F r v)
    (huvH : s(u, v) ∈ H) (h : 2 ≤ k v ∨ ∃ a, Joined F r a ∧ s(a, v) ∈ G) :
    ∃ G', SwapsWithin (connectedSpace κ k) G G' ∧ s(u, v) ::ₘ F ≤ G' := by
  have hvF : ∀ y, s(v, y) ∉ F := fun y hy => hv (hF v y hy)
  have huvF : s(u, v) ∉ F := Sym2.eq_swap (a := v) ▸ hvF u
  have huv : u ≠ v := fun hc => hv (hc ▸ hu)
  have hF' : s(u, v) ::ₘ F ≤ H := (Multiset.cons_le_of_notMem huvF).2 ⟨huvH, hFH⟩
  by_cases huvG : s(u, v) ∈ G
  · exact ⟨G, .refl, (Multiset.cons_le_of_notMem huvF).2 ⟨huvG, hFG⟩⟩
  have hG' := (con_mem hκ).1 hG
  have hH' := (con_mem hκ).1 hH
  -- An edge `(u,x)` of `G` outside of `F`.
  obtain ⟨x, hx⟩ : ∃ x, s(u, x) ∈ G - F := by
    refine exists_mem_of_degree_pos ?_
    have h1 := degree_sub hFG u
    have h2 := degree_mono hF' u
    rw [degree_cons, count_toMultiset_mk, ite_eq_left rfl] at h2
    have := hG'.1 u
    have := hH'.1 u
    omega
  obtain ⟨R, rfl⟩ : ∃ R, G = s(u, x) ::ₘ (F + R) := by
    obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hx
    exact ⟨R, by rw [← Multiset.add_cons, ← hR, add_comm, Multiset.sub_add_cancel hFG]⟩
  have hvx : v ≠ x := fun hc => huvG (by simp [hc])
  -- An edge `(v,y)` of the rest is not in `F` either.
  have hdel : ∀ y, s(v, y) ∈ F + R → ∃ R', F + R = s(v, y) ::ₘ R' ∧ F ≤ R' ∧
      R' = (F + R).erase s(v, y) := fun y hy =>
    ⟨(F + R).erase s(v, y), (Multiset.cons_erase hy).symm, by
      rw [Multiset.erase_add_right_neg _ (hvF y)]; exact Multiset.le_add_right _ _, rfl⟩
  -- The edges that do not meet `v` stay when an edge at `v` is deleted.
  have hfilter : ∀ y, ((F + R).filter fun e => v ∉ e) ≤ (F + R).erase s(v, y) := fun y => by
    rw [← Multiset.erase_of_notMem (a := s(v, y)) (s := (F + R).filter fun e => v ∉ e)
      fun hc => (Multiset.mem_filter.1 hc).2 (Sym2.mem_mk_left v y)]
    exact Multiset.erase_le_erase _ (Multiset.filter_le _ _)
  have hpair : ∀ y R', F + R = s(v, y) ::ₘ R' →
      s(u, x) ::ₘ (F + R) = R' + {s(u, x), s(v, y)} := fun y R' h => by
    rw [h]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  by_cases hj : Joined (F + R) u v
  · -- The last edge `(v,y)` of a path from `u` to `v` that avoids `(u,x)`.
    obtain ⟨y, -, hy, hjy⟩ := con_exists_last hj huv
    rw [Sym2.eq_swap] at hy
    obtain ⟨R', h1, h2, h3⟩ := hdel y hy
    rw [hpair y R' h1] at hG ⊢
    exact con_create hκ hG hH h2 hF' huv (.inl (con_joined_mono (h3 ▸ hfilter y) hjy))
  · -- The edge `(u,x)` is a bridge, and `v` is on the side of `x`.
    have hxv : Joined (F + R) x v := by
      have h1 := hG'.2.2.2 v u
      rw [← Multiset.singleton_add, add_comm] at h1
      rcases con_joined_add h1 with h2 | ⟨a, b, hab, h2⟩
      · exact absurd (joined_symm h2) hj
      · rw [Multiset.mem_singleton, Sym2.eq_iff] at hab
        rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact absurd (joined_symm h2) hj
        · exact joined_symm h2
    have hkv : 2 ≤ k v := by
      refine h.resolve_right ?_
      rintro ⟨a, ha, hav⟩
      have hne : s(a, v) ≠ s(u, x) := fun he => by
        rcases Sym2.eq_iff.1 he with ⟨-, he⟩ | ⟨-, he⟩
        · exact hvx he
        · exact huv he.symm
      have hav' := (Multiset.mem_cons.1 hav).resolve_left hne
      exact hj ((con_joined_mono (Multiset.le_add_right _ _)
        ((joined_symm hu).trans ha)).tail hav')
    -- An edge `(v,z)` other than the last edge `(v,y)` of a path from `x` to `v`.
    obtain ⟨y, hyv, hy, hjy⟩ := con_exists_last hxv hvx.symm
    rw [Sym2.eq_swap] at hy
    obtain ⟨z, hz⟩ : ∃ z, s(v, z) ∈ (F + R).erase s(v, y) := by
      refine exists_mem_of_degree_pos ?_
      have h1 := degree_erase hy hyv.symm
      have h2 := hG'.1 v
      rw [degree_cons, count_toMultiset_mk, ite_eq_right huv.symm, ite_eq_right hvx] at h2
      omega
    obtain ⟨R', h1, h2, h3⟩ := hdel z (Multiset.mem_of_mem_erase hz)
    rw [hpair z R' h1] at hG ⊢
    refine con_create hκ hG hH h2 hF' huv (.inr ?_)
    refine (con_joined_mono (h3 ▸ hfilter z) hjy).tail ?_
    rw [Sym2.eq_swap, h3]
    exact (pair_le_iff.1 (Multiset.pair_comm _ _ ▸ pair_le_iff.2 ⟨hy, hz⟩)).2

/-- When the common edges `F` of two graphs of the space connect all the vertices, swaps of the
other edges transform one graph into the other. -/
theorem con_of_connected (hκ : κ = .loopyMultigraph ∨ κ = .multigraph) {F G H : LoopyMultigraph V}
    (hG : G ∈ connectedSpace κ k) (hH : H ∈ connectedSpace κ k) (hFG : F ≤ G) (hFH : F ≤ H)
    (hF : IsConnected F) : SwapsWithin (connectedSpace κ k) G H := by
  have hκ' : κ.multiedges = true := by rcases hκ with rfl | rfl <;> rfl
  have hG' := (con_mem hκ').1 hG
  have hH' := (con_mem hκ').1 hH
  have hmem : ∀ {K}, K ∈ connectedSpace κ k → F ≤ K →
      K - F ∈ vertexSpace κ fun i => k i - degree F i := fun {K} hK hFK => by
    have hK' := (con_mem hκ').1 hK
    refine mem_vertexSpace.2 ⟨fun i => ?_, fun h0 e he => ?_, fun h0 => ?_⟩
    · have := degree_sub hFK i
      have := hK'.1 i
      omega
    · exact hK'.2.1 h0 e (Multiset.mem_of_le tsub_le_self he)
    · rw [hκ'] at h0; cases h0
  have h : SwapsWithin (vertexSpace κ fun i => k i - degree F i) (G - F) (H - F) := by
    rcases hκ with rfl | rfl
    · exact swapsWithin_loopyMultigraph (hmem hG hFG) (hmem hH hFH)
    · exact swapsWithin_multigraph (hmem hG hFG) (hmem hH hFH)
  rw [← Multiset.sub_add_cancel hFG, ← Multiset.sub_add_cancel hFH]
  refine Relation.ReflTransGen.lift (· + F) (fun A B hAB => ?_) _ _ h
  obtain ⟨hs, hB⟩ := hAB
  obtain ⟨hB1, hB2⟩ := mem_vertexSpace.1 hB
  refine ⟨?_, (con_mem hκ').2 ⟨fun i => ?_, fun h0 e he => ?_, hF.1, fun i j => ?_⟩⟩
  · obtain ⟨R, u, v, x, y, rfl, rfl⟩ := isSwap_iff_exists_add.1 hs
    exact isSwap_iff_exists_add.2 ⟨R + F, u, v, x, y, add_right_comm _ _ _, add_right_comm _ _ _⟩
  · have := hB1 i
    have := degree_mono hFG i
    have := hG'.1 i
    rw [degree_add]
    omega
  · rcases Multiset.mem_add.1 he with he | he
    · exact hB2.1 h0 e he
    · exact hG'.2.1 h0 e (Multiset.mem_of_le hFG he)
  · exact con_joined_mono (Multiset.le_add_left _ _) (hF.2 i j)

/-- When the common edges `F` do not join all the vertices to `r`, the graph `H` has an edge `(u,v)`
as in `con_extend`. If every edge of `H` that leaves the set `A` of the vertices joined to `r` ends
at a vertex of degree one, then all the vertices outside of `A` have degree one, and in `G` they
are neighbours of `A`. -/
theorem con_exists_edge {A : V → Prop} {G H : LoopyMultigraph V} {r w : V}
    (hG : G ∈ connectedSpace κ k) (hH : H ∈ connectedSpace κ k) (hr : A r) (hw : ¬ A w) :
    ∃ u v, s(u, v) ∈ H ∧ A u ∧ ¬ A v ∧ (2 ≤ k v ∨ ∃ a, A a ∧ s(a, v) ∈ G) := by
  obtain ⟨hG1, hG2⟩ := mem_connectedSpace.1 hG
  obtain ⟨hH1, hH2⟩ := mem_connectedSpace.1 hH
  by_contra hc
  push Not at hc
  have h1 : ∀ w, ¬ A w → ∃ a, A a ∧ s(a, w) ∈ H := fun w hw =>
    (con_exists_adj hr (hH2.2 r) (fun u v huv hu hv => by
      have := (hc u v huv hu hv).1
      have := (mem_vertexSpace.1 hH1).1 v
      omega) w).resolve_left hw
  obtain ⟨a, ha, haw⟩ := (con_exists_adj hr (hG2.2 r) (fun u v _ _ hv => by
      obtain ⟨a, ha, hav⟩ := h1 v hv
      have := (hc a v hav ha hv).1
      have := (mem_vertexSpace.1 hG1).1 v
      omega) w).resolve_left hw
  obtain ⟨b, hb, hbw⟩ := h1 w hw
  exact (hc b w hbw hb hw).2 a ha haw

/-- Double edge swaps can rewire any connected loopy multigraph, or multigraph, to any other with
the same degree sequence, through connected graphs of the same kind. -/
theorem swapsWithin_connected_multigraph (hκ : κ = .loopyMultigraph ∨ κ = .multigraph)
    {G H : LoopyMultigraph V} (hG : G ∈ connectedSpace κ k) (hH : H ∈ connectedSpace κ k) :
    SwapsWithin (connectedSpace κ k) G H := by
  have hκ' : κ.multiedges = true := by rcases hκ with rfl | rfl <;> rfl
  obtain ⟨r⟩ := (mem_connectedSpace.1 hG).2.1
  -- Induction on the number of edges of `H` outside of the common edges `F`.
  suffices key : ∀ (n : ℕ) (F G : LoopyMultigraph V), H.card ≤ F.card + n →
      G ∈ connectedSpace κ k → F ≤ G → F ≤ H → (∀ a b, s(a, b) ∈ F → Joined F r a) →
      SwapsWithin (connectedSpace κ k) G H from
    key H.card 0 G (by simp) hG (Multiset.zero_le _) (Multiset.zero_le _) (by simp)
  clear hG G
  intro n
  induction n with
  | zero =>
    intro F G hn hG hFG hFH _
    obtain rfl := Multiset.eq_of_le_of_card_le hFH hn
    exact con_of_connected hκ hG hH hFG le_rfl (mem_connectedSpace.1 hH).2
  | succ n ih =>
    intro F G hn hG hFG hFH hF
    by_cases hA : ∀ w, Joined F r w
    · exact con_of_connected hκ hG hH hFG hFH
        ⟨⟨r⟩, fun i j => (joined_symm (hA i)).trans (hA j)⟩
    · push Not at hA
      obtain ⟨w, hw⟩ := hA
      obtain ⟨u, v, huv, hu, hv, h⟩ :=
        con_exists_edge (A := Joined F r) hG hH .refl hw
      obtain ⟨G', hGG', hG'⟩ := con_extend hκ' hG hH hFG hFH hF hu hv huv h
      have huvF : s(u, v) ∉ F := fun hc => hv (hF v u (Sym2.eq_swap ▸ hc))
      have hle : F ≤ s(u, v) ::ₘ F := Multiset.le_cons_self _ _
      have hu' := con_joined_mono hle hu
      refine hGG'.trans (ih (s(u, v) ::ₘ F) G' ?_ (hGG'.mem hG) hG'
        ((Multiset.cons_le_of_notMem huvF).2 ⟨huv, hFH⟩) fun a b hab => ?_)
      · rw [Multiset.card_cons]; omega
      · rcases Multiset.mem_cons.1 hab with hab | hab
        · rcases Sym2.eq_iff.1 hab with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact hu'
          · exact hu'.tail (Multiset.mem_cons_self _ _)
        · exact con_joined_mono hle (hF a b hab)

end Fosdick2018
