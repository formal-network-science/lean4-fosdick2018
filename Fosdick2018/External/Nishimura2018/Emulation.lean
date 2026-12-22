module

public import Fosdick2018.External.Nishimura2018.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! # Triangle-loop swaps emulated by double edge swaps

Three self-loops at `x`, `y`, `z` are replaced by the triangle `xyz` through double edge swaps alone
when the graph has a suitable edge near them. Each sequence of swaps involves four or five vertices,
and is checked on `Fin 4` or `Fin 5`; an embedding of these vertices carries it to the graph. -/

@[expose] public section

open Finset

namespace External.Nishimura2018

variable {V : Type*} [DecidableEq V]

/-! ### Swaps on a few vertices of a graph -/

section Transport

variable {W : Type*} [DecidableEq W]

/-- The graph `G` with its edges in the image of `K` replaced by the image of `A`. -/
def nish_patch (f : W → V) (G : Finset (Sym2 V)) (K A : Finset (Sym2 W)) : Finset (Sym2 V) :=
  (G \ K.image (Sym2.map f)) ∪ A.image (Sym2.map f)

omit [DecidableEq W] in
theorem nish_mem_patch_map {f : W → V} (hf : Function.Injective f) {G : Finset (Sym2 V)}
    {K A : Finset (Sym2 W)} {e : Sym2 W} (he : e ∈ K) :
    e.map f ∈ nish_patch f G K A ↔ e ∈ A := by
  have hinj := Sym2.map.injective hf
  simp [nish_patch, hinj.mem_finset_image, he]

/-- A double edge swap on few vertices is one in the graph that contains them. -/
theorem nish_doubleSwap_patch {f : W → V} (hf : Function.Injective f) {G : Finset (Sym2 V)}
    {K A B : Finset (Sym2 W)} (hA : A ⊆ K) (hB : B ⊆ K) (h : DoubleSwap A B) :
    DoubleSwap (nish_patch f G K A) (nish_patch f G K B) := by
  have hinj := Sym2.map.injective hf
  obtain ⟨u, v, x, y, h1, h2, h3, h4, h5, h6, hAB⟩ := h
  have b1 : s(u, x) ∈ B := by simp [hAB]
  have b2 : s(v, y) ∈ B := by simp [hAB]
  refine ⟨f u, f v, f x, f y, (nish_mem_patch_map hf (hA h1)).2 h1,
    (nish_mem_patch_map hf (hA h2)).2 h2, hinj.ne h3,
    fun h => h4 ((nish_mem_patch_map hf (hB b1)).1 h),
    fun h => h5 ((nish_mem_patch_map hf (hB b2)).1 h), hinj.ne h6, ?_⟩
  ext e
  by_cases he : e ∈ K.image (Sym2.map f)
  · obtain ⟨e, heK, rfl⟩ := mem_image.1 he
    have key : ∀ a b : W, e.map f = s(f a, f b) ↔ e = s(a, b) := fun a b =>
      hinj.eq_iff (b := s(a, b))
    rw [nish_mem_patch_map hf heK, mem_union, mem_sdiff, nish_mem_patch_map hf heK, hAB]
    simp only [mem_union, mem_sdiff, mem_insert, mem_singleton, key]
  · have key : ∀ a b : W, s(a, b) ∈ K → e ≠ s(f a, f b) := by
      rintro a b hab rfl
      exact he (mem_image_of_mem (Sym2.map f) hab)
    have hC : ∀ C : Finset (Sym2 W), C ⊆ K → e ∉ C.image (Sym2.map f) := fun C hC h =>
      he (image_subset_image hC h)
    simp only [nish_patch, mem_union, mem_sdiff, mem_insert, mem_singleton, he, hC A hA, hC B hB,
      key _ _ (hA h1), key _ _ (hA h2), key _ _ (hB b1), key _ _ (hB b2), not_false_eq_true,
      and_true, or_false]

/-- A double edge swap among the edges of `K`. -/
def nish_SwapIn (K A B : Finset (Sym2 W)) : Prop := DoubleSwap A B ∧ A ⊆ K ∧ B ⊆ K

/-- A sequence of double edge swaps on few vertices, which replaces the edges `P` by the edges `Q`,
does the same in a graph that contains these vertices. The set `K` holds the edges involved, and `A`
tells which of them are in the graph. -/
theorem nish_emulate {f : W → V} (hf : Function.Injective f) {G : Finset (Sym2 V)}
    {K A P Q : Finset (Sym2 W)} (hG : ∀ e ∈ K, e.map f ∈ G ↔ e ∈ A) (hA : A ⊆ K) (hP : P ⊆ K)
    (hpath : Relation.ReflTransGen (nish_SwapIn K) A ((A \ P) ∪ Q)) :
    Relation.ReflTransGen DoubleSwap G
      ((G \ P.image (Sym2.map f)) ∪ Q.image (Sym2.map f)) := by
  have hinj := Sym2.map.injective hf
  have h1 : nish_patch f G K A = G := by
    ext e
    by_cases he : e ∈ K.image (Sym2.map f)
    · obtain ⟨e, heK, rfl⟩ := mem_image.1 he
      rw [nish_mem_patch_map hf heK, hG e heK]
    · simp only [nish_patch, mem_union, mem_sdiff, he, not_false_eq_true, and_true,
        or_iff_left_iff_imp]
      exact fun h => absurd (image_subset_image hA h) he
  have h2 : nish_patch f G K ((A \ P) ∪ Q) =
      (G \ P.image (Sym2.map f)) ∪ Q.image (Sym2.map f) := by
    ext e
    by_cases he : e ∈ K.image (Sym2.map f)
    · obtain ⟨e, heK, rfl⟩ := mem_image.1 he
      rw [nish_mem_patch_map hf heK]
      simp only [mem_union, mem_sdiff, hinj.mem_finset_image, hG e heK]
    · have heP : e ∉ P.image (Sym2.map f) := fun h => he (image_subset_image hP h)
      have heA : e ∉ (A \ P).image (Sym2.map f) := fun h =>
        he (image_subset_image (sdiff_subset.trans hA) h)
      rw [nish_patch, image_union]
      simp only [mem_union, mem_sdiff, he, heP, heA, not_false_eq_true, and_true, false_or]
  have h3 := hpath.lift (nish_patch f G K) fun B C hBC =>
    nish_doubleSwap_patch (G := G) hf hBC.2.1 hBC.2.2 hBC.1
  rwa [Function.onFun, h1, h2] at h3

end Transport

/-! ### The emulations -/

/-- The three self-loops `x`, `y`, `z` of `G`, on different vertices, none of them joined in `G`. -/
structure nish_Loops (G : Finset (Sym2 V)) (x y z : V) : Prop where
  xy : x ≠ y
  yz : y ≠ z
  zx : z ≠ x
  xx_mem : s(x, x) ∈ G
  yy_mem : s(y, y) ∈ G
  zz_mem : s(z, z) ∈ G
  xy_notMem : s(x, y) ∉ G
  yz_notMem : s(y, z) ∉ G
  zx_notMem : s(z, x) ∉ G

/-- The graph `G` with the self-loops `x`, `y`, `z` replaced by a triangle. -/
def nish_triangle (G : Finset (Sym2 V)) (x y z : V) : Finset (Sym2 V) :=
  (G \ {s(x, x), s(y, y), s(z, z)}) ∪ {s(x, y), s(y, z), s(z, x)}

/-- The triangle `xyz` can be made from the self-loops by double edge swaps. -/
def nish_Reach (G : Finset (Sym2 V)) (x y z : V) : Prop :=
  Relation.ReflTransGen DoubleSwap G (nish_triangle G x y z)

variable {G : Finset (Sym2 V)} {x y z p q : V}

omit [DecidableEq V] in
theorem nish_Loops.rotate (h : nish_Loops G x y z) : nish_Loops G y z x :=
  ⟨h.yz, h.zx, h.xy, h.yy_mem, h.zz_mem, h.xx_mem, h.yz_notMem, h.zx_notMem, h.xy_notMem⟩

theorem nish_triangle_rotate : nish_triangle G y z x = nish_triangle G x y z := by
  ext e
  simp only [nish_triangle, mem_union, mem_sdiff, mem_insert, mem_singleton]
  tauto

theorem nish_Reach.rotate (h : nish_Reach G x y z) : nish_Reach G y z x := by
  rwa [nish_Reach, nish_triangle_rotate]

/-- The self-loops of `Fin m` at `0`, `1`, `2`. -/
def nish_loops3 (m : ℕ) [NeZero m] : Finset (Sym2 (Fin m)) := {s(0, 0), s(1, 1), s(2, 2)}

/-- The triangle of `Fin m` on `0`, `1`, `2`. -/
def nish_tri3 (m : ℕ) [NeZero m] : Finset (Sym2 (Fin m)) := {s(0, 1), s(1, 2), s(2, 0)}

/-- An emulation on `Fin m` gives one in the graph. -/
theorem nish_reach_of_path {m : ℕ} [NeZero m] {f : Fin m → V} (hf : Function.Injective f)
    {K A : Finset (Sym2 (Fin m))} (hG : ∀ e ∈ K, e.map f ∈ G ↔ e ∈ A) (hA : A ⊆ K)
    (hP : nish_loops3 m ⊆ K)
    (hpath : Relation.ReflTransGen (nish_SwapIn K) A ((A \ nish_loops3 m) ∪ nish_tri3 m)) :
    nish_Reach G (f 0) (f 1) (f 2) := by
  have h := nish_emulate hf hG hA hP hpath
  simpa only [nish_Reach, nish_triangle, nish_loops3, nish_tri3, image_insert, image_singleton,
    Sym2.map_mk] using h

omit [DecidableEq V] in
theorem nish_injective_four (h : nish_Loops G x y z) (hx : p ≠ x) (hy : p ≠ y) (hz : p ≠ z) :
    Function.Injective ![x, y, z, p] := by
  have h1 := h.xy
  have h2 := h.yz
  have h3 := h.zx
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

omit [DecidableEq V] in
theorem nish_injective_five (h : nish_Loops G x y z) (hx : p ≠ x) (hy : p ≠ y) (hz : p ≠ z)
    (hx' : q ≠ x) (hy' : q ≠ y) (hz' : q ≠ z) (hpq : p ≠ q) :
    Function.Injective ![x, y, z, p, q] := by
  have h1 := h.xy
  have h2 := h.yz
  have h3 := h.zx
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- A vertex `p` joined to `x` and not to `y`, `z`: the swaps `yy, xp ⇝ yx, yp`, then
`zz, yp ⇝ zy, zp`, then `xx, zp ⇝ xz, xp`. -/
theorem nish_reach_one (h : nish_Loops G x y z) (hx : p ≠ x) (hy : p ≠ y) (hz : p ≠ z)
    (hpx : s(p, x) ∈ G) (hpy : s(p, y) ∉ G) (hpz : s(p, z) ∉ G) : nish_Reach G x y z := by
  refine nish_reach_of_path (f := ![x, y, z, p]) (nish_injective_four h hx hy hz)
    (K := {s(0, 0), s(1, 1), s(2, 2), s(0, 1), s(1, 2), s(2, 0), s(3, 0), s(3, 1), s(3, 2)})
    (A := {s(0, 0), s(1, 1), s(2, 2), s(3, 0)}) ?_ (by decide +kernel) (by decide +kernel) ?_
  · simp [h.xx_mem, h.yy_mem, h.zz_mem, h.xy_notMem, h.yz_notMem, h.zx_notMem, hpx, hpy, hpz]
  · refine .head (b := {s(0, 0), s(2, 2), s(0, 1), s(3, 1)})
      ⟨⟨1, 1, 0, 3, by decide +kernel⟩, by decide +kernel⟩ ?_
    refine .head (b := {s(0, 0), s(0, 1), s(1, 2), s(3, 2)})
      ⟨⟨2, 2, 1, 3, by decide +kernel⟩, by decide +kernel⟩ ?_
    exact .single ⟨⟨0, 0, 2, 3, by decide +kernel⟩, by decide +kernel⟩

/-- A vertex `p` joined to `x` and `z` and not to `y`: the swaps `yy, xp ⇝ yx, yp`, then
`xx, zp ⇝ xz, xp`, then `zz, yp ⇝ zy, zp`. -/
theorem nish_reach_two (h : nish_Loops G x y z) (hx : p ≠ x) (hy : p ≠ y) (hz : p ≠ z)
    (hpx : s(p, x) ∈ G) (hpy : s(p, y) ∉ G) (hpz : s(p, z) ∈ G) : nish_Reach G x y z := by
  refine nish_reach_of_path (f := ![x, y, z, p]) (nish_injective_four h hx hy hz)
    (K := {s(0, 0), s(1, 1), s(2, 2), s(0, 1), s(1, 2), s(2, 0), s(3, 0), s(3, 1), s(3, 2)})
    (A := {s(0, 0), s(1, 1), s(2, 2), s(3, 0), s(3, 2)}) ?_ (by decide +kernel)
    (by decide +kernel) ?_
  · simp [h.xx_mem, h.yy_mem, h.zz_mem, h.xy_notMem, h.yz_notMem, h.zx_notMem, hpx, hpy, hpz]
  · refine .head (b := {s(0, 0), s(2, 2), s(0, 1), s(3, 1), s(3, 2)})
      ⟨⟨1, 1, 0, 3, by decide +kernel⟩, by decide +kernel⟩ ?_
    refine .head (b := {s(2, 2), s(0, 1), s(2, 0), s(3, 0), s(3, 1)})
      ⟨⟨0, 0, 2, 3, by decide +kernel⟩, by decide +kernel⟩ ?_
    exact .single ⟨⟨2, 2, 1, 3, by decide +kernel⟩, by decide +kernel⟩

/-- A vertex joined to one or two of `x`, `y`, `z`: the triangle is reached. -/
theorem nish_reach_of_mixed (h : nish_Loops G x y z) (hx : p ≠ x) (hy : p ≠ y) (hz : p ≠ z)
    (hall : ¬ (s(p, x) ∈ G ∧ s(p, y) ∈ G ∧ s(p, z) ∈ G))
    (hnone : ¬ (s(p, x) ∉ G ∧ s(p, y) ∉ G ∧ s(p, z) ∉ G)) : nish_Reach G x y z := by
  by_cases h1 : s(p, x) ∈ G <;> by_cases h2 : s(p, y) ∈ G <;> by_cases h3 : s(p, z) ∈ G
  · exact absurd ⟨h1, h2, h3⟩ hall
  · exact (nish_reach_two h.rotate hy hz hx h2 h3 h1).rotate.rotate
  · exact nish_reach_two h hx hy hz h1 h2 h3
  · exact nish_reach_one h hx hy hz h1 h2 h3
  · exact (nish_reach_two h.rotate.rotate hz hx hy h3 h1 h2).rotate
  · exact (nish_reach_one h.rotate hy hz hx h2 h3 h1).rotate.rotate
  · exact (nish_reach_one h.rotate.rotate hz hx hy h3 h1 h2).rotate
  · exact absurd ⟨h1, h2, h3⟩ hnone

/-- An edge `pq` whose ends are joined to none of `x`, `y`, `z`: the swap `xx, pq ⇝ xp, xq` joins
`p` to `x`, two more swaps lead to `zp`, and `xq, zp ⇝ xz, qp` restores the edge `pq`. -/
theorem nish_reach_of_far_edge (h : nish_Loops G x y z) (hx : p ≠ x) (hy : p ≠ y) (hz : p ≠ z)
    (hx' : q ≠ x) (hy' : q ≠ y) (hz' : q ≠ z) (hpq : p ≠ q) (hmem : s(p, q) ∈ G)
    (hpx : s(p, x) ∉ G) (hpy : s(p, y) ∉ G) (hpz : s(p, z) ∉ G) (hqx : s(q, x) ∉ G) :
    nish_Reach G x y z := by
  refine nish_reach_of_path (f := ![x, y, z, p, q])
    (nish_injective_five h hx hy hz hx' hy' hz' hpq)
    (K := {s(0, 0), s(1, 1), s(2, 2), s(0, 1), s(1, 2), s(2, 0), s(3, 0), s(3, 1), s(3, 2), s(4, 0),
      s(3, 4)})
    (A := {s(0, 0), s(1, 1), s(2, 2), s(3, 4)}) ?_ (by decide +kernel) (by decide +kernel) ?_
  · simp [h.xx_mem, h.yy_mem, h.zz_mem, h.xy_notMem, h.yz_notMem, h.zx_notMem, hpx, hpy, hpz, hqx,
      hmem]
  · refine .head (b := {s(1, 1), s(2, 2), s(3, 0), s(4, 0)})
      ⟨⟨0, 0, 3, 4, by decide +kernel⟩, by decide +kernel⟩ ?_
    refine .head (b := {s(2, 2), s(4, 0), s(0, 1), s(3, 1)})
      ⟨⟨1, 1, 0, 3, by decide +kernel⟩, by decide +kernel⟩ ?_
    refine .head (b := {s(4, 0), s(0, 1), s(1, 2), s(3, 2)})
      ⟨⟨2, 2, 1, 3, by decide +kernel⟩, by decide +kernel⟩ ?_
    exact .single ⟨⟨0, 4, 2, 3, by decide +kernel⟩, by decide +kernel⟩

/-- Two vertices `p`, `q` joined to all of `x`, `y`, `z` and not to each other. The sequence is the
reverse of `xp, xq ⇝ xx, pq`, then `yx, yp ⇝ yy, xp`, then `zx, zq ⇝ zz, xq`, then
`yz, pq ⇝ yp, zq`, which starts from the triangle. -/
theorem nish_reach_of_open (h : nish_Loops G x y z) (hx : p ≠ x) (hy : p ≠ y) (hz : p ≠ z)
    (hx' : q ≠ x) (hy' : q ≠ y) (hz' : q ≠ z) (hpq : p ≠ q) (hmem : s(p, q) ∉ G)
    (hpx : s(p, x) ∈ G) (hpy : s(p, y) ∈ G) (hqx : s(q, x) ∈ G) (hqz : s(q, z) ∈ G) :
    nish_Reach G x y z := by
  refine nish_reach_of_path (f := ![x, y, z, p, q])
    (nish_injective_five h hx hy hz hx' hy' hz' hpq)
    (K := {s(0, 0), s(1, 1), s(2, 2), s(0, 1), s(1, 2), s(2, 0), s(3, 0), s(3, 1), s(4, 0), s(4, 2),
      s(3, 4)})
    (A := {s(0, 0), s(1, 1), s(2, 2), s(3, 0), s(3, 1), s(4, 0), s(4, 2)}) ?_ (by decide +kernel)
    (by decide +kernel) ?_
  · simp [h.xx_mem, h.yy_mem, h.zz_mem, h.xy_notMem, h.yz_notMem, h.zx_notMem, hpx, hpy, hqx, hqz,
      hmem]
  · refine .head (b := {s(0, 0), s(1, 1), s(2, 2), s(3, 0), s(4, 0), s(1, 2), s(3, 4)})
      ⟨⟨1, 3, 2, 4, by decide +kernel⟩, by decide +kernel⟩ ?_
    refine .head (b := {s(0, 0), s(1, 1), s(3, 0), s(1, 2), s(3, 4), s(2, 0), s(4, 2)})
      ⟨⟨2, 2, 0, 4, by decide +kernel⟩, by decide +kernel⟩ ?_
    refine .head (b := {s(0, 0), s(1, 2), s(3, 4), s(2, 0), s(4, 2), s(0, 1), s(3, 1)})
      ⟨⟨1, 1, 0, 3, by decide +kernel⟩, by decide +kernel⟩ ?_
    exact .single ⟨⟨0, 0, 3, 4, by decide +kernel⟩, by decide +kernel⟩

/-- An edge `pq` with `p` joined to none of `x`, `y`, `z`, and `q` joined to `x` and without a
self-loop: the swap `qx, qp ⇝ qq, xp` joins `p` to `x` alone, and is undone at the end. -/
theorem nish_reach_of_pendant (h : nish_Loops G x y z) (hx : p ≠ x) (hy : p ≠ y) (hz : p ≠ z)
    (hx' : q ≠ x) (hy' : q ≠ y) (hz' : q ≠ z) (hpq : p ≠ q) (hmem : s(p, q) ∈ G)
    (hpx : s(p, x) ∉ G) (hpy : s(p, y) ∉ G) (hpz : s(p, z) ∉ G) (hqx : s(q, x) ∈ G)
    (hqq : s(q, q) ∉ G) : nish_Reach G x y z := by
  refine nish_reach_of_path (f := ![x, y, z, p, q])
    (nish_injective_five h hx hy hz hx' hy' hz' hpq)
    (K := {s(0, 0), s(1, 1), s(2, 2), s(0, 1), s(1, 2), s(2, 0), s(3, 0), s(3, 1), s(3, 2), s(4, 0),
      s(3, 4), s(4, 4)})
    (A := {s(0, 0), s(1, 1), s(2, 2), s(3, 4), s(4, 0)}) ?_ (by decide +kernel)
    (by decide +kernel) ?_
  · simp [h.xx_mem, h.yy_mem, h.zz_mem, h.xy_notMem, h.yz_notMem, h.zx_notMem, hpx, hpy, hpz, hqx,
      hmem, hqq]
  · refine .head (b := {s(0, 0), s(1, 1), s(2, 2), s(4, 4), s(3, 0)})
      ⟨⟨4, 0, 4, 3, by decide +kernel⟩, by decide +kernel⟩ ?_
    refine .head (b := {s(0, 0), s(2, 2), s(4, 4), s(0, 1), s(3, 1)})
      ⟨⟨1, 1, 0, 3, by decide +kernel⟩, by decide +kernel⟩ ?_
    refine .head (b := {s(0, 0), s(4, 4), s(0, 1), s(1, 2), s(3, 2)})
      ⟨⟨2, 2, 1, 3, by decide +kernel⟩, by decide +kernel⟩ ?_
    refine .head (b := {s(4, 4), s(0, 1), s(1, 2), s(2, 0), s(3, 0)})
      ⟨⟨0, 0, 2, 3, by decide +kernel⟩, by decide +kernel⟩ ?_
    exact .single ⟨⟨4, 4, 0, 3, by decide +kernel⟩, by decide +kernel⟩

/-- A self-loop `p` joined to none of `x`, `y`, `z`, and not to a neighbor `q` of `x`: the swap
`pp, xq ⇝ px, pq` joins `p` to `x` alone, and is undone at the end. -/
theorem nish_reach_of_loop (h : nish_Loops G x y z) (hx : p ≠ x) (hy : p ≠ y) (hz : p ≠ z)
    (hx' : q ≠ x) (hy' : q ≠ y) (hz' : q ≠ z) (hpq : p ≠ q) (hmem : s(p, q) ∉ G)
    (hpx : s(p, x) ∉ G) (hpy : s(p, y) ∉ G) (hpz : s(p, z) ∉ G) (hqx : s(q, x) ∈ G)
    (hpp : s(p, p) ∈ G) : nish_Reach G x y z := by
  refine nish_reach_of_path (f := ![x, y, z, p, q])
    (nish_injective_five h hx hy hz hx' hy' hz' hpq)
    (K := {s(0, 0), s(1, 1), s(2, 2), s(0, 1), s(1, 2), s(2, 0), s(3, 0), s(3, 1), s(3, 2), s(4, 0),
      s(3, 4), s(3, 3)})
    (A := {s(0, 0), s(1, 1), s(2, 2), s(3, 3), s(4, 0)}) ?_ (by decide +kernel)
    (by decide +kernel) ?_
  · simp [h.xx_mem, h.yy_mem, h.zz_mem, h.xy_notMem, h.yz_notMem, h.zx_notMem, hpx, hpy, hpz, hqx,
      hmem, hpp]
  · refine .head (b := {s(0, 0), s(1, 1), s(2, 2), s(3, 4), s(3, 0)})
      ⟨⟨3, 3, 0, 4, by decide +kernel⟩, by decide +kernel⟩ ?_
    refine .head (b := {s(0, 0), s(2, 2), s(3, 4), s(0, 1), s(3, 1)})
      ⟨⟨1, 1, 0, 3, by decide +kernel⟩, by decide +kernel⟩ ?_
    refine .head (b := {s(0, 0), s(3, 4), s(0, 1), s(1, 2), s(3, 2)})
      ⟨⟨2, 2, 1, 3, by decide +kernel⟩, by decide +kernel⟩ ?_
    refine .head (b := {s(3, 4), s(0, 1), s(1, 2), s(2, 0), s(3, 0)})
      ⟨⟨0, 0, 2, 3, by decide +kernel⟩, by decide +kernel⟩ ?_
    exact .single ⟨⟨3, 0, 3, 4, by decide +kernel⟩, by decide +kernel⟩

end External.Nishimura2018
