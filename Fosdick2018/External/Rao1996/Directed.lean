module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.WellFounded

/-! # Switchings and triangle reversals connect the simple directed graphs

A. R. Rao, R. Jana, S. Bandyopadhyay, *A Markov chain Monte Carlo method for generating random
(0,1)-matrices with given marginals*, Sankhyā A 58 (1996), 225-242.

A simple directed graph is a finite set of ordered pairs of different vertices.

The argument for `switching_reversal_connected` is this formalization's; the source was not
consulted. Two graphs `D ≠ D'` with the same out-degrees and in-degrees are brought closer, in the
number of arcs that are in exactly one of them, by a switching or a reversal in `D` or in `D'`. The
arcs are the entries of a 0-1 matrix, with tails as rows and heads as columns. Go from a row to a
column along an arc of `D` only, and from a column to a row along an arc of `D'` only. The equal
degrees allow every such walk to continue, so that there is a closed one. Consider three consecutive
steps of a closed walk, and the entry at the row and the column where they begin and end:

- if the entry is a step from where they begin to where they end, it gives a shorter closed walk;
- otherwise, if it is not on the diagonal, a switching of `D` or of `D'` on the three arcs and this
  entry brings the graphs closer (`closer_of_square`);
- if it is on the diagonal for all choices of the three steps, the closed walk has six steps, and it
  consists of a directed triangle of `D` and of its reversal in `D'` (`closer_of_triangle`). -/

@[expose] public section

open Finset

namespace External.Rao1996

variable {V : Type*} [DecidableEq V]

/-- The switching `(u → v), (x → y) ⇝ (u → y), (x → v)` of a simple directed graph. -/
def Switching (D D' : Finset (V × V)) : Prop :=
  ∃ u v x y, (u, v) ∈ D ∧ (x, y) ∈ D ∧ (u, v) ≠ (x, y) ∧ (u, y) ∉ D ∧ (x, v) ∉ D ∧ u ≠ y ∧ x ≠ v ∧
    D' = (D \ {(u, v), (x, y)}) ∪ {(u, y), (x, v)}

/-- The reversal of a directed triangle whose reversed edges are not in the graph. -/
def Reversal (D D' : Finset (V × V)) : Prop :=
  ∃ u v w, u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ (u, v) ∈ D ∧ (v, w) ∈ D ∧ (w, u) ∈ D ∧
    (v, u) ∉ D ∧ (w, v) ∉ D ∧ (u, w) ∉ D ∧
    D' = (D \ {(u, v), (v, w), (w, u)}) ∪ {(v, u), (w, v), (u, w)}

/-! ### Closed walks of a relation -/

section Walk

variable {α : Type*} {H Q : α → α → Prop}

/-- There is a walk of `n` steps of the relation `H` from `x` to `y`. -/
private def Walk (H : α → α → Prop) : ℕ → α → α → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, H x z ∧ Walk H n z y

/-- A chain of steps is a walk with at least one step. -/
private theorem Walk.of_transGen {x y : α} (h : Relation.TransGen H x y) :
    ∃ n, Walk H (n + 1) x y := by
  induction h using Relation.TransGen.head_induction_on with
  | single h => exact ⟨0, _, h, rfl⟩
  | head h _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, h, hn⟩

/-- A relation has a closed walk when every element of a nonempty finite set has a successor in this
set. -/
private theorem Walk.exists_closed {S : Set α} (hS : S.Finite) (hne : S.Nonempty)
    (hsucc : ∀ x ∈ S, ∃ y ∈ S, H x y) : ∃ x n, Walk H (n + 1) x x := by
  by_contra hno
  have := hS.to_subtype
  let R : S → S → Prop := fun a b => Relation.TransGen H b.1 a.1
  have : IsTrans S R := ⟨fun _ _ _ h h' => h'.trans h⟩
  have : Std.Irrefl R := ⟨fun a h => hno ⟨a.1, Walk.of_transGen h⟩⟩
  obtain ⟨m, -, hm⟩ := (Finite.wellFounded_of_trans_of_irrefl R).has_min Set.univ
    ⟨⟨_, hne.choose_spec⟩, trivial⟩
  obtain ⟨y, hy, hmy⟩ := hsucc m.1 m.2
  exact hm ⟨y, hy⟩ trivial (Relation.TransGen.single hmy)

/-- Let the ends of every walk of three steps be related by `H` or by `Q`, where `Q` excludes `H`
in the other direction and determines each of its two arguments from the other. If `H` has a closed
walk, then it has a closed walk of six steps in which `Q` relates the opposite elements. -/
private theorem Walk.exists_hexagon (hirr : ∀ x, ¬ H x x) (hasymm : ∀ x y, H x y → ¬ H y x)
    (hQ : ∀ x y, Q x y → ¬ H y x) (hQirr : ∀ x, ¬ Q x x) (hQQ : ∀ x y z, Q x y → Q y z → x = z)
    (h3 : ∀ x y z w, H x y → H y z → H z w → H x w ∨ Q x w) (n : ℕ) :
    ∀ x, Walk H (n + 1) x x → ∃ x₀ x₁ x₂ x₃ x₄ x₅, H x₀ x₁ ∧ H x₁ x₂ ∧ H x₂ x₃ ∧ H x₃ x₄ ∧
      H x₄ x₅ ∧ H x₅ x₀ ∧ Q x₀ x₃ ∧ Q x₁ x₄ ∧ Q x₂ x₅ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    match n, hx with
    | 0, ⟨_, h₀, rfl⟩ => exact absurd h₀ (hirr _)
    | 1, ⟨_, h₀, _, h₁, rfl⟩ => exact absurd h₁ (hasymm _ _ h₀)
    | 2, ⟨_, h₀, _, h₁, _, h₂, rfl⟩ =>
      exact ((h3 _ _ _ _ h₀ h₁ h₂).elim (hirr _) (hQirr _)).elim
    | 3, ⟨_, h₀, _, h₁, _, h₂, _, h₃, rfl⟩ =>
      exact ((h3 _ _ _ _ h₀ h₁ h₂).elim (hasymm _ _ h₃) (fun h => hQ _ _ h h₃)).elim
    | 4, ⟨x₁, h₀, x₂, h₁, x₃, h₂, x₄, h₃, _, h₄, rfl⟩ =>
      rcases h3 _ _ _ _ h₀ h₁ h₂ with h | h
      · exact ih 2 (by omega) _ ⟨_, h, _, h₃, _, h₄, rfl⟩
      rcases h3 _ _ _ _ h₃ h₄ h₀ with h' | h'
      · exact ih 2 (by omega) _ ⟨_, h', _, h₁, _, h₂, rfl⟩
      · exact absurd (hQQ _ _ _ h h' ▸ h₀) (hirr _)
    | n + 5, ⟨x₁, h₀, x₂, h₁, x₃, h₂, x₄, h₃, x₅, h₄, x₆, h₅, hw⟩ =>
      rcases h3 _ _ _ _ h₀ h₁ h₂ with h | h
      · exact ih (n + 3) (by omega) _ ⟨_, h, _, h₃, _, h₄, _, h₅, hw⟩
      rcases h3 _ _ _ _ h₁ h₂ h₃ with h' | h'
      · exact ih (n + 3) (by omega) _ ⟨_, h₀, _, h', _, h₄, _, h₅, hw⟩
      rcases h3 _ _ _ _ h₂ h₃ h₄ with h'' | h''
      · exact ih (n + 3) (by omega) _ ⟨_, h₀, _, h₁, _, h'', _, h₅, hw⟩
      rcases h3 _ _ _ _ h₃ h₄ h₅ with k | k
      · exact ih (n + 3) (by omega) _ ⟨_, h₀, _, h₁, _, h₂, _, k, hw⟩
      obtain rfl := hQQ _ _ _ h k
      exact ⟨_, _, _, _, _, _, h₀, h₁, h₂, h₃, h₄, h₅, h, h', h''⟩

end Walk

/-! ### Counting arcs -/

/-- If two finite sets have as many elements with the property `P`, and one of these is only in the
first set, then another is only in the second. -/
private theorem exists_mem_sdiff {α : Type*} [DecidableEq α] {A B : Finset α} {P : α → Prop}
    [DecidablePred P] (h : #{e ∈ A | P e} = #{e ∈ B | P e}) {a : α} (ha : a ∈ A \ B) (hP : P a) :
    ∃ b ∈ B \ A, P b := by
  by_contra! hno
  have hsub : ({e ∈ B | P e} : Finset α) ⊆ ({e ∈ A | P e} : Finset α) := by
    intro b hb
    grind
  have hmem : a ∈ ({e ∈ B | P e} : Finset α) := by
    rw [Finset.eq_of_subset_of_card_le hsub h.le]
    exact mem_filter.2 ⟨(mem_sdiff.1 ha).1, hP⟩
  exact (mem_sdiff.1 ha).2 (mem_filter.1 hmem).1

/-- The replacement of a subset `S` by a set `T` outside `A` with as many elements of property `P`
does not change the number of elements of `A` with this property. -/
private theorem card_filter_replace {α : Type*} [DecidableEq α] {A S T : Finset α} {P : α → Prop}
    [DecidablePred P] (hS : S ⊆ A) (hT : Disjoint A T) (h : #{e ∈ S | P e} = #{e ∈ T | P e}) :
    #{e ∈ (A \ S) ∪ T | P e} = #{e ∈ A | P e} := by
  rw [filter_union, card_union_of_disjoint, ← h, ← card_union_of_disjoint, ← filter_union,
    sdiff_union_of_subset hS]
  · exact disjoint_filter_filter sdiff_disjoint
  · exact disjoint_filter_filter (hT.mono_left sdiff_subset)

/-! ### Moves -/

/-- A move is a switching or the reversal of a triangle. -/
private def Move (D D' : Finset (V × V)) : Prop := Switching D D' ∨ Reversal D D'

/-- A switching of a graph without self-loops is undone by a switching. -/
private theorem Switching.symm {D D' : Finset (V × V)} (h : Switching D D')
    (hD : ∀ a, (a, a) ∉ D) : Switching D' D := by
  obtain ⟨u, v, x, y, h₁, h₂, h₃, h₄, h₅, h₆, h₇, rfl⟩ := h
  have hux : u ≠ x := by grind
  have hvy : v ≠ y := by grind
  refine ⟨u, y, x, v, by grind, by grind, by grind, by grind, by grind, by grind, by grind, ?_⟩
  ext e
  grind

/-- The reversal of a triangle is undone by the reversal of the reversed triangle. -/
private theorem Reversal.symm {D D' : Finset (V × V)} (h : Reversal D D') : Reversal D' D := by
  obtain ⟨u, v, w, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, rfl⟩ := h
  refine ⟨u, w, v, h₃.symm, h₂.symm, h₁.symm, by grind, by grind, by grind, by grind,
    by grind, by grind, ?_⟩
  ext e
  grind

private theorem Move.symm {D D' : Finset (V × V)} (h : Move D D') (hD : ∀ a, (a, a) ∉ D) :
    Move D' D :=
  h.imp (·.symm hD) Reversal.symm

/-- Two simple directed graphs with the same out-degrees and the same in-degrees. -/
private structure SameDegrees (D D' : Finset (V × V)) : Prop where
  loopless : ∀ a, (a, a) ∉ D
  loopless' : ∀ a, (a, a) ∉ D'
  outDeg : ∀ i, #{e ∈ D | e.1 = i} = #{e ∈ D' | e.1 = i}
  inDeg : ∀ i, #{e ∈ D | e.2 = i} = #{e ∈ D' | e.2 = i}

private theorem SameDegrees.symm {D D' : Finset (V × V)} (h : SameDegrees D D') :
    SameDegrees D' D :=
  ⟨h.loopless', h.loopless, fun i => (h.outDeg i).symm, fun i => (h.inDeg i).symm⟩

private theorem SameDegrees.trans {D D' D'' : Finset (V × V)} (h : SameDegrees D D')
    (h' : SameDegrees D' D'') : SameDegrees D D'' :=
  ⟨h.loopless, h'.loopless', fun i => (h.outDeg i).trans (h'.outDeg i),
    fun i => (h.inDeg i).trans (h'.inDeg i)⟩

private theorem card_filter_pair {α : Type*} [DecidableEq α] {p q : α} (h : p ≠ q) (P : α → Prop)
    [DecidablePred P] :
    #{e ∈ ({p, q} : Finset α) | P e} = (if P p then 1 else 0) + (if P q then 1 else 0) := by
  rw [card_filter, sum_pair h]

private theorem card_filter_triple {α : Type*} [DecidableEq α] {p q r : α} (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (P : α → Prop) [DecidablePred P] :
    #{e ∈ ({p, q, r} : Finset α) | P e} =
      (if P p then 1 else 0) + ((if P q then 1 else 0) + (if P r then 1 else 0)) := by
  rw [card_filter, sum_insert (by simp [hpq, hpr]), sum_pair hqr]

/-- A move keeps the graph simple, and preserves the out-degrees and the in-degrees. -/
private theorem Move.sameDegrees {D D' : Finset (V × V)} (h : Move D D')
    (hD : ∀ a, (a, a) ∉ D) : SameDegrees D D' := by
  rcases h with ⟨u, v, x, y, h₁, h₂, h₃, h₄, h₅, h₆, h₇, rfl⟩ |
    ⟨u, v, w, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, rfl⟩
  · have hux : u ≠ x := by grind
    have hS : {(u, v), (x, y)} ⊆ D := by grind
    have hT : Disjoint D {(u, y), (x, v)} := by grind [disjoint_left]
    refine ⟨hD, by grind, fun i => (card_filter_replace hS hT ?_).symm,
      fun i => (card_filter_replace hS hT ?_).symm⟩ <;>
    rw [card_filter_pair (by simp [hux]), card_filter_pair (by simp [hux])]
    exact add_comm _ _
  · have hS : {(u, v), (v, w), (w, u)} ⊆ D := by grind
    have hT : Disjoint D {(v, u), (w, v), (u, w)} := by grind [disjoint_left]
    refine ⟨hD, by grind, fun i => (card_filter_replace hS hT ?_).symm,
      fun i => (card_filter_replace hS hT ?_).symm⟩ <;>
    rw [card_filter_triple (by simp [h₁]) (by simp [h₃.symm]) (by simp [h₂]),
      card_filter_triple (by simp [h₂]) (by simp [h₁.symm]) (by simp [h₃])] <;>
    dsimp only <;> omega

/-- A move of `D` gives a graph that differs from `D'` in fewer arcs. -/
private def Closer (D D' : Finset (V × V)) : Prop :=
  ∃ D₁, Move D D₁ ∧ #(symmDiff D₁ D') < #(symmDiff D D')

/-- The removal of three elements and the addition of at most one leave fewer elements. -/
private theorem card_lt_of_subset_insert {α : Type*} [DecidableEq α] {A B : Finset α}
    {p q r s : α} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hB : {p, q, r} ⊆ B)
    (hA : A ⊆ insert s (B \ {p, q, r})) : #A < #B := by
  have h₁ := card_le_card hA
  have h₂ := card_insert_le s (B \ {p, q, r})
  have h₃ := card_sdiff_add_card_eq_card hB
  rw [card_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩] at h₃
  omega

/-- Let `(a, b)` and `(d, c)` be arcs of `D` only, and `(a, c)` an arc of `D'` only. If `d ≠ b` and
`(d, b)` is not an arc of `D` only, then a switching of `D` or of `D'` makes the graphs closer. -/
private theorem closer_of_square {D D' : Finset (V × V)} (h : SameDegrees D D') {a b c d : V}
    (hab : (a, b) ∈ D \ D') (hac : (a, c) ∈ D' \ D) (hdc : (d, c) ∈ D \ D') (hdb : d ≠ b)
    (hn : (d, b) ∉ D \ D') : Closer D D' ∨ Closer D' D := by
  have hl := h.loopless
  have hl' := h.loopless'
  simp only [mem_sdiff] at hab hac hdc hn
  have had : a ≠ d := by grind
  have hbc : b ≠ c := by grind
  by_cases hdb' : (d, b) ∈ D
  · right
    refine ⟨_, .inl ⟨a, c, d, b, hac.1, by grind, by grind, hab.2, hdc.2, by grind, by grind, rfl⟩,
      card_lt_of_subset_insert (p := (a, b)) (q := (a, c)) (r := (d, c)) (s := (d, b))
        (by simp [hbc]) (by simp [had]) (by simp [had]) ?_ ?_⟩
    · intro e
      simp only [mem_insert, mem_singleton, mem_symmDiff]
      grind
    · intro e
      simp only [mem_insert, mem_singleton, mem_symmDiff, mem_sdiff, mem_union]
      grind
  · left
    refine ⟨_, .inl ⟨a, b, d, c, hab.1, hdc.1, by grind, hac.2, hdb', by grind, hdb, rfl⟩,
      card_lt_of_subset_insert (p := (a, b)) (q := (a, c)) (r := (d, c)) (s := (d, b))
        (by simp [hbc]) (by simp [had]) (by simp [had]) ?_ ?_⟩
    · intro e
      simp only [mem_insert, mem_singleton, mem_symmDiff]
      grind
    · intro e
      simp only [mem_insert, mem_singleton, mem_symmDiff, mem_sdiff, mem_union]
      grind

/-- If `D` has a directed triangle and `D'` has its reversal, then the reversal of this triangle of
`D` makes the graphs closer. -/
private theorem closer_of_triangle {D D' : Finset (V × V)} (h : SameDegrees D D') {a b c : V}
    (hab : (a, b) ∈ D \ D') (hbc : (b, c) ∈ D \ D') (hca : (c, a) ∈ D \ D')
    (hba : (b, a) ∈ D' \ D) (hcb : (c, b) ∈ D' \ D) (hac : (a, c) ∈ D' \ D) : Closer D D' := by
  have hl := h.loopless
  simp only [mem_sdiff] at hab hbc hca hba hcb hac
  refine ⟨_, .inr ⟨a, b, c, by grind, by grind, by grind, hab.1, hbc.1, hca.1, hba.2, hcb.2, hac.2,
    rfl⟩, card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨(a, b), ?_, ?_⟩)⟩
  · intro e
    simp only [mem_symmDiff]
    grind
  · simp only [mem_symmDiff]
    grind
  · simp only [mem_symmDiff]
    grind

/-! ### The closed walk -/

/-- One step along the arcs in exactly one of `D` and `D'`, seen as entries of a 0-1 matrix whose
rows `Sum.inl a` are the tails and whose columns `Sum.inr b` are the heads: from a row to a column
by an arc of `D` only, and from a column to a row by an arc of `D'` only. -/
private def Step (D D' : Finset (V × V)) : V ⊕ V → V ⊕ V → Prop
  | .inl a, .inr b => (a, b) ∈ D \ D'
  | .inr b, .inl a => (a, b) ∈ D' \ D
  | _, _ => False

private theorem Step.exists_inr {D D' : Finset (V × V)} {a : V} {y : V ⊕ V}
    (h : Step D D' (.inl a) y) : ∃ b, y = .inr b ∧ (a, b) ∈ D \ D' := by
  rcases y with b | b
  · exact h.elim
  · exact ⟨b, rfl, h⟩

private theorem Step.exists_inl {D D' : Finset (V × V)} {b : V} {y : V ⊕ V}
    (h : Step D D' (.inr b) y) : ∃ a, y = .inl a ∧ (a, b) ∈ D' \ D := by
  rcases y with a | a
  · exact ⟨a, rfl, h⟩
  · exact h.elim

/-- A row and a column, in either order, that belong to the same vertex. -/
private def Diagonal : V ⊕ V → V ⊕ V → Prop
  | .inl a, .inr b => a = b
  | .inr b, .inl a => a = b
  | _, _ => False

/-- When no switching makes the graphs closer, the ends of a walk of three steps are related by a
step, or are the row and the column of one vertex. -/
private theorem step_or_diagonal {D D' : Finset (V × V)} (h : SameDegrees D D')
    (hno : ¬ (Closer D D' ∨ Closer D' D)) :
    ∀ x y z w, Step D D' x y → Step D D' y z → Step D D' z w →
      Step D D' x w ∨ Diagonal x w := by
  rintro (a | a) (b | b) (c | c) (d | d) h₁ h₂ h₃ <;>
    try first | exact h₁.elim | exact h₂.elim | exact h₃.elim
  · by_contra! hn
    exact hno (closer_of_square h h₃ h₂ h₁ hn.2 hn.1)
  · by_contra! hn
    exact hno (closer_of_square h.symm h₁ h₂ h₃ hn.2 hn.1).symm

/-- Two different graphs with the same degrees are made closer by a move of one of them. -/
private theorem closer_of_ne {D D' : Finset (V × V)} (h : SameDegrees D D') (hne : D ≠ D') :
    Closer D D' ∨ Closer D' D := by
  by_contra hno
  have hl := h.loopless
  have hl' := h.loopless'
  -- the rows and the columns that a step leaves
  let S : Set (V ⊕ V) := {x | ∃ y, Step D D' x y}
  have hsucc : ∀ x y, Step D D' x y → ∃ z, Step D D' y z := by
    rintro (a | a) (b | b) hxy
    · exact hxy.elim
    · obtain ⟨⟨d, c⟩, hd, rfl⟩ := exists_mem_sdiff (h.inDeg b) hxy rfl
      exact ⟨.inl d, hd⟩
    · obtain ⟨⟨d, c⟩, hd, rfl⟩ := exists_mem_sdiff (h.outDeg b).symm hxy rfl
      exact ⟨.inr c, hd⟩
    · exact hxy.elim
  have hfin : S.Finite := by
    refine ((D.image fun e => Sum.inl e.1) ∪ (D'.image fun e => Sum.inr e.2)).finite_toSet.subset ?_
    rintro (a | a) ⟨b | b, hb⟩
    · exact hb.elim
    · simpa using ⟨b, (mem_sdiff.1 hb).1⟩
    · simpa using ⟨b, (mem_sdiff.1 hb).1⟩
    · exact hb.elim
  have hSne : S.Nonempty := by
    by_contra hemp
    refine hne (Finset.ext fun e => ⟨fun he => ?_, fun he => ?_⟩) <;> by_contra he'
    · exact hemp ⟨.inl e.1, .inr e.2, mem_sdiff.2 ⟨he, he'⟩⟩
    · exact hemp ⟨.inr e.2, .inl e.1, mem_sdiff.2 ⟨he, he'⟩⟩
  obtain ⟨x, n, hw⟩ := Walk.exists_closed hfin hSne fun x ⟨y, hy⟩ => ⟨y, hsucc x y hy, hy⟩
  obtain ⟨x₀, x₁, x₂, x₃, x₄, x₅, h₀, h₁, h₂, h₃, h₄, h₅, d₀, d₁, d₂⟩ :=
    Walk.exists_hexagon (Q := Diagonal) (by rintro (a | a) h <;> exact h)
      (by rintro (a | a) (b | b) h h' <;> simp_all [Step])
      (by rintro (a | a) (b | b) h h' <;> simp_all [Step, Diagonal])
      (by rintro (a | a) h <;> exact h)
      (by rintro (a | a) (b | b) (c | c) h h' <;> simp_all [Diagonal])
      (step_or_diagonal h hno) n x hw
  rcases x₀ with a | a
  · obtain ⟨b, rfl, h₀⟩ := h₀.exists_inr
    obtain ⟨c, rfl, h₁⟩ := h₁.exists_inl
    obtain ⟨_, rfl, h₂⟩ := h₂.exists_inr
    obtain ⟨_, rfl, h₃⟩ := h₃.exists_inl
    obtain ⟨_, rfl, h₄⟩ := h₄.exists_inr
    obtain rfl : a = _ := d₀
    obtain rfl : _ = b := d₁
    obtain rfl : c = _ := d₂
    exact hno (.inl (closer_of_triangle h h₀ h₄ h₂ h₃ h₁ h₅))
  · obtain ⟨b, rfl, h₀⟩ := h₀.exists_inl
    obtain ⟨c, rfl, h₁⟩ := h₁.exists_inr
    obtain ⟨_, rfl, h₂⟩ := h₂.exists_inl
    obtain ⟨_, rfl, h₃⟩ := h₃.exists_inr
    obtain ⟨_, rfl, h₄⟩ := h₄.exists_inl
    obtain rfl : _ = a := d₀
    obtain rfl : b = _ := d₁
    obtain rfl : _ = c := d₂
    exact hno (.inl (closer_of_triangle h h₃ h₁ h₅ h₀ h₄ h₂))

/-! ### Connectedness -/

/-- Switchings and triangle reversals transform any simple directed graph into any other with the
same out-degrees and in-degrees. The proof, by induction on the number of arcs that are in exactly
one of the two graphs, is an argument of this formalization. -/
theorem switching_reversal_connected {D D' : Finset (V × V)} (hD : ∀ a, (a, a) ∉ D)
    (hD' : ∀ a, (a, a) ∉ D') (hout : ∀ i, #{e ∈ D | e.1 = i} = #{e ∈ D' | e.1 = i})
    (hin : ∀ i, #{e ∈ D | e.2 = i} = #{e ∈ D' | e.2 = i}) :
    Relation.ReflTransGen (fun A B => Switching A B ∨ Reversal A B) D D' := by
  suffices H : ∀ n, ∀ D D' : Finset (V × V), SameDegrees D D' → #(symmDiff D D') = n →
      Relation.ReflTransGen Move D D' from H _ D D' ⟨hD, hD', hout, hin⟩ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro D D' h rfl
    by_cases hne : D = D'
    · exact hne ▸ .refl
    rcases closer_of_ne h hne with ⟨D₁, hm, hlt⟩ | ⟨D₁, hm, hlt⟩
    · exact .head hm (ih _ hlt _ _ ((hm.sameDegrees h.loopless).symm.trans h) rfl)
    · rw [symmDiff_comm D₁, symmDiff_comm D'] at hlt
      exact .tail (ih _ hlt _ _ (h.trans (hm.sameDegrees h.loopless')) rfl) (hm.symm h.loopless')

end External.Rao1996
