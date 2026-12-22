module

public import Fosdick2018.Defs

/-! # Loopy multigraphs, their degrees and their spaces

The basic facts on the definitions of `Fosdick2018.Defs`: the degrees and the number of edges of a
graph, the membership in the graph spaces, the removal of stub labels, and the effect of a double
edge swap. -/

@[expose] public section

open Finset

namespace Fosdick2018

section Degree

variable {V : Type*} [DecidableEq V]

theorem weight_comm (G : LoopyMultigraph V) (i j : V) : weight G i j = weight G j i := by
  rw [weight, weight, Sym2.eq_swap]

@[simp] theorem degree_zero (i : V) : degree (0 : LoopyMultigraph V) i = 0 := rfl

@[simp] theorem degree_cons (e : Sym2 V) (G : LoopyMultigraph V) (i : V) :
    degree (e ::ₘ G) i = e.toMultiset.count i + degree G i := by
  simp [degree]

@[simp] theorem degree_add (G H : LoopyMultigraph V) (i : V) :
    degree (G + H) i = degree G i + degree H i := by
  simp [degree]

@[simp] theorem degree_singleton (e : Sym2 V) (i : V) :
    degree ({e} : LoopyMultigraph V) i = e.toMultiset.count i := by
  simp [degree]

theorem count_toMultiset_mk (u v i : V) :
    (s(u, v) : Sym2 V).toMultiset.count i = (if i = u then 1 else 0) + if i = v then 1 else 0 := by
  have : (s(u, v) : Sym2 V).toMultiset = {u, v} := rfl
  rw [this, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, add_comm]

theorem degree_pair (e f : Sym2 V) (i : V) :
    degree ({e, f} : LoopyMultigraph V) i = e.toMultiset.count i + f.toMultiset.count i := by
  simp [Multiset.insert_eq_cons]

theorem degree_sub {P G : LoopyMultigraph V} (h : P ≤ G) (i : V) :
    degree (G - P) i + degree P i = degree G i := by
  rw [← degree_add, Multiset.sub_add_cancel h]

theorem degree_mono {P G : LoopyMultigraph V} (h : P ≤ G) (i : V) : degree P i ≤ degree G i := by
  rw [← degree_sub h]; exact Nat.le_add_left _ _

/-- The swap `(u,v), (x,y) ⇝ (u,x), (v,y)` preserves the degrees. -/
theorem degree_swap {G : LoopyMultigraph V} {u v x y : V} (h : {s(u, v), s(x, y)} ≤ G) (i : V) :
    degree (swap G u v x y) i = degree G i := by
  rw [swap, degree_add, ← degree_sub h i, degree_pair, degree_pair]
  simp only [count_toMultiset_mk]
  omega

theorem card_swap {G : LoopyMultigraph V} {u v x y : V} (h : {s(u, v), s(x, y)} ≤ G) :
    (swap G u v x y).card = G.card := by
  have := Multiset.card_le_card h
  rw [swap, Multiset.card_add, Multiset.card_sub h]
  simp at this ⊢
  omega

/-- **Section 2.1** (`swap_degrees`). A double edge swap preserves the degree sequence. -/
theorem IsSwap.degree_eq {G H : LoopyMultigraph V} (h : IsSwap G H) (i : V) :
    degree H i = degree G i := by
  obtain ⟨u, v, x, y, h, rfl⟩ := h
  exact degree_swap h i

theorem IsSwap.card_eq {G H : LoopyMultigraph V} (h : IsSwap G H) : H.card = G.card := by
  obtain ⟨u, v, x, y, h, rfl⟩ := h
  exact card_swap h

/-- **Section 2.2** (`reciprocal_swap`). The reciprocal swap `(u,x), (v,y) ⇝ (u,v), (x,y)` undoes
the swap `(u,v), (x,y) ⇝ (u,x), (v,y)`. -/
theorem swap_swap {G : LoopyMultigraph V} {u v x y : V} (h : {s(u, v), s(x, y)} ≤ G) :
    {s(u, x), s(v, y)} ≤ swap G u v x y ∧ swap (swap G u v x y) u x v y = G := by
  refine ⟨Multiset.le_add_left _ _, ?_⟩
  rw [swap, swap, Multiset.add_sub_cancel_right, Multiset.sub_add_cancel h]

theorem IsSwap.symm {G H : LoopyMultigraph V} (h : IsSwap G H) : IsSwap H G := by
  obtain ⟨u, v, x, y, h, rfl⟩ := h
  exact ⟨u, x, v, y, (swap_swap h).1, (swap_swap h).2.symm⟩

theorem isSwap_comm {G H : LoopyMultigraph V} : IsSwap G H ↔ IsSwap H G := ⟨.symm, .symm⟩

/-- A double edge swap, by the edges that it leaves alone. -/
theorem isSwap_iff_exists_add {G H : LoopyMultigraph V} :
    IsSwap G H ↔ ∃ (R : LoopyMultigraph V) (u v x y : V),
      G = R + {s(u, v), s(x, y)} ∧ H = R + {s(u, x), s(v, y)} := by
  constructor
  · rintro ⟨u, v, x, y, h, rfl⟩
    exact ⟨G - {s(u, v), s(x, y)}, u, v, x, y, (Multiset.sub_add_cancel h).symm, rfl⟩
  · rintro ⟨R, u, v, x, y, rfl, rfl⟩
    exact ⟨u, v, x, y, Multiset.le_add_left _ _, by rw [swap, Multiset.add_sub_cancel_right]⟩

end Degree

section Unlabel

variable {V : Type*}

@[simp] theorem allows_loopyMultigraph (G : LoopyMultigraph V) :
    Kind.loopyMultigraph.Allows G := by simp [Kind.Allows, Kind.loopyMultigraph]

theorem allows_simple {G : LoopyMultigraph V} :
    Kind.simple.Allows G ↔ (∀ e ∈ G, ¬ e.IsDiag) ∧ G.Nodup := by simp [Kind.Allows, Kind.simple]

theorem allows_multigraph {G : LoopyMultigraph V} :
    Kind.multigraph.Allows G ↔ ∀ e ∈ G, ¬ e.IsDiag := by simp [Kind.Allows, Kind.multigraph]

theorem allows_loopy {G : LoopyMultigraph V} : Kind.loopy.Allows G ↔ G.Nodup := by
  simp [Kind.Allows, Kind.loopy]

variable {k : V → ℕ}

@[simp] theorem unlabel_zero : unlabel (0 : LoopyMultigraph (Stub k)) = 0 := rfl

@[simp] theorem unlabel_add (E F : LoopyMultigraph (Stub k)) :
    unlabel (E + F) = unlabel E + unlabel F := Multiset.map_add _ _ _

@[simp] theorem unlabel_cons (e : Sym2 (Stub k)) (E : LoopyMultigraph (Stub k)) :
    unlabel (e ::ₘ E) = e.map Sigma.fst ::ₘ unlabel E := Multiset.map_cons _ _ _

@[simp] theorem unlabel_singleton (e : Sym2 (Stub k)) :
    unlabel ({e} : LoopyMultigraph (Stub k)) = {e.map Sigma.fst} := rfl

@[simp] theorem card_unlabel (E : LoopyMultigraph (Stub k)) : (unlabel E).card = E.card :=
  Multiset.card_map _ _

theorem unlabel_mono {E F : LoopyMultigraph (Stub k)} (h : E ≤ F) : unlabel E ≤ unlabel F :=
  Multiset.map_le_map h

theorem unlabel_pair (a b c d : Stub k) :
    unlabel ({s(a, b), s(c, d)} : LoopyMultigraph (Stub k)) = {s(a.1, b.1), s(c.1, d.1)} := rfl

theorem numEdges_one [Fintype V] : numEdges (fun _ : Stub k => 1) = numEdges k := by
  simp [numEdges]

variable [DecidableEq V]

theorem unlabel_sub {P E : LoopyMultigraph (Stub k)} (h : P ≤ E) :
    unlabel (E - P) = unlabel E - unlabel P := by
  conv_rhs => rw [← Multiset.sub_add_cancel h, unlabel_add, Multiset.add_sub_cancel_right]

/-- A stub-labeled double edge swap is a vertex-labeled one, when the stub labels are ignored. -/
theorem unlabel_swap {E : LoopyMultigraph (Stub k)} {a b c d : Stub k}
    (h : {s(a, b), s(c, d)} ≤ E) :
    unlabel (swap E a b c d) = swap (unlabel E) a.1 b.1 c.1 d.1 := by
  rw [swap, unlabel_add, unlabel_sub h, unlabel_pair, unlabel_pair, swap]

theorem IsSwap.unlabel {E F : LoopyMultigraph (Stub k)} (h : IsSwap E F) :
    IsSwap (unlabel E) (unlabel F) := by
  obtain ⟨a, b, c, d, h, rfl⟩ := h
  exact ⟨a.1, b.1, c.1, d.1, unlabel_mono h, unlabel_swap h⟩

/-- The degree of a vertex is the sum of the degrees of its stubs. -/
theorem degree_unlabel (E : LoopyMultigraph (Stub k)) (i : V) :
    degree (unlabel E) i = ∑ s, degree E ⟨i, s⟩ := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons e E ih =>
    rw [unlabel_cons, degree_cons, ih]
    simp only [degree_cons, sum_add_distrib, add_left_inj]
    induction e with
    | h a b =>
      obtain ⟨a, s⟩ := a
      obtain ⟨b, t⟩ := b
      rw [Sym2.map_mk]
      simp only [count_toMultiset_mk, sum_add_distrib, Sigma.mk.injEq]
      congr 1
      · by_cases h : i = a
        · subst h; simp
        · simp [h]
      · by_cases h : i = b
        · subst h; simp
        · simp [h]

/-- The graph that a set of edges in which each stub has degree one becomes, upon removal of the
stub labels, has the degree sequence `k`. -/
theorem degree_unlabel_of_forall_eq_one {E : LoopyMultigraph (Stub k)} (h : ∀ s, degree E s = 1)
    (i : V) : degree (unlabel E) i = k i := by
  simp [degree_unlabel, h]

end Unlabel

section Space

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem sum_count_toMultiset (e : Sym2 V) : ∑ i, e.toMultiset.count i = 2 := by
  induction e with
  | h u v => simp [count_toMultiset_mk, sum_add_distrib]

theorem degree_eq_sum (G : LoopyMultigraph V) (i : V) :
    degree G i = ∑ j, weight G i j + weight G i i := by
  induction G using Multiset.induction_on with
  | empty => simp [weight]
  | cons e G ih =>
    simp only [weight] at ih
    rw [degree_cons, ih]
    simp only [weight, Multiset.count_cons, sum_add_distrib]
    have h : e.toMultiset.count i =
        (∑ j, if s(i, j) = e then 1 else 0) + if s(i, i) = e then 1 else 0 := by
      induction e with
      | h u v =>
        rw [count_toMultiset_mk]
        by_cases hu : i = u
        · subst hu
          have : ∀ j, (s(i, j) = s(i, v)) ↔ j = v := fun j => by
            rw [Sym2.eq_iff]; grind
          simp only [this, sum_ite_eq', mem_univ, ite_true]
        · by_cases hv : i = v
          · subst hv
            have : ∀ j, (s(i, j) = s(u, i)) ↔ j = u := fun j => by
              rw [Sym2.eq_iff]; grind
            simp only [this, sum_ite_eq', mem_univ, ite_true]
            omega
          · have : ∀ j, ¬ (s(i, j) = s(u, v)) := fun j => by
              rw [Sym2.eq_iff]; grind
            simp [this, hu, hv]
    rw [h]
    ring

/-- The degrees add up to twice the number of edges. -/
theorem sum_degree (G : LoopyMultigraph V) : ∑ i, degree G i = 2 * G.card := by
  induction G using Multiset.induction_on with
  | empty => simp
  | cons e G ih =>
    simp only [degree_cons, sum_add_distrib, ih, sum_count_toMultiset, Multiset.card_cons]
    ring

theorem card_eq_numEdges {k : V → ℕ} {G : LoopyMultigraph V} (h : ∀ i, degree G i = k i) :
    G.card = numEdges k := by
  rw [numEdges, ← funext h, sum_degree]; omega

/-- The vertex-labeled space is the set of all the graphs of its kind with the degrees `k_i`. -/
@[simp] theorem mem_vertexSpace {κ : Kind} {k : V → ℕ} {G : LoopyMultigraph V} :
    G ∈ vertexSpace κ k ↔ (∀ i, degree G i = k i) ∧ κ.Allows G := by
  simp only [vertexSpace, mem_filter, mem_image, mem_univ, true_and, and_iff_right_iff_imp]
  exact fun h => ⟨⟨G, card_eq_numEdges h.1⟩, rfl⟩

theorem vertexSpace_subset (κ : Kind) (k : V → ℕ) :
    vertexSpace κ k ⊆ vertexSpace .loopyMultigraph k := fun G h => by
  simp only [mem_vertexSpace, allows_loopyMultigraph, and_true] at h ⊢
  exact h.1

variable {k : V → ℕ}

theorem mem_stubLabeled {S : Finset (LoopyMultigraph V)} {E : LoopyMultigraph (Stub k)} :
    E ∈ stubLabeled k S ↔ (∀ s, degree E s = 1) ∧ unlabel E ∈ S := by
  simp [stubLabeled]

/-- The stub-labeled space is the set of all the graphs on the stubs in which each stub has degree
one, and which are of its kind upon removal of the stub labels. -/
theorem mem_stubSpace {κ : Kind} {E : LoopyMultigraph (Stub k)} :
    E ∈ stubSpace κ k ↔ (∀ s, degree E s = 1) ∧ κ.Allows (unlabel E) := by
  rw [stubSpace, mem_stubLabeled, mem_vertexSpace]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, degree_unlabel_of_forall_eq_one h.1, h.2⟩⟩

/-- The stub-labeled graphs of a space `S` are stub-labeled loopy multigraphs. -/
theorem stubLabeled_subset (S : Finset (LoopyMultigraph V)) :
    stubLabeled k S ⊆ stubSpace .loopyMultigraph k := fun _ hE =>
  mem_stubSpace.2 ⟨(mem_stubLabeled.1 hE).1, allows_loopyMultigraph _⟩

theorem stubSpace_subset (κ : Kind) (k : V → ℕ) :
    stubSpace κ k ⊆ stubSpace .loopyMultigraph k := stubLabeled_subset _

end Space

end Fosdick2018
