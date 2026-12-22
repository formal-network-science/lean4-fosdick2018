module

public import Fosdick2018.Graph.Stubs
public import Fosdick2018.Section3.TriangleLoop
public import Fosdick2018.External.Nishimura2018.Defs

/-! # Loopy graphs as sets of edges

The graphs without multiedges are the finite sets of unordered pairs of vertices, the loopy graphs
of `External.Nishimura2018`: its degrees, double edge swaps and triangle-loop swaps are those of the
paper. A triangle-loop swap of a vertex-labeled graph is that of any of its stub-labeled graphs. -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V]

open External.Nishimura2018 in
theorem degree_val (F : Finset (Sym2 V)) (i : V) :
    degree F.val i = External.Nishimura2018.degree F i := rfl

theorem val_sdiff_union {A P Q : Finset (Sym2 V)} (hPQ : Disjoint A Q) :
    ((A \ P) ∪ Q).val = A.val - P.val + Q.val := by
  have h : Disjoint (A \ P) Q := hPQ.mono_left sdiff_subset
  rw [← disjUnion_eq_union _ _ h]
  rfl

theorem val_pair {a b : Sym2 V} (h : a ≠ b) : ({a, b} : Finset (Sym2 V)).val = {a, b} := by
  rw [insert_val_of_notMem (by simpa using h)]
  rfl

theorem val_triple {a b c : Sym2 V} (h : a ≠ b) (h' : a ≠ c) (h'' : b ≠ c) :
    ({a, b, c} : Finset (Sym2 V)).val = {a, b, c} := by
  rw [insert_val_of_notMem (by simp [h, h']), val_pair h'']
  rfl

/-- The double edge swaps of `External.Nishimura2018` are double edge swaps. -/
theorem isSwap_val {A B : Finset (Sym2 V)} (h : External.Nishimura2018.DoubleSwap A B) :
    IsSwap A.val B.val := by
  obtain ⟨u, v, x, y, h1, h2, h3, h4, h5, h6, rfl⟩ := h
  refine ⟨u, v, x, y, ?_, ?_⟩
  · rw [← val_pair h3]
    exact val_le_iff.2 (insert_subset h1 (singleton_subset_iff.2 h2))
  · rw [val_sdiff_union, val_pair h3, val_pair h6, swap]
    simp [disjoint_right, h4, h5]

theorem isTriangleLoopSwap_val_of_loops {A B : Finset (Sym2 V)}
    (h : External.Nishimura2018.LoopsToTriangle A B) :
    IsTriangleLoopSwap id A.val B.val := by
  obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl⟩ := h
  have hl : ({s(u, u), s(v, v), s(w, w)} : Finset (Sym2 V)).val = {s(u, u), s(v, v), s(w, w)} :=
    val_triple (by simp [h1]) (by simp [h3.symm]) (by simp [h2])
  have ht : ({s(u, v), s(v, w), s(w, u)} : Finset (Sym2 V)).val = {s(u, v), s(v, w), s(w, u)} :=
    val_triple (by simp [h1, h3.symm]) (by simp [h2, h3.symm]) (by simp [h2, h1.symm])
  refine ⟨A.val - {s(u, u), s(v, v), s(w, w)}, u, u, v, v, w, w, rfl, rfl, rfl, h1, h2, h3,
    .inl ⟨?_, ?_⟩⟩
  · rw [← hl]
    refine (Multiset.sub_add_cancel (val_le_iff.2 ?_)).symm
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    exacts [h4, h5, h6]
  · rw [val_sdiff_union, hl, ht]
    simp [disjoint_right, h7, h8, h9]

/-- The triangle-loop swaps of `External.Nishimura2018` are triangle-loop swaps. -/
theorem isTriangleLoopSwap_val {A B : Finset (Sym2 V)}
    (h : External.Nishimura2018.TriangleLoopSwap A B) : IsTriangleLoopSwap id A.val B.val :=
  h.elim isTriangleLoopSwap_val_of_loops fun h => (isTriangleLoopSwap_val_of_loops h).symm

theorem IsLoopsTriangle.degree_eq {Q Q' : LoopyMultigraph V} (h : IsLoopsTriangle id Q Q') (i : V) :
    degree Q' i = degree Q i := by
  obtain ⟨u, u', v, v', w, w', h1, h2, h3, -, -, -, rfl, rfl⟩ := h
  simp only [id] at h1 h2 h3
  subst h1 h2 h3
  simp only [Multiset.insert_eq_cons, degree_cons, degree_singleton, count_toMultiset_mk]
  omega

theorem IsTriangleLoopSwap.degree_eq {G H : LoopyMultigraph V} (h : IsTriangleLoopSwap id G H)
    (i : V) : degree H i = degree G i := by
  obtain ⟨R, Q, Q', h1, rfl, rfl⟩ := isTriangleLoopSwap_iff.1 h
  rw [degree_add, degree_add]
  rcases h1 with h1 | h1
  · rw [h1.degree_eq]
  · rw [← h1.degree_eq]

/-- A path of steps between sets of edges is a path of loopy graphs with the same degrees. -/
theorem reflTransGen_val [Fintype V] {k : V → ℕ} {r : Finset (Sym2 V) → Finset (Sym2 V) → Prop}
    {r' : LoopyMultigraph V → LoopyMultigraph V → Prop} (hr : ∀ A B, r A B → r' A.val B.val)
    (hdeg : ∀ {A B}, r' A B → ∀ i, degree B i = degree A i) {A B : Finset (Sym2 V)}
    (h : Relation.ReflTransGen r A B) (hA : A.val ∈ vertexSpace .loopy k) :
    Relation.ReflTransGen (fun G H => r' G H ∧ H ∈ vertexSpace .loopy k) A.val B.val ∧
      B.val ∈ vertexSpace .loopy k := by
  induction h with
  | refl => exact ⟨.refl, hA⟩
  | @tail B C _ h ih =>
    have h1 := hr _ _ h
    have h2 : C.val ∈ vertexSpace .loopy k := mem_vertexSpace.2
      ⟨fun i => (hdeg h1 i).trans ((mem_vertexSpace.1 ih.2).1 i), allows_loopy.2 C.nodup⟩
    exact ⟨ih.1.tail ⟨h1, h2⟩, h2⟩

/-! ### Triangle-loop swaps of stub-labeled graphs -/

variable {k : V → ℕ}

omit [DecidableEq V] in
theorem exists_triple_lift {α β : Type*} {g : α → β} {Q : Multiset α} {x y z : β}
    (h : Q.map g = {x, y, z}) : ∃ a b c, Q = {a, b, c} ∧ g a = x ∧ g b = y ∧ g c = z := by
  classical
  obtain ⟨a, ha, h1, h2⟩ := (Multiset.map_eq_cons g Q {y, z} x).2 h
  obtain ⟨b, hb, h3, h4⟩ := (Multiset.map_eq_cons g (Q.erase a) {z} y).2 h2
  obtain ⟨c, h5, h6⟩ := Multiset.map_eq_singleton.1 h4
  refine ⟨a, b, c, ?_, h1, h3, h6⟩
  rw [← Multiset.cons_erase ha, ← Multiset.cons_erase hb, h5]
  rfl

omit [DecidableEq V] in
theorem exists_le_of_le_map {α β : Type*} {f : α → β} {s : Multiset α} {t : Multiset β}
    (h : t ≤ s.map f) : ∃ s' ≤ s, s'.map f = t := by
  classical
  induction t using Multiset.induction_on generalizing s with
  | empty => exact ⟨0, Multiset.zero_le _, rfl⟩
  | cons b t ih =>
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le h (Multiset.mem_cons_self b t))
    rw [← Multiset.cons_erase ha, Multiset.map_cons, Multiset.cons_le_cons_iff] at h
    obtain ⟨s', hs, rfl⟩ := ih h
    refine ⟨a ::ₘ s', ?_, Multiset.map_cons _ _ _⟩
    rw [← Multiset.cons_erase ha]
    exact Multiset.cons_le_cons a hs

omit [DecidableEq V] in
theorem exists_mk_lift {e : Sym2 (Stub k)} {u v : V} (h : e.map Sigma.fst = s(u, v)) :
    ∃ a b : Stub k, e = s(a, b) ∧ a.1 = u ∧ b.1 = v := by
  induction e with
  | h a b =>
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [⟨a, b, rfl, h1, h2⟩, ⟨b, a, Sym2.eq_swap, h2, h1⟩]

omit [DecidableEq V] in
/-- A triangle-loop swap of the vertex-labeled graph of `E` is that of a triangle-loop swap of
`E`. -/
theorem exists_isTriangleLoopSwap_lift {E : LoopyMultigraph (Stub k)} {H : LoopyMultigraph V}
    (h : IsTriangleLoopSwap id (unlabel E) H) :
    ∃ F, IsTriangleLoopSwap Sigma.fst E F ∧ unlabel F = H := by
  classical
  have hadd : ∀ {R Q : LoopyMultigraph V}, unlabel E = R + Q →
      ∃ R' Q' : LoopyMultigraph (Stub k), E = R' + Q' ∧ unlabel R' = R ∧ unlabel Q' = Q := by
    intro R Q h
    obtain ⟨Q', hle, hQ⟩ := exists_le_of_le_map (f := Sym2.map Sigma.fst) (s := E)
      (h.symm ▸ Multiset.le_add_left Q R : Q ≤ unlabel E)
    refine ⟨E - Q', Q', (Multiset.sub_add_cancel hle).symm, ?_, hQ⟩
    rw [unlabel_sub hle, h, show unlabel Q' = Q from hQ, Multiset.add_sub_cancel_right]
  obtain ⟨R, u, u', v, v', w, w', h1, h2, h3, h4, h5, h6, ⟨h7, rfl⟩ | ⟨h7, rfl⟩⟩ := h <;>
    simp only [id] at h1 h2 h3 h4 h5 h6 <;> subst h1 h2 h3
  · obtain ⟨R', Q', rfl, rfl, hQ⟩ := hadd h7
    obtain ⟨e₁, e₂, e₃, rfl, he₁, he₂, he₃⟩ := exists_triple_lift hQ
    obtain ⟨a, a', rfl, ha, ha'⟩ := exists_mk_lift he₁
    obtain ⟨b, b', rfl, hb, hb'⟩ := exists_mk_lift he₂
    obtain ⟨c, c', rfl, hc, hc'⟩ := exists_mk_lift he₃
    refine ⟨R' + {s(a', b), s(b', c), s(c', a)}, ⟨R', a, a', b, b', c, c', ha.trans ha'.symm,
      hb.trans hb'.symm, hc.trans hc'.symm, by rwa [ha, hb], by rwa [hb, hc], by rwa [hc, ha],
      .inl ⟨rfl, rfl⟩⟩, ?_⟩
    rw [unlabel_add]
    simp [ha, hb, hc, ha', hb', hc']
  · obtain ⟨R', Q', rfl, rfl, hQ⟩ := hadd h7
    obtain ⟨e₁, e₂, e₃, rfl, he₁, he₂, he₃⟩ := exists_triple_lift hQ
    obtain ⟨a', b, rfl, ha', hb⟩ := exists_mk_lift he₁
    obtain ⟨b', c, rfl, hb', hc⟩ := exists_mk_lift he₂
    obtain ⟨c', a, rfl, hc', ha⟩ := exists_mk_lift he₃
    refine ⟨R' + {s(a, a'), s(b, b'), s(c, c')}, ⟨R', a, a', b, b', c, c', ha.trans ha'.symm,
      hb.trans hb'.symm, hc.trans hc'.symm, by rwa [ha, hb], by rwa [hb, hc], by rwa [hc, ha],
      .inr ⟨rfl, rfl⟩⟩, ?_⟩
    rw [unlabel_add]
    simp [ha, hb, hc, ha', hb', hc']

theorem IsLoopsTriangle.degree_fst {Q Q' : LoopyMultigraph (Stub k)}
    (h : IsLoopsTriangle Sigma.fst Q Q') (s : Stub k) : degree Q' s = degree Q s := by
  obtain ⟨u, u', v, v', w, w', -, -, -, -, -, -, rfl, rfl⟩ := h
  simp only [Multiset.insert_eq_cons, degree_cons, degree_singleton, count_toMultiset_mk]
  omega

theorem IsTriangleLoopSwap.degree_fst {E F : LoopyMultigraph (Stub k)}
    (h : IsTriangleLoopSwap Sigma.fst E F) (s : Stub k) : degree F s = degree E s := by
  obtain ⟨R, Q, Q', h1, rfl, rfl⟩ := isTriangleLoopSwap_iff.1 h
  rw [degree_add, degree_add]
  rcases h1 with h1 | h1
  · rw [h1.degree_fst]
  · rw [← h1.degree_fst]

end Fosdick2018
