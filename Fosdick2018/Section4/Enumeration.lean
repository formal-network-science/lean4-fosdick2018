module

public import Fosdick2018.Graph.Enumerate
public import Fosdick2018.Graph.Stubs
public import Fosdick2018.Section1.AdjacencyMatrix
public import Mathlib.GroupTheory.Perm.DomMulAct

/-! # Section 4: the number of stub-labeled graphs of a vertex-labeled graph -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-! ### The stubs as the ends of the edges -/

/-- The vertex of one of the two ends of an edge, for a fixed way to write each edge as an ordered
pair. -/
noncomputable def enum_endVertex (e : Sym2 V) (b : Bool) : V := if b then e.out.2 else e.out.1

omit [DecidableEq V] [Fintype V] in
theorem enum_mk_endVertex (e : Sym2 V) : s(enum_endVertex e false, enum_endVertex e true) = e := by
  simpa [enum_endVertex] using Sym2.mk_fst_out_snd_out e

omit [DecidableEq V] [Fintype V] in
/-- Exchanging the two ends of an edge preserves their vertices only when the edge is a
self-loop. -/
theorem enum_endVertex_xor {e : Sym2 V} {t : Bool} :
    (∀ b, enum_endVertex e (b ^^ t) = enum_endVertex e b) ↔ (t = true → e.IsDiag) := by
  have h : e.IsDiag ↔ enum_endVertex e false = enum_endVertex e true := by
    conv_lhs => rw [← enum_mk_endVertex e]
    exact Sym2.mk_isDiag_iff
  rw [h]
  cases t <;> simp [eq_comm]

/-- The edges of a stub-labeled graph of `G` over the pair `e` of vertices are `w_e` in number: with
a numbering of these edges, the stubs are the ends of the edges of `G`. -/
theorem enum_exists_stub_equiv_ends {E : LoopyMultigraph (Stub k)} (hE : ∀ s, degree E s = 1)
    {G : LoopyMultigraph V} (hG : unlabel E = G) :
    ∃ o : (Σ e : Sym2 V, Fin (G.count e)) × Bool ≃ Stub k,
      (∀ x b, (o (x, b)).1 = enum_endVertex x.1 b) ∧
        E = univ.val.map fun x => s(o (x, false), o (x, true)) := by
  have hnd : E.Nodup := Multiset.nodup_iff_count_le_one.2 fun e => by
    by_cases he : e ∈ E
    · induction e with
      | h a b => exact (weight_eq_one hE he).le
    · rw [Multiset.count_eq_zero_of_notMem he]; omega
  have hab : ∀ e : {e // e ∈ E}, ∃ p : Stub k × Stub k, s(p.1, p.2) = e.1 ∧
      p.1.1 = enum_endVertex (e.1.map Sigma.fst) false ∧
      p.2.1 = enum_endVertex (e.1.map Sigma.fst) true := by
    rintro ⟨e, he⟩
    induction e with
    | h a b =>
      have h := enum_mk_endVertex (Sym2.map Sigma.fst s(a, b))
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(a, b), rfl, h1.symm, h2.symm⟩
      · exact ⟨(b, a), Sym2.eq_swap, h1.symm, h2.symm⟩
  choose p hp hp1 hp2 using hab
  have hcard : ∀ e : Sym2 V, Fintype.card {x : {e // e ∈ E} // x.1.map Sigma.fst = e} =
      G.count e := by
    intro e
    rw [← hG, unlabel, Multiset.count_map, ← Nat.card_eq_fintype_card, Nat.card_congr
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ E) fun x => Sym2.map Sigma.fst x = e),
      Nat.subtype_card (⟨E.filter fun x => e = Sym2.map Sigma.fst x, hnd.filter _⟩ :
        Finset (Sym2 (Stub k))) fun x => by simp [eq_comm]]
    rfl
  let φ : (Σ e : Sym2 V, Fin (G.count e)) ≃ {e // e ∈ E} :=
    (Equiv.sigmaCongrRight fun e => (Fintype.equivFinOfCardEq (hcard e)).symm).trans
      (Equiv.sigmaFiberEquiv fun x : {e // e ∈ E} => x.1.map Sigma.fst)
  have hφ : ∀ x, (φ x).1.map Sigma.fst = x.1 := fun x =>
    ((Fintype.equivFinOfCardEq (hcard x.1)).symm x.2).2
  let f : (Σ e : Sym2 V, Fin (G.count e)) × Bool → Stub k :=
    fun x => if x.2 then (p (φ x.1)).2 else (p (φ x.1)).1
  have hfmem : ∀ x, f x ∈ (φ x.1).1 := by
    rintro ⟨x, b⟩
    rw [← hp]
    cases b <;> simp [f]
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x, b⟩ ⟨y, c⟩ h
      have hxy : x = y := by
        refine φ.injective (Subtype.ext ?_)
        have h1 := hfmem (x, b)
        have h2 := hfmem (y, c)
        rw [h] at h1
        obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.1 h2
        rw [hz]
        exact eq_of_mem_of_degree_eq_one hE (hz ▸ (φ y).2) (φ x).2 h1
      subst hxy
      have hne : (p (φ x)).1 ≠ (p (φ x)).2 := by
        intro h0
        have h1 := (φ x).2
        rw [← hp, h0] at h1
        have h2 := degree_mono (Multiset.singleton_le.2 h1) (p (φ x)).2
        rw [hE, degree_singleton, count_toMultiset_mk] at h2
        simp at h2
      cases b <;> cases c
      · rfl
      · exact absurd h hne
      · exact absurd h.symm hne
      · rfl
    · intro a
      obtain ⟨b, hb⟩ := exists_mem_of_degree_pos (G := E) (i := a) (by rw [hE]; omega)
      have h1 := hp ⟨_, hb⟩
      rcases Sym2.eq_iff.1 h1 with ⟨h2, -⟩ | ⟨-, h2⟩
      · exact ⟨(φ.symm ⟨_, hb⟩, false), by simp [f, h2]⟩
      · exact ⟨(φ.symm ⟨_, hb⟩, true), by simp [f, h2]⟩
  refine ⟨Equiv.ofBijective f hf, ?_, ?_⟩
  · rintro x (_ | _)
    · simp [f, hp1, hφ]
    · simp [f, hp2, hφ]
  · have h1 : (univ.val.map fun x => s(f (x, false), f (x, true))) =
        univ.val.map (Subtype.val ∘ φ) :=
      Multiset.map_congr rfl fun x _ => by simp [f, hp]
    have h2 : (univ : Finset {e // e ∈ E}).val = E.attach := by
      refine (Multiset.Nodup.ext (Finset.nodup _) (Multiset.nodup_attach.2 hnd)).2 fun x => ?_
      simp
    change E = univ.val.map fun x => s(f (x, false), f (x, true))
    rw [h1, ← Multiset.map_map, Multiset.map_univ_val_equiv, h2, Multiset.attach_map_val]

/-! ### The arrangements of the stubs -/

/-- The arrangements of the stubs: a permutation of the `k_i` stubs of each vertex `i`. -/
abbrev StubPerm (k : V → ℕ) := ∀ i, Equiv.Perm (Fin (k i))

/-- A stub-labeled graph after an arrangement of its stubs. -/
def StubPerm.relabel (σ : StubPerm k) (E : LoopyMultigraph (Stub k)) :
    LoopyMultigraph (Stub k) :=
  E.map (Sym2.map (Equiv.sigmaCongrRight σ))

omit [DecidableEq V] [Fintype V] in
/-- A permutation of all the stubs that preserves the vertex of each stub is an arrangement of the
stubs of each vertex. -/
theorem enum_exists_stubPerm {τ : Equiv.Perm (Stub k)} (h : ∀ a, (τ a).1 = a.1) :
    ∃ σ : StubPerm k, Equiv.sigmaCongrRight σ = τ := by
  have h1 : ∀ i (s : Fin (k i)), ∃ t : Fin (k i), (⟨i, t⟩ : Stub k) = τ ⟨i, s⟩ := by
    intro i s
    have h2 := h ⟨i, s⟩
    generalize τ ⟨i, s⟩ = b at h2
    obtain ⟨j, t⟩ := b
    obtain rfl : j = i := h2
    exact ⟨t, rfl⟩
  choose g hg using h1
  have hinj : ∀ i, Function.Injective (g i) := fun i s s' hs => by
    have h2 := hg i s
    rw [hs, hg i s'] at h2
    simpa using h2.symm
  refine ⟨fun i => Equiv.ofBijective (g i) (Finite.injective_iff_bijective.1 (hinj i)), ?_⟩
  ext1 ⟨i, s⟩
  exact hg i s

/-- **Section 4** (`stub_arrangements`). The set of `k_i` stubs of vertex `i` can be arranged in
`k_i!` ways, and two stub-labeled graphs correspond to the same vertex-labeled graph if and only if
they differ by an arrangement of the stubs. -/
theorem unlabel_eq_iff_exists_relabel {E F : LoopyMultigraph (Stub k)} (hE : ∀ s, degree E s = 1)
    (hF : ∀ s, degree F s = 1) :
    unlabel E = unlabel F ↔ ∃ σ : StubPerm k, σ.relabel E = F := by
  constructor
  · intro h
    obtain ⟨o, ho, hoE⟩ := enum_exists_stub_equiv_ends hE h
    obtain ⟨o', ho', hoF⟩ := enum_exists_stub_equiv_ends hF rfl
    obtain ⟨σ, hσ⟩ := enum_exists_stubPerm (τ := o.symm.trans o') fun a => by
      obtain ⟨⟨x, b⟩, rfl⟩ := o.surjective a
      rw [Equiv.trans_apply, Equiv.symm_apply_apply, ho, ho']
    refine ⟨σ, ?_⟩
    rw [StubPerm.relabel, hσ, hoE, Multiset.map_map]
    conv_rhs => rw [hoF]
    exact Multiset.map_congr rfl fun x _ => by simp
  · rintro ⟨σ, rfl⟩
    exact (unlabel_relabel (σ := Equiv.sigmaCongrRight σ) (fun _ => rfl) E).symm

/-- The permutation of the ends of the edges that takes the edge `x` to the edge `π x`, and
exchanges its two ends when `t x` is true. -/
def enum_permEnds {X : Type*} (π : Equiv.Perm X) (t : X → Bool) : Equiv.Perm (X × Bool) where
  toFun x := (π x.1, x.2 ^^ t x.1)
  invFun x := (π.symm x.1, x.2 ^^ t (π.symm x.1))
  left_inv x := by simp
  right_inv x := by simp

theorem enum_permEnds_apply {X : Type*} (π : Equiv.Perm X) (t : X → Bool) (x : X) (b : Bool) :
    enum_permEnds π t (x, b) = (π x, b ^^ t x) := rfl

/-- An arrangement of the stubs that leads to an identical configuration permutes the edges, and
exchanges the two ends of some of them. -/
theorem enum_exists_permEnds {α X : Type*} [Fintype X] {E : LoopyMultigraph α}
    {o : X × Bool ≃ α} (hE : E = univ.val.map fun x => s(o (x, false), o (x, true)))
    {τ : Equiv.Perm α} (h : Fosdick2018.relabel τ E = E) :
    ∃ (π : Equiv.Perm X) (t : X → Bool), ∀ x, τ (o x) = o (enum_permEnds π t x) := by
  have h1 : ∀ x, ∃ (y : X) (c : Bool), ∀ b, τ (o (x, b)) = o (y, b ^^ c) := by
    intro x
    have hx : s(o (x, false), o (x, true)) ∈ E := by
      rw [hE]; exact Multiset.mem_map.2 ⟨x, mem_univ x, rfl⟩
    have h2 := mem_relabel (σ := τ) hx
    rw [h, hE] at h2
    obtain ⟨y, -, hy⟩ := Multiset.mem_map.1 h2
    rcases Sym2.eq_iff.1 hy with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨y, false, by rintro (_ | _) <;> simp [h3, h4]⟩
    · exact ⟨y, true, by rintro (_ | _) <;> simp [h3, h4]⟩
  choose π t hπ using h1
  have hinj : Function.Injective π := fun x x' hx => by
    have h2 : τ (o (x, t x)) = τ (o (x', t x')) := by simp [hπ, hx]
    exact congrArg Prod.fst (o.injective (τ.injective h2))
  exact ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj), t, fun x => hπ x.1 x.2⟩

/-- A product over the self-loops, by their vertices. -/
theorem enum_prod_isDiag {M : Type*} [CommMonoid M] (g : Sym2 V → M) :
    ∏ e : Sym2 V with e.IsDiag, g e = ∏ i, g s(i, i) := by
  refine (prod_bij (fun i _ => s(i, i)) (fun i _ => by simp) (fun i _ j _ h => by simpa using h)
    (fun e he => ?_) fun _ _ => rfl).symm
  induction e with
  | h i j =>
    obtain rfl : i = j := by simpa using he
    exact ⟨i, mem_univ i, rfl⟩

/-- **Section 4** (`identical_configurations`). The number of arrangements of the stubs that lead to
an identical configuration is `∏_{i<j} w_ij! ∏_i w_ii! 2^{w_ii}`. -/
theorem card_relabel_eq_self {E : LoopyMultigraph (Stub k)} (hE : ∀ s, degree E s = 1) :
    Fintype.card {σ : StubPerm k // σ.relabel E = E} =
      (∏ i, (weight (unlabel E) i i).factorial * 2 ^ weight (unlabel E) i i) *
        ∏ e : Sym2 V with ¬ e.IsDiag, ((unlabel E).count e).factorial := by
  classical
  generalize hG : unlabel E = G
  obtain ⟨o, ho, hoE⟩ := enum_exists_stub_equiv_ends hE hG
  let X := Σ e : Sym2 V, Fin (G.count e)
  let Φ : {π : Equiv.Perm X // Sigma.fst ∘ π = Sigma.fst} ×
      (∀ x : X, {t : Bool // t = true → x.1.IsDiag}) →
      {τ : Equiv.Perm (Stub k) // (∀ a, (τ a).1 = a.1) ∧ Fosdick2018.relabel τ E = E} :=
    fun p => ⟨o.permCongr (enum_permEnds p.1.1 fun x => (p.2 x).1), by
      have hπ : ∀ x, (p.1.1 x).1 = x.1 := congrFun p.1.2
      constructor
      · intro a
        obtain ⟨⟨x, b⟩, rfl⟩ := o.surjective a
        rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, enum_permEnds_apply, ho, ho, hπ]
        exact enum_endVertex_xor.2 (p.2 x).2 b
      · conv_rhs => rw [hoE, ← Multiset.map_univ_val_equiv p.1.1, Multiset.map_map]
        rw [Fosdick2018.relabel]
        conv_lhs => rw [hoE, Multiset.map_map]
        refine Multiset.map_congr rfl fun x _ => ?_
        simp only [Function.comp_apply, Sym2.map_mk, Equiv.permCongr_apply, Equiv.symm_apply_apply,
          enum_permEnds_apply]
        cases (p.2 x).1
        · rfl
        · exact Sym2.eq_swap⟩
  have hΦ : Function.Bijective Φ := by
    constructor
    · rintro ⟨⟨π, hπ⟩, t⟩ ⟨⟨π', hπ'⟩, t'⟩ h
      have h1 : enum_permEnds π (fun x => (t x).1) = enum_permEnds π' fun x => (t' x).1 :=
        o.permCongr.injective (congrArg Subtype.val h)
      have h2 : ∀ x, π x = π' x ∧ (t x).1 = (t' x).1 := fun x => by
        simpa [enum_permEnds] using congrArg (fun τ : Equiv.Perm (X × Bool) => τ (x, false)) h1
      obtain rfl : π = π' := Equiv.ext fun x => (h2 x).1
      obtain rfl : t = t' := funext fun x => Subtype.ext (h2 x).2
      rfl
    · rintro ⟨τ, h1, h2⟩
      obtain ⟨π, t, h⟩ := enum_exists_permEnds hoE h2
      have hπ : ∀ x, (π x).1 = x.1 := fun x => by
        have h3 : ∀ b, enum_endVertex (π x).1 (b ^^ t x) = enum_endVertex x.1 b := fun b => by
          rw [← ho, ← ho, ← h1 (o (x, b)), h]; rfl
        rw [← enum_mk_endVertex (π x).1, ← enum_mk_endVertex x.1, ← h3 false, ← h3 true]
        cases t x
        · rfl
        · exact Sym2.eq_swap
      refine ⟨⟨⟨π, funext hπ⟩, fun x => ⟨t x, enum_endVertex_xor.1 fun b => ?_⟩⟩, ?_⟩
      · have h3 := h1 (o (x, b))
        rw [h, enum_permEnds_apply, ho, ho, hπ] at h3
        exact h3
      · refine Subtype.ext (Equiv.ext fun a => ?_)
        obtain ⟨x, rfl⟩ := o.surjective a
        simp [Φ, Equiv.permCongr_apply, h]
  let Ψ : {σ : StubPerm k // σ.relabel E = E} →
      {τ : Equiv.Perm (Stub k) // (∀ a, (τ a).1 = a.1) ∧ Fosdick2018.relabel τ E = E} :=
    fun σ => ⟨Equiv.sigmaCongrRight σ.1, fun _ => rfl, σ.2⟩
  have hΨ : Function.Bijective Ψ := by
    constructor
    · intro σ σ' h
      exact Subtype.ext (Equiv.Perm.sigmaCongrRightHom_injective (congrArg Subtype.val h))
    · rintro ⟨τ, h1, h2⟩
      obtain ⟨σ, rfl⟩ := enum_exists_stubPerm h1
      exact ⟨⟨σ, h2⟩, rfl⟩
  have hc : ∀ e : Sym2 V, Fintype.card {t : Bool // t = true → e.IsDiag} =
      if e.IsDiag then 2 else 1 := by
    intro e
    split_ifs with h <;> simp [h, Fintype.card_subtype]
  have hf : ∀ e : Sym2 V, Fintype.card {x : X // x.1 = e} = G.count e := fun e => by
    rw [Fintype.card_congr (Equiv.sigmaSubtype e), Fintype.card_fin]
  rw [Fintype.card_congr ((Equiv.ofBijective Ψ hΨ).trans (Equiv.ofBijective Φ hΦ).symm),
    Fintype.card_prod, DomMulAct.stabilizer_card, Fintype.card_pi, Fintype.prod_sigma]
  simp only [hc, hf, prod_const, card_univ, Fintype.card_fin]
  rw [← prod_mul_distrib, ← prod_filter_mul_prod_filter_not univ Sym2.IsDiag, enum_prod_isDiag]
  congr 1
  · exact prod_congr rfl fun i _ => by simp [weight]
  · exact prod_congr rfl fun e he => by simp [(mem_filter.1 he).2]

/-- The arrangements of the stubs act on the stub-labeled graphs. -/
@[implicit_reducible] def enum_stubPermAction (k : V → ℕ) :
    MulAction (StubPerm k) (LoopyMultigraph (Stub k)) where
  smul σ E := σ.relabel E
  one_smul E := by
    refine (Multiset.map_congr rfl fun e _ => ?_).trans (Multiset.map_id E)
    induction e with | h a b => rfl
  mul_smul σ σ' E := by
    refine Eq.trans ?_ (Multiset.map_map _ _ _).symm
    refine Multiset.map_congr rfl fun e _ => ?_
    induction e with | h a b => rfl

/-- Equation (4) in the natural numbers. The number of the stub-labeled graphs that correspond to
`G`, times the number of the arrangements of the stubs that lead to an identical configuration, is
the number of all the arrangements: they act transitively on these stub-labeled graphs, and the
arrangements that lead to an identical configuration are the stabilizer. -/
theorem enum_numLabelings_mul {G : LoopyMultigraph V} (hG : ∀ i, degree G i = k i) :
    numLabelings k G * ((∏ i, (weight G i i).factorial * 2 ^ weight G i i) *
      ∏ e : Sym2 V with ¬ e.IsDiag, (G.count e).factorial) = ∏ i, (k i).factorial := by
  classical
  obtain ⟨E, hE, hEG⟩ := exists_unlabel hG
  let _ := enum_stubPermAction k
  have horb : ∀ F, F ∈ stubLabeled k {G} ↔ F ∈ MulAction.orbit (StubPerm k) E := by
    intro F
    rw [mem_stubLabeled, mem_singleton]
    constructor
    · rintro ⟨hF, hFG⟩
      exact (unlabel_eq_iff_exists_relabel hE hF).1 (hEG.trans hFG.symm)
    · rintro ⟨σ, rfl⟩
      have hF : ∀ s, degree (σ.relabel E) s = 1 :=
        degree_relabel_eq_one (σ := Equiv.sigmaCongrRight σ) hE
      exact ⟨hF, ((unlabel_eq_iff_exists_relabel hE hF).2 ⟨σ, rfl⟩).symm.trans hEG⟩
  let _ : Fintype (MulAction.orbit (StubPerm k) E) := Fintype.ofFinset _ horb
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (StubPerm k) E
  have hstab : Fintype.card (MulAction.stabilizer (StubPerm k) E) =
      Fintype.card {σ : StubPerm k // σ.relabel E = E} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
  rw [Fintype.card_of_finset' _ horb, hstab, card_relabel_eq_self hE, hEG, Fintype.card_pi] at h
  simp only [Fintype.card_perm, Fintype.card_fin] at h
  exact h

/-- **Equation (4)** (`q_loopy_multi`). The number of stub-labeled graphs that correspond to a loopy
multigraph `G`. The last product is over the pairs `i < j` of different vertices. -/
theorem equation4 {G : LoopyMultigraph V} (hG : G ∈ vertexSpace .loopyMultigraph k) :
    (numLabelings k G : ℝ) = (∏ i, ((k i).factorial : ℝ)) *
      (1 / ∏ i, ((weight G i i).factorial * 2 ^ weight G i i : ℝ)) *
      (1 / ∏ e : Sym2 V with ¬ e.IsDiag, ((G.count e).factorial : ℝ)) := by
  have h := congrArg (Nat.cast (R := ℝ)) (enum_numLabelings_mul (mem_vertexSpace.1 hG).1)
  push_cast at h
  have h1 : (∏ i, ((weight G i i).factorial * 2 ^ weight G i i : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => by positivity
  have h2 : (∏ e : Sym2 V with ¬ e.IsDiag, ((G.count e).factorial : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun e _ => by positivity
  rw [← h]
  field_simp

/-- **Equation (1)** (`q_simple`). A vertex-labeled simple graph corresponds to `∏ k_i!`
stub-labeled graphs. -/
theorem equation1 {G : LoopyMultigraph V} (hG : G ∈ vertexSpace .simple k) :
    numLabelings k G = ∏ i, (k i).factorial := by
  have h := equation4 (vertexSpace_subset _ _ hG)
  obtain ⟨h1, h2⟩ := (allows_simple_iff_weight G).1 (mem_vertexSpace.1 hG).2
  have h3 : ∀ e : Sym2 V, (G.count e).factorial = 1 := fun e => by
    induction e with
    | h i j => exact Nat.factorial_eq_one.2 (h2 i j)
  simp only [h1, h3, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, prod_const_one,
    div_one] at h
  exact_mod_cast h

/-- **Equation (2)** (`q_loopy`). The number of stub-labeled graphs of a loopy graph. -/
theorem equation2 {G : LoopyMultigraph V} (hG : G ∈ vertexSpace .loopy k) :
    (numLabelings k G : ℝ) = (∏ i, ((k i).factorial : ℝ)) *
      (1 / ∏ i, ((weight G i i).factorial * 2 ^ weight G i i : ℝ)) := by
  have h := equation4 (vertexSpace_subset _ _ hG)
  have h1 := Multiset.nodup_iff_count_le_one.1 (allows_loopy.1 (mem_vertexSpace.1 hG).2)
  have h3 : ∀ e : Sym2 V, (G.count e).factorial = 1 := fun e => Nat.factorial_eq_one.2 (h1 e)
  simpa only [h3, Nat.cast_one, prod_const_one, div_one, mul_one] using h

/-- **Equation (3)** (`q_multi`). The number of stub-labeled graphs of a multigraph. -/
theorem equation3 {G : LoopyMultigraph V} (hG : G ∈ vertexSpace .multigraph k) :
    (numLabelings k G : ℝ) = (∏ i, ((k i).factorial : ℝ)) *
      (1 / ∏ e : Sym2 V with ¬ e.IsDiag, ((G.count e).factorial : ℝ)) := by
  have h := equation4 (vertexSpace_subset _ _ hG)
  have h1 : ∀ i, weight G i i = 0 := fun i => Multiset.count_eq_zero_of_notMem fun hi =>
    allows_multigraph.1 (mem_vertexSpace.1 hG).2 _ hi rfl
  simpa only [h1, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, prod_const_one,
    div_one] using h

/-- **Sections 1.2 and 4** (`only_simple`). The number of stub-labeled graphs of `G` is at most
`∏ k_i!`, and equal to it only when `G` is simple. -/
theorem numLabelings_le {G : LoopyMultigraph V} (hG : G ∈ vertexSpace .loopyMultigraph k) :
    0 < numLabelings k G ∧ numLabelings k G ≤ ∏ i, (k i).factorial ∧
      (numLabelings k G = ∏ i, (k i).factorial ↔ G ∈ vertexSpace .simple k) := by
  have h := equation4 hG
  set a : ℝ := ∏ i, ((k i).factorial : ℝ) with ha
  set b : ℝ := ∏ i, ((weight G i i).factorial * 2 ^ weight G i i : ℝ) with hb
  set c : ℝ := ∏ e : Sym2 V with ¬ e.IsDiag, ((G.count e).factorial : ℝ) with hc
  have hcast : ((∏ i, (k i).factorial : ℕ) : ℝ) = a := by push_cast; rfl
  have ha0 : 0 < a := prod_pos fun i _ => by positivity
  have hb1 : ∀ i, (1 : ℝ) ≤ (weight G i i).factorial * 2 ^ weight G i i := fun i => by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (by positivity)
  have hc1 : ∀ e, (1 : ℝ) ≤ (G.count e).factorial := fun e => by
    exact_mod_cast Nat.factorial_pos _
  have hb2 : 1 ≤ b := one_le_prod₀ fun i _ => hb1 i
  have hc2 : 1 ≤ c := one_le_prod₀ fun e _ => hc1 e
  have hmul : (numLabelings k G : ℝ) * (b * c) = a := by rw [h]; field_simp
  have hbc : 1 ≤ b * c := one_le_mul_of_one_le_of_one_le hb2 hc2
  have hq : (0 : ℝ) < numLabelings k G := by rw [h]; positivity
  refine ⟨by exact_mod_cast hq, ?_, fun heq => ?_, equation1⟩
  · rw [← Nat.cast_le (α := ℝ), hcast, ← hmul]
    exact le_mul_of_one_le_right hq.le hbc
  · rw [← Nat.cast_inj (R := ℝ), hcast] at heq
    have h1 : b * c = 1 := by
      rw [heq] at hmul
      exact mul_left_cancel₀ ha0.ne' (hmul.trans (mul_one a).symm)
    have hb3 : b = 1 := by nlinarith
    have hc3 : c = 1 := by nlinarith
    refine mem_vertexSpace.2 ⟨(mem_vertexSpace.1 hG).1, (allows_simple_iff_weight G).2 ?_⟩
    have hb4 : ∏ i, ((weight G i i).factorial * 2 ^ weight G i i) = 1 := by
      rw [← Nat.cast_inj (R := ℝ)]; push_cast; exact hb3
    have hc4 : ∏ e : Sym2 V with ¬ e.IsDiag, (G.count e).factorial = 1 := by
      rw [← Nat.cast_inj (R := ℝ)]; push_cast; exact hc3
    have h0 : ∀ i, weight G i i = 0 := fun i => by
      have h2 : 2 ^ weight G i i ∣ 1 := (dvd_mul_left _ _).trans
        (hb4 ▸ dvd_prod_of_mem (fun i => (weight G i i).factorial * 2 ^ weight G i i) (mem_univ i))
      simpa using Nat.dvd_one.1 h2
    refine ⟨h0, fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij; rw [h0]; exact Nat.zero_le _
    · have he : s(i, j) ∈ ({e | ¬ e.IsDiag} : Finset (Sym2 V)) := by simpa using hij
      exact Nat.factorial_eq_one.1 (Nat.dvd_one.1 (hc4 ▸ dvd_prod_of_mem _ he))

/-- The stub-labeled graphs of a space are counted by the classes of stub-isomorphic graphs. -/
theorem sum_stubLabeled {S : Finset (LoopyMultigraph V)} (f : LoopyMultigraph V → ℝ) :
    ∑ E ∈ stubLabeled k S, f (unlabel E) = ∑ G ∈ S, numLabelings k G * f G := by
  rw [← sum_fiberwise_of_maps_to fun E hE => (mem_stubLabeled.1 hE).2]
  refine sum_congr rfl fun G hG => ?_
  have h : {E ∈ stubLabeled k S | unlabel E = G} = stubLabeled k {G} := by
    ext E
    simp only [mem_filter, mem_stubLabeled, mem_singleton]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hG⟩, h.2⟩⟩
  rw [sum_congr h fun E hE => by rw [mem_singleton.1 (mem_stubLabeled.1 hE).2], sum_const,
    nsmul_eq_mul, numLabelings]

/-- The number of the stub-labeled graphs of a space. -/
theorem enum_card_stubLabeled (S : Finset (LoopyMultigraph V)) :
    #(stubLabeled k S) = ∑ G ∈ S, numLabelings k G := by
  have h := sum_stubLabeled (k := k) (S := S) fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- The number of the stub-labeled graphs of a space whose vertex-labeled graph has a property. -/
theorem enum_card_filter_stubLabeled (S : Finset (LoopyMultigraph V)) (p : LoopyMultigraph V → Prop)
    [DecidablePred p] :
    #{E ∈ stubLabeled k S | p (unlabel E)} = ∑ G ∈ S with p G, numLabelings k G := by
  rw [← enum_card_stubLabeled]
  congr 1
  ext E
  simp only [mem_filter, mem_stubLabeled]
  tauto

/-- The number of the stub-labeled simple graphs. -/
theorem enum_card_stubSpace_simple :
    #(stubSpace .simple k) = (∏ i, (k i).factorial) * #(vertexSpace .simple k) := by
  rw [stubSpace, enum_card_stubLabeled, sum_congr rfl fun G hG => equation1 hG, sum_const,
    smul_eq_mul, mul_comm]

/-- **Sections 1.2 and 4** (`simple_equivalent`). For simple graphs the uniform distributions over
the stub-labeled and over the vertex-labeled space give the same distribution to every function `f`
of the vertex-labeled graph, such as a function of the adjacency matrix. -/
theorem mean_stubSpace_simple (f : LoopyMultigraph V → ℝ) :
    (∑ E ∈ stubSpace .simple k, f (unlabel E)) / #(stubSpace .simple k) =
      (∑ G ∈ vertexSpace .simple k, f G) / #(vertexSpace .simple k) := by
  have h : ((∏ i, (k i).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _)
  rw [enum_card_stubSpace_simple, stubSpace, sum_stubLabeled,
    sum_congr rfl fun G hG => by rw [equation1 hG], ← mul_sum, Nat.cast_mul,
    mul_div_mul_left _ _ h]

/-- **Section 4** (`simple_assign_labels`). Randomly assigning stub labels to a uniform
vertex-labeled simple graph gives a uniform stub-labeled simple graph. -/
theorem simple_assign_labels {E : LoopyMultigraph (Stub k)} (hE : E ∈ stubSpace .simple k) :
    1 / (#(vertexSpace .simple k) : ℝ) * (1 / numLabelings k (unlabel E)) =
      1 / #(stubSpace .simple k) := by
  rw [equation1 (mem_stubLabeled.1 hE).2, enum_card_stubSpace_simple, Nat.cast_mul,
    one_div_mul_one_div, mul_comm]

/-- **Section 4** (`reweighting`). The reweighting that converts a uniform sample of one space to a
uniform sample of the other: the mean of `f` over the vertex-labeled graphs is the mean over the
stub-labeled graphs with the weights `1 / q(G)`. -/
theorem reweighting {S : Finset (LoopyMultigraph V)} (hS : S ⊆ vertexSpace .loopyMultigraph k)
    (f : LoopyMultigraph V → ℝ) :
    (∑ G ∈ S, f G) / #S =
      (∑ E ∈ stubLabeled k S, 1 / (numLabelings k (unlabel E) : ℝ) * f (unlabel E)) /
        ∑ E ∈ stubLabeled k S, 1 / (numLabelings k (unlabel E) : ℝ) := by
  have h : ∀ G ∈ S, (numLabelings k G : ℝ) ≠ 0 := fun G hG =>
    Nat.cast_ne_zero.2 (numLabelings_le (hS hG)).1.ne'
  have h1 : ∑ G ∈ S, (numLabelings k G : ℝ) * (1 / numLabelings k G * f G) = ∑ G ∈ S, f G :=
    sum_congr rfl fun G hG => by rw [← mul_assoc, mul_one_div_cancel (h G hG), one_mul]
  have h2 : ∑ G ∈ S, (numLabelings k G : ℝ) * (1 / numLabelings k G) = #S := by
    rw [sum_congr rfl fun G hG => mul_one_div_cancel (h G hG), sum_const, nsmul_eq_mul, mul_one]
  rw [sum_stubLabeled fun G => 1 / (numLabelings k G : ℝ) * f G,
    sum_stubLabeled fun G => 1 / (numLabelings k G : ℝ), h1, h2]

/-- **Section 1.2** (`more_common`). Graphs with self-loops or multiedges are more common among the
vertex-labeled than among the stub-labeled graphs with a degree sequence `k`: their proportion is at
least as large, and larger when the degree sequence has both simple graphs and others. -/
theorem nonsimple_more_common (hk : (vertexSpace .loopyMultigraph k).Nonempty) :
    (#{E ∈ stubSpace .loopyMultigraph k | ¬ Kind.simple.Allows (unlabel E)} : ℝ) /
        #(stubSpace .loopyMultigraph k) ≤
      (#{G ∈ vertexSpace .loopyMultigraph k | ¬ Kind.simple.Allows G} : ℝ) /
        #(vertexSpace .loopyMultigraph k) ∧
    ((vertexSpace .simple k).Nonempty → vertexSpace .simple k ≠ vertexSpace .loopyMultigraph k →
      (#{E ∈ stubSpace .loopyMultigraph k | ¬ Kind.simple.Allows (unlabel E)} : ℝ) /
          #(stubSpace .loopyMultigraph k) <
        (#{G ∈ vertexSpace .loopyMultigraph k | ¬ Kind.simple.Allows G} : ℝ) /
          #(vertexSpace .loopyMultigraph k)) := by
  set L := vertexSpace .loopyMultigraph k with hL
  set P := ∏ i, (k i).factorial with hP
  have hS : vertexSpace .simple k = {G ∈ L | Kind.simple.Allows G} := by
    ext G; simp [hL]
  have hcard : #L = #{G ∈ L | ¬ Kind.simple.Allows G} + #(vertexSpace .simple k) := by
    rw [hS, add_comm, card_filter_add_card_filter_not]
  set N := {G ∈ L | ¬ Kind.simple.Allows G} with hN
  set a := #(vertexSpace .simple k) with ha
  have hstub : #(stubSpace .loopyMultigraph k) = ∑ G ∈ N, numLabelings k G + P * a := by
    rw [stubSpace, enum_card_stubLabeled, ← hL,
      ← sum_filter_not_add_sum_filter L Kind.simple.Allows, ← hS,
      sum_congr (s₁ := vertexSpace .simple k) rfl fun G hG => equation1 hG, sum_const,
      smul_eq_mul, mul_comm P]
  have hnon : #{E ∈ stubSpace .loopyMultigraph k | ¬ Kind.simple.Allows (unlabel E)} =
      ∑ G ∈ N, numLabelings k G := 
    enum_card_filter_stubLabeled (k := k) L fun G => ¬ Kind.simple.Allows G
  rw [hstub, hnon, hcard]
  set Q := ∑ G ∈ N, numLabelings k G with hQ
  have hNL : ∀ G ∈ N, G ∈ L ∧ G ∉ vertexSpace .simple k := fun G hG => by
    rw [hS, mem_filter, not_and]
    exact ⟨(mem_filter.1 hG).1, fun _ => (mem_filter.1 hG).2⟩
  have hP0 : 0 < P := prod_pos fun i _ => Nat.factorial_pos _
  have hQN : #N ≤ Q := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun G hG => (numLabelings_le (hNL G hG).1).1
  have hQP : Q ≤ P * #N := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun G hG => (numLabelings_le (hNL G hG).1).2.1
  have hpos : 0 < #N + a := hcard ▸ card_pos.2 hk
  have hpos' : 0 < Q + P * a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · omega
    · have := Nat.mul_pos hP0 h; omega
  have h1 : (0 : ℝ) < ((#N + a : ℕ) : ℝ) := Nat.cast_pos.2 hpos
  have h2 : (0 : ℝ) < ((Q + P * a : ℕ) : ℝ) := Nat.cast_pos.2 hpos'
  refine ⟨?_, fun h3 h4 => ?_⟩
  · rw [div_le_div_iff₀ h2 h1]
    norm_cast
    nlinarith [Nat.mul_le_mul_right a hQP]
  · rw [div_lt_div_iff₀ h2 h1]
    norm_cast
    have hN0 : N.Nonempty := by
      rw [← ne_empty_iff_nonempty]
      intro h5
      refine h4 (hS.trans (filter_true_of_mem fun G hG => ?_))
      by_contra h6
      exact notMem_empty G (h5 ▸ mem_filter.2 ⟨hG, h6⟩)
    have hlt : Q < P * #N := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_lt_sum_of_nonempty hN0 fun G hG => ?_
      obtain ⟨-, h5, h6⟩ := numLabelings_le (hNL G hG).1
      exact lt_of_le_of_ne h5 fun h7 => (hNL G hG).2 (h6.1 h7)
    nlinarith [Nat.mul_lt_mul_of_pos_right hlt (card_pos.2 h3)]

/-! ### Small degree sequences -/

/-- The value of `q(G)` by equation (4), as a quotient of natural numbers. -/
def enum_labelingsQuotient (k : V → ℕ) (G : LoopyMultigraph V) : ℕ :=
  (∏ i, (k i).factorial) / ((∏ i, (weight G i i).factorial * 2 ^ weight G i i) *
    ∏ e : Sym2 V with ¬ e.IsDiag, (G.count e).factorial)

theorem enum_numLabelings_eq_quotient {G : LoopyMultigraph V} (hG : ∀ i, degree G i = k i) :
    numLabelings k G = enum_labelingsQuotient k G := by
  refine Nat.eq_div_of_mul_eq_left (Nat.pos_iff_ne_zero.1 (Nat.mul_pos ?_ ?_))
    (enum_numLabelings_mul hG)
  · exact prod_pos fun i _ => Nat.mul_pos (Nat.factorial_pos _) (by positivity)
  · exact prod_pos fun e _ => Nat.factorial_pos _

/-- The number of the stub-labeled graphs whose vertex-labeled graph has a property, as a sum over
the list of the vertex-labeled graphs. -/
theorem enum_card_filter_stubSpace_eq_sum {n : ℕ} (k : Fin n → ℕ)
    (p : LoopyMultigraph (Fin n) → Prop) [DecidablePred p] :
    #{E ∈ stubSpace .loopyMultigraph k | p (unlabel E)} =
      ∑ G ∈ listGraphs (numEdges k) k with p G, enum_labelingsQuotient k G := by
  rw [stubSpace, enum_card_filter_stubLabeled, vertexSpace_loopyMultigraph_eq]
  exact sum_congr rfl fun G hG =>
    enum_numLabelings_eq_quotient (mem_listGraphs.1 (mem_filter.1 hG).1).1

theorem enum_card_stubSpace_eq_sum {n : ℕ} (k : Fin n → ℕ) :
    #(stubSpace .loopyMultigraph k) =
      ∑ G ∈ listGraphs (numEdges k) k, enum_labelingsQuotient k G := by
  rw [stubSpace, enum_card_stubLabeled, vertexSpace_loopyMultigraph_eq]
  exact sum_congr rfl fun G hG => enum_numLabelings_eq_quotient (mem_listGraphs.1 hG).1

/-- **Section 1.2** (`loops_not_more_common`). Self-loops alone can be less common among the
vertex-labeled graphs: with the degree sequence `{3,3}` one graph in two has a self-loop, and `9` in
`15` stub-labeled graphs. The paper says that "self-loops and multiedges are always more common in
vertex-labeled graphs". -/
theorem loops_less_common :
    (#{G ∈ vertexSpace .loopyMultigraph ![3, 3] | ∃ i, 0 < weight G i i} : ℝ) /
        #(vertexSpace .loopyMultigraph ![3, 3]) = 1 / 2 ∧
      (#{E ∈ stubSpace .loopyMultigraph ![3, 3] | ∃ i, 0 < weight (unlabel E) i i} : ℝ) /
        #(stubSpace .loopyMultigraph ![3, 3]) = 3 / 5 := by
  rw [enum_card_filter_stubSpace_eq_sum _ fun G => ∃ i, 0 < weight G i i,
    enum_card_stubSpace_eq_sum, vertexSpace_loopyMultigraph_eq]
  have h1 : #{G ∈ listGraphs (numEdges ![3, 3]) ![3, 3] | ∃ i, 0 < weight G i i} = 1 := by
    decide +kernel
  have h2 : #(listGraphs (numEdges ![3, 3]) ![3, 3]) = 2 := by decide +kernel
  have h3 : ∑ G ∈ listGraphs (numEdges ![3, 3]) ![3, 3] with ∃ i, 0 < weight G i i,
      enum_labelingsQuotient ![3, 3] G = 9 := by decide +kernel
  have h4 : ∑ G ∈ listGraphs (numEdges ![3, 3]) ![3, 3], enum_labelingsQuotient ![3, 3] G = 15 := by
    decide +kernel
  rw [h1, h2, h3, h4]
  norm_num

/-- **Section 1.2** (`multiedges_not_more_common`). Multiedges alone can be less common among the
vertex-labeled graphs: with the degree sequence `{2,2}` one graph in two has a multiedge, and two
stub-labeled graphs in three. -/
theorem multiedges_less_common :
    (#{G ∈ vertexSpace .loopyMultigraph ![2, 2] | ¬ G.Nodup} : ℝ) /
        #(vertexSpace .loopyMultigraph ![2, 2]) = 1 / 2 ∧
      (#{E ∈ stubSpace .loopyMultigraph ![2, 2] | ¬ (unlabel E).Nodup} : ℝ) /
        #(stubSpace .loopyMultigraph ![2, 2]) = 2 / 3 := by
  rw [enum_card_filter_stubSpace_eq_sum _ fun G => ¬ G.Nodup, enum_card_stubSpace_eq_sum,
    vertexSpace_loopyMultigraph_eq]
  have h1 : #{G ∈ listGraphs (numEdges ![2, 2]) ![2, 2] | ¬ G.Nodup} = 1 := by decide +kernel
  have h2 : #(listGraphs (numEdges ![2, 2]) ![2, 2]) = 2 := by decide +kernel
  have h3 : ∑ G ∈ listGraphs (numEdges ![2, 2]) ![2, 2] with ¬ G.Nodup,
      enum_labelingsQuotient ![2, 2] G = 2 := by decide +kernel
  have h4 : ∑ G ∈ listGraphs (numEdges ![2, 2]) ![2, 2], enum_labelingsQuotient ![2, 2] G = 3 := by
    decide +kernel
  rw [h1, h2, h3, h4]
  norm_num

/-- **Section 4** (`only_simple_spaces`). For a given degree sequence a space of graphs that are not
simple can also have the same number of stub-labeled graphs for each of its graphs: the multigraphs
with the degree sequence `{4,2,2,2}` are not simple, and each corresponds to `96` stub-labeled
graphs. The paper says that the relative sizes of the classes are the same in the two spaces "only
for simple graphs", which holds for the kinds of graphs and not for each degree sequence. -/
theorem numLabelings_constant_not_simple :
    (vertexSpace .multigraph ![4, 2, 2, 2]).Nontrivial ∧
      ∀ G ∈ vertexSpace .multigraph ![4, 2, 2, 2],
        ¬ Kind.simple.Allows G ∧ numLabelings ![4, 2, 2, 2] G = 96 := by
  have h1 : 1 < #{G ∈ listGraphs (numEdges ![4, 2, 2, 2]) ![4, 2, 2, 2] |
      Kind.multigraph.Allows G} := by decide +kernel
  have h2 : ∀ G ∈ {G ∈ listGraphs (numEdges ![4, 2, 2, 2]) ![4, 2, 2, 2] |
      Kind.multigraph.Allows G}, ¬ Kind.simple.Allows G ∧
        enum_labelingsQuotient ![4, 2, 2, 2] G = 96 := by decide +kernel
  refine ⟨?_, fun G hG => ?_⟩
  · rw [vertexSpace_eq_filter]
    exact one_lt_card_iff_nontrivial.1 h1
  · rw [enum_numLabelings_eq_quotient (mem_vertexSpace.1 hG).1]
    exact h2 G (vertexSpace_eq_filter .multigraph ![4, 2, 2, 2] ▸ hG)

/-- **Section 4** (`conversion_enormous`). The conversion factors can be enormous: whatever the
bound `B`, for some `m` the space with the degree sequence `{m,m}` has two graphs such that one of
them corresponds to at least `B` times as many stub-labeled graphs as the other. -/
theorem conversion_unbounded (B : ℕ) :
    ∃ m : ℕ, ∃ G ∈ vertexSpace .loopyMultigraph ![m, m], ∃ H ∈ vertexSpace .loopyMultigraph ![m, m],
      B * numLabelings ![m, m] G ≤ numLabelings ![m, m] H := by
  set n := 4 * B with hn
  set G : LoopyMultigraph (Fin 2) := Multiset.replicate (n + 2) s(0, 1) with hG
  set H : LoopyMultigraph (Fin 2) := Multiset.replicate n s(0, 1) + {s(0, 0), s(1, 1)} with hH
  have hdeg : ∀ (a : ℕ) (i : Fin 2),
      degree (Multiset.replicate a s(0, 1) : LoopyMultigraph (Fin 2)) i = a := fun a i => by
    rw [degree, Multiset.map_replicate, Multiset.sum_replicate, count_toMultiset_mk]
    fin_cases i <;> simp
  have hGd : ∀ i, degree G i = ![n + 2, n + 2] i := fun i => by
    rw [hG, hdeg]; fin_cases i <;> rfl
  have hHd : ∀ i, degree H i = ![n + 2, n + 2] i := fun i => by
    rw [hH, degree_add, hdeg, degree_pair, count_toMultiset_mk, count_toMultiset_mk]
    fin_cases i <;> simp
  have hd : ({e | ¬ e.IsDiag} : Finset (Sym2 (Fin 2))) = {s(0, 1)} := by decide
  have h1 := enum_numLabelings_mul hGd
  have h2 := enum_numLabelings_mul hHd
  have hG0 : ∀ i, weight G i i = 0 := fun i => by
    rw [weight, hG, Multiset.count_replicate]; fin_cases i <;> simp
  have hG1 : G.count s(0, 1) = n + 2 := by rw [hG, Multiset.count_replicate_self]
  have hH0 : ∀ i, weight H i i = 1 := fun i => by
    rw [weight, hH, Multiset.count_add, Multiset.count_replicate]; fin_cases i <;> simp
  have hH1 : H.count s(0, 1) = n := by
    rw [hH, Multiset.count_add, Multiset.count_replicate_self]
    simp only [Nat.add_eq_left]
    decide
  simp only [hG0, hH0, hd, prod_singleton, hG1, hH1, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Nat.factorial_zero, Nat.factorial_one, pow_zero, pow_one, mul_one,
    one_mul] at h1 h2
  have h3 : (n + 2).factorial = (n + 2) * ((n + 1) * n.factorial) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
  have h4 := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h1
  refine ⟨n + 2, G, mem_vertexSpace.2 ⟨hGd, allows_loopyMultigraph _⟩, H,
    mem_vertexSpace.2 ⟨hHd, allows_loopyMultigraph _⟩, ?_⟩
  rw [h4]
  refine Nat.le_of_mul_le_mul_right (c := 2 * 2 * n.factorial) ?_ (by positivity)
  rw [h2, show B * (n + 2).factorial * (2 * 2 * n.factorial) =
    (n + 2).factorial * (n * n.factorial) by rw [hn]; ring]
  refine Nat.mul_le_mul_left _ ?_
  rw [h3, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)

end Fosdick2018
