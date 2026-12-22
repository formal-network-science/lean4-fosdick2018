module

public import Fosdick2018.Graph.SimpleGraph
public import Mathlib.GroupTheory.Perm.DomMulAct

/-! # Section 4: unlabeled simple graphs -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V]

omit [DecidableEq V] [Fintype V] in
/-- The permutations of the vertices act on the vertex-labeled simple graphs, and the stabilizer of
`G` is `Aut(G)`. For a group `Q` of permutations that contains the automorphisms of `G`, the number
of the graphs that `Q` makes of `G`, times `|Aut(G)|`, is `|Q|`. -/
theorem enum_card_orbit_mul_card_aut (G : SimpleGraph V) (Q : Subgroup (Equiv.Perm V))
    (hQ : ∀ e : G ≃g G, e.toEquiv ∈ Q) :
    Nat.card {H : SimpleGraph V // ∃ e : G ≃g H, e.toEquiv ∈ Q} * Nat.card (G ≃g G) =
      Nat.card Q := by
  let _ : MulAction Q (SimpleGraph V) :=
    { smul := fun σ H => H.comap (σ⁻¹ : Q).1
      one_smul := fun H => by ext a b; rfl
      mul_smul := fun σ τ H => by
        ext a b
        change H.Adj (((σ * τ)⁻¹ : Q).1 a) (((σ * τ)⁻¹ : Q).1 b) ↔ _
        rw [mul_inv_rev]; rfl }
  have hadj : ∀ (σ : Q) (H : SimpleGraph V) a b,
      (σ • H).Adj a b ↔ H.Adj ((σ⁻¹ : Q).1 a) ((σ⁻¹ : Q).1 b) := fun _ _ _ _ => Iff.rfl
  rw [← Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup Q G), Nat.card_prod]
  congr 1
  · refine Nat.card_congr (Equiv.subtypeEquivRight fun H => ⟨?_, ?_⟩)
    · rintro ⟨e, he⟩
      refine ⟨⟨e.toEquiv, he⟩, ?_⟩
      ext a b
      exact e.symm.map_adj_iff
    · rintro ⟨σ, rfl⟩
      exact ⟨⟨σ.1, by simp [hadj]⟩, σ.2⟩
  · refine Nat.card_congr ⟨fun e => ⟨⟨e.toEquiv, hQ e⟩, ?_⟩, fun σ => ⟨σ.1.1, ?_⟩, ?_, ?_⟩
    · rw [MulAction.mem_stabilizer_iff]
      ext a b
      exact e.symm.map_adj_iff
    · intro a b
      have h := hadj σ.1 G (σ.1.1 a) (σ.1.1 b)
      rw [MulAction.mem_stabilizer_iff.1 σ.2] at h
      simpa using h
    · intro e; rfl
    · intro σ; rfl

omit [DecidableEq V] in
theorem enum_card_aut_ne_zero (G : SimpleGraph V) : (Nat.card (G ≃g G) : ℚ) ≠ 0 := by
  have : Finite (G ≃g G) := Finite.of_injective _ RelIso.toEquiv_injective
  exact Nat.cast_ne_zero.2 Nat.card_pos.ne'

omit [DecidableEq V] in
/-- **Section 4** (`p_simple`). The number of vertex-labeled simple graphs that correspond to an
unlabeled graph `G` on `n` vertices is `n! / |Aut(G)|`. This is the number of distinguishable vertex
labelings of `G`, a description that the paper gives of `|Aut(G)|`. -/
theorem card_iso (G : SimpleGraph V) :
    (Nat.card {H : SimpleGraph V // Nonempty (G ≃g H)} : ℚ) =
      (Fintype.card V).factorial / Nat.card (G ≃g G) := by
  have h := enum_card_orbit_mul_card_aut G ⊤ fun _ => Subgroup.mem_top _
  rw [Subgroup.card_top, Nat.card_perm, Nat.card_eq_fintype_card (α := V)] at h
  rw [eq_div_iff (enum_card_aut_ne_zero G), ← h, Nat.cast_mul]
  congr 2
  exact Nat.card_congr (Equiv.subtypeEquivRight fun H =>
    ⟨fun ⟨e⟩ => ⟨e, Subgroup.mem_top _⟩, fun ⟨e, _⟩ => ⟨e⟩⟩)

/-- **Section 4** (`p_simple_degrees`). In the space of the simple graphs with the degree sequence
of `G`, the number of those that correspond to the unlabeled graph `G` is `∏_d n_d! / |Aut(G)|`, for
`n_d` the number of vertices of degree `d`. -/
theorem card_iso_degrees (G : SimpleGraph V) :
    (Nat.card {H : SimpleGraph V //
        Nonempty (G ≃g H) ∧ ∀ i, Nat.card (H.neighborSet i) = Nat.card (G.neighborSet i)} : ℚ) =
      (∏ d ∈ range (Fintype.card V), (#{i | Nat.card (G.neighborSet i) = d}).factorial) /
        Nat.card (G ≃g G) := by
  classical
  set d : V → ℕ := fun i => Nat.card (G.neighborSet i) with hd
  have hiso : ∀ {H : SimpleGraph V} (e : G ≃g H) i, Nat.card (H.neighborSet (e i)) = d i :=
    fun e i => (Nat.card_congr (e.mapNeighborSet i)).symm
  let Q : Subgroup (Equiv.Perm V) :=
    { carrier := {σ | d ∘ σ = d}
      one_mem' := rfl
      mul_mem' := fun {σ τ} (hσ : d ∘ σ = d) (hτ : d ∘ τ = d) => by
        change (d ∘ σ) ∘ τ = d
        rw [hσ, hτ]
      inv_mem' := fun {σ} (hσ : d ∘ σ = d) => by
        change d ∘ σ.symm = d
        conv_lhs => rw [← hσ]
        ext i; simp }
  have h := enum_card_orbit_mul_card_aut G Q fun e => funext fun i => hiso e i
  have hQ : Nat.card Q = ∏ m ∈ range (Fintype.card V), (#{i | d i = m}).factorial := by
    rw [show Nat.card Q = Nat.card {σ : Equiv.Perm V // d ∘ σ = d} from rfl,
      Nat.card_eq_fintype_card, DomMulAct.stabilizer_card']
    simp only [Fintype.card_subtype]
    refine prod_subset (fun m hm => ?_) fun m _ hm => ?_
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hm
      rw [mem_range, hd]
      simp only [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
      exact G.degree_lt_card_verts i
    · rw [filter_false_of_mem fun i _ hi => hm (mem_image.2 ⟨i, mem_univ i, hi⟩)]
      rfl
  rw [eq_div_iff (enum_card_aut_ne_zero G), ← hQ, ← h, Nat.cast_mul]
  congr 2
  refine Nat.card_congr (Equiv.subtypeEquivRight fun H => ⟨?_, ?_⟩)
  · rintro ⟨⟨e⟩, hH⟩
    exact ⟨e, funext fun i => (hH (e i)).symm.trans (hiso e i)⟩
  · rintro ⟨e, he⟩
    refine ⟨⟨e⟩, fun i => ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    exact (hiso e j).trans (congrFun he j).symm

end Fosdick2018
