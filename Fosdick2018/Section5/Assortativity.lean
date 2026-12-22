module

public import Fosdick2018.Graph.Enumerate
public import Fosdick2018.Graph.Stubs
public import Fosdick2018.Section1.StubMatching

/-! # Sections 5.1 and 5.2: assortativity -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-- The ordered pairs of the stubs that a stub-labeled graph connects: each edge gives two. -/
def stubPairs (E : LoopyMultigraph (Stub k)) : Finset (Stub k × Stub k) :=
  {p | s(p.1, p.2) ∈ E}

theorem mat_mem_stubPairs {E : LoopyMultigraph (Stub k)} {p : Stub k × Stub k} :
    p ∈ stubPairs E ↔ s(p.1, p.2) ∈ E := by simp [stubPairs]

/-- The connected pairs project on the first side to all the stubs, once each. -/
theorem mat_sum_stubPairs_fst {E : LoopyMultigraph (Stub k)} (hE : E ∈ stubSpace .loopyMultigraph k)
    (f : Stub k → ℝ) : ∑ p ∈ stubPairs E, f p.1 = ∑ s, f s := by
  have hm : E ∈ matchings univ := by rwa [← coe_stubSpace_loopyMultigraph, mem_coe]
  refine sum_nbij Prod.fst (fun _ _ => mem_univ _) (fun p hp q hq h => ?_) (fun a _ => ?_)
    fun _ _ => rfl
  · have hp' := mat_mem_stubPairs.1 (mem_coe.1 hp)
    have hq' := mat_mem_stubPairs.1 (mem_coe.1 hq)
    rw [← h] at hq'
    exact Prod.ext h (eq_of_mem_matchings hm hp' hq')
  · obtain ⟨b, hb⟩ := exists_mem_of_degree_pos (G := E) (i := a)
      (by rw [(mem_stubSpace.1 hE).1]; exact Nat.one_pos)
    exact ⟨(a, b), mem_coe.2 (mat_mem_stubPairs.2 hb), rfl⟩

/-- The connected pairs project on the second side to all the stubs, once each. -/
theorem mat_sum_stubPairs_snd {E : LoopyMultigraph (Stub k)} (hE : E ∈ stubSpace .loopyMultigraph k)
    (f : Stub k → ℝ) : ∑ p ∈ stubPairs E, f p.2 = ∑ s, f s := by
  rw [← mat_sum_stubPairs_fst hE]
  refine sum_nbij' Prod.swap Prod.swap (fun p hp => ?_) (fun p hp => ?_) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl <;>
  · rw [mat_mem_stubPairs] at hp ⊢
    exact Sym2.eq_swap ▸ hp

theorem mat_card_stubPairs {E : LoopyMultigraph (Stub k)} (hE : E ∈ stubSpace .loopyMultigraph k) :
    #(stubPairs E) = 2 * numEdges k := by
  have h := mat_sum_stubPairs_fst hE fun _ => 1
  rw [sum_const, sum_const, card_univ_stub, nsmul_one, nsmul_one] at h
  rw [numEdges, Nat.mul_div_cancel' (stubSpace_nonempty_iff.1 ⟨E, hE⟩).two_dvd]
  exact_mod_cast h

/-- The sum over the edges is half the sum over the connected pairs. -/
theorem mat_two_mul_sum_edges {E : LoopyMultigraph (Stub k)} (hE : E ∈ stubSpace .loopyMultigraph k)
    (x : V → ℝ) : 2 * ((unlabel E).map fun e => (e.toMultiset.map x).prod).sum =
      ∑ p ∈ stubPairs E, x p.1.1 * x p.2.1 := by
  have hm : E ∈ matchings univ := by rwa [← coe_stubSpace_loopyMultigraph, mem_coe]
  have h1 : ((unlabel E).map fun e => (e.toMultiset.map x).prod).sum =
      ∑ e ∈ E.toFinset, ((e.map Sigma.fst).toMultiset.map x).prod := by
    rw [unlabel, Multiset.map_map, Finset.sum, Multiset.toFinset_val,
      (nodup_of_mem_matchings hm).dedup]
    rfl
  rw [h1, mul_sum, ← sum_fiberwise_of_maps_to (s := stubPairs E) (t := E.toFinset)
    (g := fun p => s(p.1, p.2)) fun p hp => Multiset.mem_toFinset.2 (mat_mem_stubPairs.1 hp)]
  refine sum_congr rfl fun e he => ?_
  rw [Multiset.mem_toFinset] at he
  induction e with
  | h a b =>
    have hab := (ends_of_mem_matchings hm he).1
    have h2 : {p ∈ stubPairs E | s(p.1, p.2) = s(a, b)} = {(a, b), (b, a)} := by
      ext ⟨c, d⟩
      simp only [mem_filter, mat_mem_stubPairs, mem_insert, mem_singleton, Prod.mk.injEq,
        Sym2.eq_iff]
      constructor
      · exact fun h => h.2
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨he, .inl ⟨rfl, rfl⟩⟩
        · exact ⟨Sym2.eq_swap ▸ he, .inr ⟨rfl, rfl⟩⟩
    rw [h2, sum_pair fun h => hab (Prod.mk.inj h).1]
    have h3 : (((s(a, b) : Sym2 (Stub k)).map Sigma.fst).toMultiset.map x).prod =
        x a.1 * x b.1 := by
      change (Multiset.map x {a.1, b.1}).prod = _
      simp
    rw [h3]
    ring

theorem mat_sum_degree_cast {E : LoopyMultigraph (Stub k)} (hE : E ∈ stubSpace .loopyMultigraph k) :
    ∑ i, (k i : ℝ) = 2 * numEdges k := by
  have h : ∑ i, k i = 2 * numEdges k := by
    rw [numEdges, Nat.mul_div_cancel' (stubSpace_nonempty_iff.1 ⟨E, hE⟩).two_dvd]
  exact_mod_cast h

omit [DecidableEq V] in
theorem mat_stubVariance_nonneg (k : V → ℕ) (x : V → ℝ) : 0 ≤ stubVariance k x :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => Nat.cast_nonneg _)

/-- **Equation (5)** (`r_deg`). The formula gives the Pearson correlation between the traits at the
two ends of an edge: the covariance over the pairs of connected stubs, divided by the variance,
which is the same at both ends. -/
theorem assortativity_eq_pearson {E : LoopyMultigraph (Stub k)}
    (hE : E ∈ stubSpace .loopyMultigraph k) (x : V → ℝ) :
    assortativity k x (unlabel E) =
      ((∑ p ∈ stubPairs E, (x p.1.1 - stubMean k x) * (x p.2.1 - stubMean k x)) /
        #(stubPairs E)) /
      (Real.sqrt ((∑ p ∈ stubPairs E, (x p.1.1 - stubMean k x) ^ 2) / #(stubPairs E)) *
        Real.sqrt ((∑ p ∈ stubPairs E, (x p.2.1 - stubMean k x) ^ 2) / #(stubPairs E))) := by
  have hN := mat_sum_degree_cast hE
  have hv : (∑ s : Stub k, (x s.1 - stubMean k x) ^ 2) / #(stubPairs E) = stubVariance k x := by
    rw [stubVariance, mat_card_stubPairs hE]
    conv_rhs => rw [stubMean, hN]
    push_cast
    rfl
  rw [mat_sum_stubPairs_fst hE fun s => (x s.1 - stubMean k x) ^ 2,
    mat_sum_stubPairs_snd hE fun s => (x s.1 - stubMean k x) ^ 2, hv,
    Real.mul_self_sqrt (mat_stubVariance_nonneg k x), assortativity]
  congr 1
  rcases (numEdges k).eq_zero_or_pos with h0 | h0
  · have h1 : stubPairs E = ∅ := card_eq_zero.1 (by rw [mat_card_stubPairs hE, h0])
    simp [h1, h0, stubMean, hN]
  · have h0' : (numEdges k : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    have h1 : ∑ s : Stub k, x s.1 = 2 * numEdges k * stubMean k x := by
      rw [stubMean, hN]; field_simp
    have h2 : ∑ p ∈ stubPairs E, (x p.1.1 - stubMean k x) * (x p.2.1 - stubMean k x) =
        2 * ((unlabel E).map fun e => (e.toMultiset.map x).prod).sum -
          2 * numEdges k * stubMean k x ^ 2 := by
      have h3 : ∀ p : Stub k × Stub k, (x p.1.1 - stubMean k x) * (x p.2.1 - stubMean k x) =
          x p.1.1 * x p.2.1 - stubMean k x * x p.1.1 - stubMean k x * x p.2.1 +
            stubMean k x ^ 2 := fun p => by ring
      simp only [h3, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      rw [mat_sum_stubPairs_fst hE fun s => x s.1, mat_sum_stubPairs_snd hE fun s => x s.1, h1,
        mat_two_mul_sum_edges hE, sum_const, mat_card_stubPairs hE, nsmul_eq_mul]
      push_cast
      ring
    rw [h2, mat_card_stubPairs hE]
    push_cast
    field_simp

/-- **Section 5.1** (`r_range`). The assortativity is between `-1` and `1`. -/
theorem abs_assortativity_le {G : LoopyMultigraph V} (hG : G ∈ vertexSpace .loopyMultigraph k)
    (x : V → ℝ) : |assortativity k x G| ≤ 1 := by
  obtain ⟨E, hE, rfl⟩ := exists_unlabel (mem_vertexSpace.1 hG).1
  rw [assortativity_eq_pearson (mem_stubSpace.2 ⟨hE, allows_loopyMultigraph _⟩), abs_div,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine div_le_one_of_le₀ ?_ (by positivity)
  rw [← Real.sqrt_mul (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))]
  refine Real.abs_le_sqrt ?_
  rw [div_pow, div_mul_div_comm, ← sq]
  gcongr
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- **Section 5.1** (`clique_edges`). A publication with `c` authors induces a `c`-clique, with
`c (c - 1) / 2` edges. -/
theorem card_clique (c : ℕ) : #{e : Sym2 (Fin c) | ¬ e.IsDiag} = c * (c - 1) / 2 := by
  rw [← Fintype.card_subtype, Sym2.card_subtype_not_diag, Fintype.card_fin, Nat.choose_two_right]

/-- The sum over the ordered pairs of different stubs. -/
theorem mat_sum_ne_mul (y : Stub k → ℝ) :
    ∑ p : Stub k × Stub k with p.1 ≠ p.2, y p.1 * y p.2 = (∑ s, y s) ^ 2 - ∑ s, y s ^ 2 := by
  have h1 : ∑ p : Stub k × Stub k, y p.1 * y p.2 = (∑ s, y s) ^ 2 := by
    rw [sq, sum_mul_sum, Fintype.sum_prod_type]
  have h2 : ∑ p : Stub k × Stub k with p.1 = p.2, y p.1 * y p.2 = ∑ s, y s ^ 2 := by
    rw [sum_filter, Fintype.sum_prod_type]
    simp [sq]
  rw [← h1, ← h2, ← sum_filter_add_sum_filter_not univ fun p : Stub k × Stub k => p.1 = p.2]
  ring

/-- The sum over the stub-labeled graphs of the sums over their edges: each pair of different stubs
is connected in one graph in `2M - 1`. -/
theorem mat_sum_two_mul_sum_edges (heven : Even (∑ i, k i)) (hM : 0 < numEdges k) (x : V → ℝ) :
    ∑ E ∈ stubSpace .loopyMultigraph k,
        2 * ((unlabel E).map fun e => (e.toMultiset.map x).prod).sum =
      #(stubSpace .loopyMultigraph k) / (2 * numEdges k - 1) *
        ((∑ s : Stub k, x s.1) ^ 2 - ∑ s : Stub k, x s.1 ^ 2) := by
  have hN : ∑ i, k i = 2 * numEdges k := by
    rw [numEdges, Nat.mul_div_cancel' heven.two_dvd]
  have h1 : (0 : ℝ) < 2 * numEdges k - 1 := by
    have : (1 : ℝ) ≤ numEdges k := by exact_mod_cast hM
    linarith
  have c1 : ((2 * numEdges k - 1 : ℕ) : ℝ) = 2 * numEdges k - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hf : ∀ E ∈ stubSpace .loopyMultigraph k,
      stubPairs E = {p ∈ ({p | p.1 ≠ p.2} : Finset (Stub k × Stub k)) | s(p.1, p.2) ∈ E} := by
    intro E hE
    have hm : E ∈ matchings univ := by rwa [← coe_stubSpace_loopyMultigraph, mem_coe]
    ext p
    simp only [mat_mem_stubPairs, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨(ends_of_mem_matchings hm h).1, h⟩, fun h => h.2⟩
  rw [← mat_sum_ne_mul, mul_sum, sum_congr rfl fun E hE => (mat_two_mul_sum_edges hE x).trans
    (by rw [hf E hE, sum_filter]), sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 1
  rw [eq_div_iff h1.ne', ← c1, ← hN]
  exact_mod_cast card_stubSpace_mem (mem_filter.1 hp).2

/-- **Section 5.2** (`r_zero`). Zero is not the expected value of the assortativity for edges placed
at random: it is `-1 / (2M - 1)` over the stub-labeled loopy multigraphs, for every trait that is
not constant on the stubs. -/
theorem mean_assortativity (heven : Even (∑ i, k i)) (hM : 0 < numEdges k) {x : V → ℝ}
    (hx : stubVariance k x ≠ 0) :
    (∑ E ∈ stubSpace .loopyMultigraph k, assortativity k x (unlabel E)) /
        #(stubSpace .loopyMultigraph k) = -1 / (2 * numEdges k - 1) := by
  obtain ⟨E₀, hE₀⟩ := stubSpace_nonempty_iff.2 heven
  have hN := mat_sum_degree_cast hE₀
  have hT : (#(stubSpace .loopyMultigraph k) : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.2 ⟨E₀, hE₀⟩).ne'
  have hM0 : (numEdges k : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hM1 : (2 * numEdges k - 1 : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ numEdges k := by exact_mod_cast hM
    linarith
  have h1 : ∑ s : Stub k, x s.1 = 2 * numEdges k * stubMean k x := by
    rw [stubMean, hN]; field_simp
  have h2 : ∑ s : Stub k, x s.1 ^ 2 =
      2 * numEdges k * (stubVariance k x + stubMean k x ^ 2) := by
    have h3 : stubVariance k x * (2 * numEdges k) =
        ∑ s : Stub k, (x s.1 - stubMean k x) ^ 2 := by
      rw [stubVariance]
      conv_lhs => rw [stubMean, hN]
      field_simp
    have h4 : ∀ s : Stub k, (x s.1 - stubMean k x) ^ 2 =
        x s.1 ^ 2 - 2 * stubMean k x * x s.1 + stubMean k x ^ 2 := fun s => by ring
    simp only [h4, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, sum_const, card_univ_stub,
      nsmul_eq_mul, Nat.cast_sum, hN] at h3
    linarith
  have h5 := mat_sum_two_mul_sum_edges heven hM x
  rw [h1, h2, ← mul_sum] at h5
  simp only [assortativity]
  rw [← sum_div, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    ← mul_div_cancel_left₀ (∑ E ∈ stubSpace .loopyMultigraph k, _) (two_ne_zero (α := ℝ)), h5]
  generalize hd : (2 * numEdges k - 1 : ℝ) = d at hM1 ⊢
  obtain hM' : (numEdges k : ℝ) = (d + 1) / 2 := by linarith
  rw [hM'] at hM0 ⊢
  have hd1 : d + 1 ≠ 0 := fun h => hM0 (by rw [h, zero_div])
  field_simp
  ring

omit [DecidableEq V] in
/-- A sum over the stubs of a function of their vertices. -/
theorem mat_sum_stub (k : V → ℕ) (f : V → ℝ) : ∑ s : Stub k, f s.1 = ∑ i, k i * f i := by
  simp [Fintype.sum_sigma]

/-- The vertex-labeled loopy multigraphs with the degree sequence `{4,2}`. -/
theorem mat_vertexSpace_four_two : vertexSpace .loopyMultigraph ![4, 2] =
    {{s(0, 0), s(0, 0), s(1, 1)}, {s(0, 0), s(0, 1), s(0, 1)}} := by
  rw [vertexSpace_loopyMultigraph_eq]
  decide +kernel

/-- **Section 5.1** (`r_sign`). The choice of the graph space can change the sign of the expected
degree assortativity: with the degree sequence `{4,2}` it is `-1/5` over the stub-labeled loopy
multigraphs and `1/4` over the vertex-labeled ones. -/
theorem mean_assortativity_sign :
    (∑ E ∈ stubSpace .loopyMultigraph ![4, 2],
        assortativity ![4, 2] (fun i => (![4, 2] i : ℝ)) (unlabel E)) /
        #(stubSpace .loopyMultigraph ![4, 2]) = -1 / 5 ∧
      (∑ G ∈ vertexSpace .loopyMultigraph ![4, 2],
        assortativity ![4, 2] (fun i => (![4, 2] i : ℝ)) G) /
        #(vertexSpace .loopyMultigraph ![4, 2]) = 1 / 4 := by
  have hM : numEdges ![4, 2] = 3 := by decide
  have hμ : stubMean ![4, 2] (fun i => (![4, 2] i : ℝ)) = 10 / 3 := by
    rw [stubMean, mat_sum_stub]
    norm_num [Fin.sum_univ_two]
  have hσ : stubVariance ![4, 2] (fun i => (![4, 2] i : ℝ)) = 8 / 9 := by
    rw [stubVariance, hμ, stubMean, mat_sum_stub ![4, 2] fun i => ((![4, 2] i : ℝ) - 10 / 3) ^ 2]
    norm_num [Fin.sum_univ_two]
  constructor
  · rw [mean_assortativity (by decide) (by decide) (by rw [hσ]; norm_num), hM]
    norm_num
  · have hne : ({s(0, 0), s(0, 0), s(1, 1)} : LoopyMultigraph (Fin 2)) ≠
        {s(0, 0), s(0, 1), s(0, 1)} := by decide
    rw [mat_vertexSpace_four_two, sum_pair hne, card_pair hne]
    simp only [assortativity, hM, hμ, hσ]
    norm_num [Multiset.insert_eq_cons, Sym2.toMultiset]

end Fosdick2018
