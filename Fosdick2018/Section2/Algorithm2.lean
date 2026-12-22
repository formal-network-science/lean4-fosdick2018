module

public import Fosdick2018.Section2.Connected
public import Fosdick2018.Section2.Aperiodic
public import Fosdick2018.Section2.SwapChain
public import Fosdick2018.Section2.Algorithm1

/-! # Algorithm 2, Lemma 2.16 and Theorem 2.17: sampling vertex-labeled graphs -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

omit [Fintype V] in
/-- **Lemma 2.16, table** (`swap_table_count`). Of the double edge swaps of a stub-labeled graph `E`
that corresponds to `G`, `swapsTo G u v x y` lead to a stub-labeled graph corresponding to
`G' = swap G u v x y`, when `G' ≠ G`. -/
theorem ncard_isSwap_unlabel {E : LoopyMultigraph (Stub k)} (hE : ∀ s, degree E s = 1)
    {u v x y : V} (h : {s(u, v), s(x, y)} ≤ unlabel E)
    (hne : swap (unlabel E) u v x y ≠ unlabel E) :
    {F | IsSwap E F ∧ unlabel F = swap (unlabel E) u v x y}.ncard =
      swapsTo (unlabel E) u v x y := by
  classical
  have h4 := four_mul_ncard_isSwap hE fun F => unlabel F = swap (unlabel E) u v x y
  have h5 : ((swapQuads E).filter fun r =>
      unlabel (swap E r.1.1 r.1.2 r.2.1 r.2.2) = swap (unlabel E) u v x y).card =
      ((swapQuads (unlabel E)).filter fun r =>
        swap (unlabel E) r.1.1 r.1.2 r.2.1 r.2.2 = swap (unlabel E) u v x y).card := by
    rw [← map_swapQuads, Multiset.filter_map, Multiset.card_map]
    refine congrArg _ (Multiset.filter_congr fun r hr => ?_)
    rw [unlabel_swap (mem_swapQuads.1 hr)]
    rfl
  rw [h5, card_filter_swapQuads h hne] at h4
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h4

omit [Fintype V] in
/-- **Figure 5** (`EdgeSwapCounts`), the labels of the arrows. For all positions of the vertices
`u`, `v`, `x` and `y`, equal or not, `swapsTo G u v x y` counts the double edge swaps with the effect
of `(u,v), (x,y) ⇝ (u,x), (v,y)` of a stub-labeled graph `E` that corresponds to `G`. This includes
the arrows from a graph to itself, whose swaps do not change `G`. -/
theorem ncard_swaps_at {E : LoopyMultigraph (Stub k)} (hE : ∀ s, degree E s = 1) (u v x y : V) :
    {F | ∃ a b c d : Stub k, a.1 = u ∧ b.1 = v ∧ c.1 = x ∧ d.1 = y ∧ {s(a, b), s(c, d)} ≤ E ∧
      F = swap E a b c d}.ncard = swapsTo (unlabel E) u v x y := by
  classical
  set p : LoopyMultigraph (Stub k) → Prop := fun F => ∃ a b c d : Stub k, a.1 = u ∧ b.1 = v ∧
    c.1 = x ∧ d.1 = y ∧ {s(a, b), s(c, d)} ≤ E ∧ F = swap E a b c d with hp
  have hset : {F | p F} = {F | IsSwap E F ∧ p F} := by
    ext F
    refine ⟨fun h => ⟨?_, h⟩, fun h => (id h : _ ∧ _).2⟩
    obtain ⟨a, b, c, d, -, -, -, -, hle, hF⟩ := id h
    exact ⟨a, b, c, d, hle, hF⟩
  have h4 := four_mul_ncard_isSwap hE p
  refine Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 4) ?_
  rw [hset, h4, ← card_filter_swapQuads_rewire, ← map_swapQuads, Multiset.filter_map,
    Multiset.card_map]
  refine congrArg _ (Multiset.filter_congr fun r hr => ?_)
  have hr' := mem_swapQuads.1 hr
  obtain ⟨⟨a, b⟩, c, d⟩ := r
  simp only [Function.comp_apply, unlabelQuad]
  constructor
  · rintro ⟨a', b', c', d', rfl, rfl, rfl, rfl, hle, heq⟩
    obtain ⟨h1, h2⟩ := (swap_eq_swap_iff hle hr' (swap_ne_self hE hle)).1 heq
    have h1' := congrArg (Multiset.map (Sym2.map Sigma.fst)) h1
    have h2' := congrArg (Multiset.map (Sym2.map Sigma.fst)) h2
    exact ⟨by simpa using h1', by simpa using h2'⟩
  · rintro ⟨h1, h2⟩
    rcases quad_cases h1 h2 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩
    · exact ⟨a, b, c, d, h1, h2, h3, h4, hr', rfl⟩
    · exact ⟨b, a, d, c, h2, h1, h4, h3, by rwa [Sym2.eq_swap (a := b), Sym2.eq_swap (a := d)],
        (swap_flip E a b c d).symm⟩
    · exact ⟨c, d, a, b, h3, h4, h1, h2, by rwa [Multiset.pair_comm],
        (swap_exchange E a b c d).symm⟩
    · exact ⟨d, c, b, a, h4, h3, h2, h1, by
        rwa [Multiset.pair_comm, Sym2.eq_swap (a := b), Sym2.eq_swap (a := d)],
        by rw [swap_exchange, swap_flip]⟩

/-- The total weight of the edges that leave `G`: each of the stub-labeled graphs of `G` has
`M (M - 1)`. -/
theorem sum_vertexGraphOfGraphs {S : Finset (LoopyMultigraph V)} (G : S) :
    ∑ G', vertexGraphOfGraphs k S G G' =
      #{E : stubLabeled k S | unlabel E.1 = G} * (numEdges k * (numEdges k - 1)) := by
  simp only [vertexGraphOfGraphs]
  rw [sum_comm, card_filter, sum_mul]
  refine sum_congr rfl fun E _ => ?_
  rw [sum_comm, ← (regular_of_subset (stubLabeled_subset S) E).1, mul_sum]
  refine sum_congr rfl fun E' _ => ?_
  rw [sum_eq_single (⟨unlabel E'.1, (mem_stubLabeled.1 E'.2).2⟩ : S)]
  · by_cases h : unlabel E.1 = G <;> simp [h]
  · intro G' _ hG'
    exact ite_eq_right fun h => hG' (Subtype.ext h.2.symm)
  · simp

/-- The weight of the edge between two distinct vertex-labeled graphs, by the numbers of the swaps
from the stub-labeled graphs of the first to those of the second. -/
theorem vertexGraphOfGraphs_apply_of_ne {S : Finset (LoopyMultigraph V)} {G G' : S} (hne : G ≠ G') :
    vertexGraphOfGraphs k S G G' = ∑ E : stubLabeled k S with unlabel E.1 = G,
      {F | IsSwap E.1 F ∧ unlabel F = G'}.ncard := by
  classical
  rw [vertexGraphOfGraphs, sum_filter]
  refine sum_congr rfl fun E _ => ?_
  by_cases hE : unlabel E.1 = G
  · rw [ite_eq_left hE]
    have hs : {F | IsSwap E.1 F ∧ unlabel F = G'} =
        (univ.filter fun E' : stubLabeled k S => IsSwap E.1 E'.1 ∧ unlabel E'.1 = G').map
          (Function.Embedding.subtype _) := by
      ext F
      simp only [Set.mem_ofPred_eq, coe_map, Set.mem_image, mem_coe, mem_filter, mem_univ, true_and,
        Function.Embedding.subtype_apply]
      refine ⟨fun h => ⟨⟨F, mem_stubLabeled.2 ⟨fun s => ?_, h.2 ▸ G'.2⟩⟩, h, rfl⟩, ?_⟩
      · rw [h.1.degree_eq, (mem_stubLabeled.1 E.2).1]
      · rintro ⟨F', h, rfl⟩
        exact h
    rw [hs, Set.ncard_coe_finset, card_map, card_filter]
    refine sum_congr rfl fun E' _ => ?_
    by_cases hE' : unlabel E'.1 = G'
    · have : E ≠ E' := fun h => hne (Subtype.ext (by rw [← hE, h, hE']))
      rw [ite_eq_left ⟨hE, hE'⟩, graphOfGraphs_apply_of_ne this]
      simp [hE']
    · simp [hE']
  · rw [ite_eq_right hE]
    exact sum_eq_zero fun E' _ => ite_eq_right fun h => hE h.1

/-- **Section 2.4** (`vertex_walk`). The random walk on the graph of the vertex-labeled graphs of a
space is the chain that makes every swap within the space, applied to the vertex-labeled graphs. -/
theorem randomWalk_vertexGraphOfGraphs {S : Finset (LoopyMultigraph V)}
    (hS : S ⊆ vertexSpace .loopyMultigraph k) (hM : 2 ≤ numEdges k) :
    randomWalk (vertexGraphOfGraphs k S) = algorithm1 S := by
  have hSk : ∀ G : S, ∀ i, degree G.1 i = k i := fun G => (mem_vertexSpace.1 (hS G.2)).1
  have hM' : (2 : ℝ) ≤ numEdges k := by exact_mod_cast hM
  have hMM : 0 < numEdges k * (numEdges k - 1) := Nat.mul_pos (by omega) (by omega)
  have hq : ∀ G : S, 0 < #{E : stubLabeled k S | unlabel E.1 = G} := fun G => by
    obtain ⟨E, hE, hG⟩ := exists_unlabel (hSk G)
    exact card_pos.2 ⟨⟨E, mem_stubLabeled.2 ⟨hE, hG ▸ G.2⟩⟩, mem_filter.2 ⟨mem_univ _, hG⟩⟩
  have hrow : ∀ G : S, ∑ G', vertexGraphOfGraphs k S G G' =
      #{E : stubLabeled k S | unlabel E.1 = G} * (numEdges k * (numEdges k - 1)) :=
    sum_vertexGraphOfGraphs
  refine eq_of_mem_rowStochastic_of_ne
    (randomWalk_mem_rowStochastic fun G => by rw [hrow]; exact Nat.mul_pos (hq G) hMM)
    (swapChain_mem_rowStochastic (fun _ _ _ _ _ _ _ => zero_le_one) fun _ _ _ _ _ _ _ => le_rfl)
    fun G G' hne => ?_
  have hG : G.1.card = numEdges k := card_eq_numEdges (hSk G)
  have hq' : (#{E : stubLabeled k S | unlabel E.1 = G} : ℝ) ≠ 0 := by exact_mod_cast (hq G).ne'
  have hsum : (∑ G', (vertexGraphOfGraphs k S G G' : ℝ)) =
      #{E : stubLabeled k S | unlabel E.1 = G} * (numEdges k * (numEdges k - 1)) := by
    have := congrArg (Nat.cast (R := ℝ)) (hrow G)
    push_cast [Nat.cast_sub (show 1 ≤ numEdges k by omega)] at this
    exact this
  rw [randomWalk, hsum, vertexGraphOfGraphs_apply_of_ne hne, algorithm1]
  by_cases h : IsSwap (G : LoopyMultigraph V) G'
  · obtain ⟨u, v, x, y, hle, heq⟩ := h
    have hG' : swap G.1 u v x y ≠ G := fun h1 => hne (Subtype.ext (heq.trans h1).symm)
    rw [swapChain_apply_of_ne ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ hne hle heq, one_mul, hG,
      sum_congr rfl fun E hE => ?_, sum_const]
    · rw [smul_eq_mul]
      push_cast
      rw [mul_div_mul_left _ _ hq']
    · have hE' := (mem_filter.1 hE).2
      have := ncard_isSwap_unlabel (mem_stubLabeled.1 E.2).1 (u := u) (v := v) (x := x) (y := y)
        (hE' ▸ hle) (hE' ▸ hG')
      rw [hE', ← heq] at this
      exact this
  · rw [swapChain_apply_eq_zero hne h, sum_eq_zero fun E hE => ?_]
    · simp
    · have hE' := (mem_filter.1 hE).2
      refine (Set.ncard_eq_zero ((finite_isSwap E.1).subset fun F hF => (id hF : _ ∧ _).1)).2 ?_
      refine Set.eq_empty_of_forall_notMem fun F hF => h ?_
      rw [← hE', ← (id hF : _ ∧ _).2]
      exact (id hF : _ ∧ _).1.unlabel

omit [Fintype V] in
/-- **Lemma 2.16, table** (`swap_table`). For every swap, the number of possible stub-labeled swaps
times the probability with which Algorithm 2 performs the swap is
one. -/
theorem swapsTo_mul_accept2 {G : LoopyMultigraph V} {u v x y : V} (h : {s(u, v), s(x, y)} ≤ G) :
    swapsTo G u v x y * accept2 G u v x y = 1 := by
  rw [swapsTo, accept2]
  have h1 : (if u = v ∨ x = y then (2 : ℝ) else 1) * (if u = v ∨ x = y then 1 / 2 else 1) = 1 := by
    split_ifs <;> norm_num
  have huv : 0 < weight G u v := Multiset.count_pos.2 (Multiset.mem_of_le h (by simp))
  have hxy : 0 < weight G x y := Multiset.count_pos.2 (Multiset.mem_of_le h (by simp))
  have hxy' : (weight G x y : ℝ) ≠ 0 := by exact_mod_cast hxy.ne'
  have huv' : (weight G u v : ℝ) ≠ 0 := by exact_mod_cast huv.ne'
  have h2 : ((if s(u, v) = s(x, y) then (weight G u v).choose 2 else weight G u v * weight G x y :
      ℕ) : ℝ) * (if s(u, v) = s(x, y) then 2 / (weight G u v * (weight G u v - 1) : ℝ)
        else 1 / (weight G u v * weight G x y)) = 1 := by
    by_cases heq : s(u, v) = s(x, y)
    · rw [ite_eq_left heq, ite_eq_left heq, Nat.cast_choose_two]
      have h3 : 2 ≤ weight G u v := by
        rw [← heq] at h
        have := Multiset.count_le_of_le s(u, v) h
        simpa [weight] using this
      have h4 : (weight G u v : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ weight G u v := by exact_mod_cast h3
        linarith
      field_simp
    · rw [ite_eq_right heq, ite_eq_right heq]
      push_cast
      field_simp
  push_cast at h2 ⊢
  linear_combination h2 * (if u = v ∨ x = y then (2 : ℝ) else 1) *
    (if u = v ∨ x = y then 1 / 2 else 1) + h1

omit [Fintype V] in
theorem accept2_pos {G : LoopyMultigraph V} {u v x y : V} (h : {s(u, v), s(x, y)} ≤ G) :
    0 < accept2 G u v x y := by
  have h1 := swapsTo_mul_accept2 h
  by_contra h2
  have h3 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (swapsTo G u v x y))
    (not_lt.1 h2)
  linarith

omit [Fintype V] in
theorem accept2_le_one {G : LoopyMultigraph V} {u v x y : V} (h : {s(u, v), s(x, y)} ≤ G) :
    accept2 G u v x y ≤ 1 := by
  have h1 := swapsTo_mul_accept2 h
  have h2 : swapsTo G u v x y ≠ 0 := fun h0 => by rw [h0] at h1; norm_num at h1
  have h3 : (1 : ℝ) ≤ swapsTo G u v x y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h2
  nlinarith [accept2_pos h]

omit [Fintype V] in
theorem isSwapFunction_accept2 : IsSwapFunction (accept2 (α := V)) where
  flip G u v x y := by
    simp only [accept2, weight_comm G v u, weight_comm G y x, Sym2.eq_swap (a := v) (b := u),
      Sym2.eq_swap (a := y) (b := x), eq_comm (a := v) (b := u), eq_comm (a := y) (b := x)]
  exchange G u v x y := by
    by_cases h : s(u, v) = s(x, y)
    · have hw : weight G u v = weight G x y := by rw [weight, weight, h]
      simp only [accept2, h, hw, or_comm (a := x = y)]
    · simp only [accept2, h, Ne.symm h, ite_false, or_comm (a := x = y),
        mul_comm (weight G x y : ℝ)]

/-- A chain that makes the swaps to other graphs with positive probabilities, and whose transition
matrix is doubly stochastic, samples uniformly from a space whose graph of vertex-labeled graphs is
strongly connected and aperiodic. -/
theorem isUniformSampler_swapChain {S : Finset (LoopyMultigraph V)}
    (hS : S ⊆ vertexSpace .loopyMultigraph k) (hne : S.Nonempty)
    {accept : LoopyMultigraph V → V → V → V → V → ℝ}
    (hds : swapChain S accept ∈ doublyStochastic ℝ S)
    (hconn : StronglyConnected (vertexGraphOfGraphs k S))
    (haper : 2 ≤ numEdges k → Aperiodic (vertexGraphOfGraphs k S))
    (h0 : ∀ G ∈ S, ∀ u v x y, {s(u, v), s(x, y)} ≤ G → 0 ≤ accept G u v x y)
    (h1 : ∀ G ∈ S, ∀ u v x y, {s(u, v), s(x, y)} ≤ G → accept G u v x y ≤ 1)
    (hpos : ∀ G ∈ S, ∀ u v x y, {s(u, v), s(x, y)} ≤ G → swap G u v x y ≠ G →
      0 < accept G u v x y) :
    IsUniformSampler (swapChain S accept) := by
  have : Nonempty S := hne.to_subtype
  have hrow := swapChain_mem_rowStochastic h0 h1
  by_cases hM : 2 ≤ numEdges k
  · have hrow' := Matrix.mem_rowStochastic_iff_sum.1 hrow
    have key : ∀ G G', 0 < randomWalk (vertexGraphOfGraphs k S) G G' →
        0 < swapChain S accept G G' := fun G G' h =>
      swapChain_pos h0 h1 hpos (randomWalk_vertexGraphOfGraphs hS hM ▸ h)
    refine isUniformSampler_of_doublyStochastic hds
      ((Matrix.isIrreducible_iff_reflTransGen hrow'.1 fun G => ?_).2 fun G G' => ?_)
      (((aperiodic_randomWalk_iff _).2 (haper hM)).mono (randomWalk_nonneg _) hrow'.1 key)
    · obtain ⟨G', -, h⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne (hrow'.2 G) one_ne_zero)
      exact ⟨G', lt_of_le_of_ne (hrow'.1 G G') h.symm⟩
    · exact Relation.ReflTransGen.mono (fun a b hab => key a b (randomWalk_pos_iff.2 hab)) _ _
        (hconn G G')
  · refine isUniformSampler_of_card_eq_one ?_ hrow
    rw [Fintype.card_coe]
    exact card_vertexSpace_eq_one hS (by omega) hne

omit [Fintype V] in
open Classical in
/-- **Section 2.4** (`alg_vertex_basic`). Algorithm 2 gives to all the swaps `G → G'`, `G ≠ G'`,
within any space the probability `1 / (M (M - 1))`. -/
theorem algorithm2_apply_of_ne {S : Finset (LoopyMultigraph V)} {G G' : S} (hne : G ≠ G') :
    algorithm2 S G G' =
      if IsSwap (G : LoopyMultigraph V) G' then 1 / (G.1.card * (G.1.card - 1) : ℝ) else 0 := by
  by_cases h : IsSwap (G : LoopyMultigraph V) G'
  · rw [ite_eq_left h]
    obtain ⟨u, v, x, y, hle, heq⟩ := h
    rw [algorithm2, swapChain_apply_of_ne isSwapFunction_accept2 hne hle heq,
      mul_comm (accept2 _ _ _ _ _),
      swapsTo_mul_accept2 hle]
  · rw [ite_eq_right h, algorithm2, swapChain_apply_eq_zero hne h]

omit [Fintype V] in
/-- **Section 2.4** (`vertex_regular_any`). For any space `S` of graphs, Algorithm 2 has a doubly
stochastic transition matrix. -/
theorem algorithm2_mem_doublyStochastic (S : Finset (LoopyMultigraph V)) :
    algorithm2 S ∈ doublyStochastic ℝ S := by
  have hrow := Matrix.mem_rowStochastic_iff_sum.1 (swapChain_mem_rowStochastic (T := S)
    (fun _ _ _ _ _ _ h => (accept2_pos h).le) fun _ _ _ _ _ _ h => accept2_le_one h)
  -- All swaps have the same probability, and each swap has its reciprocal.
  have hs : ∀ G G' : S, algorithm2 S G G' = algorithm2 S G' G := by
    classical
    intro G G'
    by_cases hne : G = G'
    · rw [hne]
    rw [algorithm2_apply_of_ne hne, algorithm2_apply_of_ne (Ne.symm hne)]
    by_cases h : IsSwap (G : LoopyMultigraph V) G'
    · rw [ite_eq_left h, ite_eq_left h.symm, h.card_eq]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]
  refine mem_doublyStochastic_iff_sum.2 ⟨hrow.1, hrow.2, fun G => ?_⟩
  exact (sum_congr rfl fun G' _ => hs G' G).trans (hrow.2 G)

/-- **Lemma 2.16** (`vertex_regular_s`). A Markov chain on the vertex-labeled loopy multigraphs,
multigraphs or simple graphs with transition probabilities given by Algorithm 2 has a doubly
stochastic transition matrix. -/
theorem lemma2_16 (k : V → ℕ) :
    algorithm2 (vertexSpace .loopyMultigraph k) ∈ doublyStochastic ℝ _ ∧
      algorithm2 (vertexSpace .multigraph k) ∈ doublyStochastic ℝ _ ∧
      algorithm2 (vertexSpace .simple k) ∈ doublyStochastic ℝ _ := by
  exact ⟨algorithm2_mem_doublyStochastic _, algorithm2_mem_doublyStochastic _,
    algorithm2_mem_doublyStochastic _⟩

/-- **Section 2.4** (`vertex_MCMC_any`). For any nonempty space `S` of graphs with degree sequence
`k` whose graph of vertex-labeled graphs is strongly connected, Algorithm 2 samples uniformly from
`S`. -/
theorem isUniformSampler_algorithm2 {S : Finset (LoopyMultigraph V)}
    (hS : S ⊆ vertexSpace .loopyMultigraph k) (hne : S.Nonempty)
    (hconn : StronglyConnected (vertexGraphOfGraphs k S)) :
    IsUniformSampler (algorithm2 S) := by
  exact isUniformSampler_swapChain hS hne (algorithm2_mem_doublyStochastic S) hconn
    (fun hM => aperiodic_vertexGraphOfGraphs hS hM hne) (fun G _ u v x y h => (accept2_pos h).le)
    (fun G _ u v x y h => accept2_le_one h) fun G _ u v x y h _ => accept2_pos h

/-- **Theorem 2.17** (`vertex_MCMC_all`). A Markov chain on the graphs of vertex-labeled loopy
multigraphs, multigraphs or simple graphs with transition probabilities given by Algorithm 2 is
ergodic and has a uniform stationary distribution. -/
theorem theorem2_17 {κ : Kind} (hκ : κ = .loopyMultigraph ∨ κ = .multigraph ∨ κ = .simple)
    (h : (vertexSpace κ k).Nonempty) : IsUniformSampler (algorithm2 (vertexSpace κ k)) := by
  have hds : algorithm2 (vertexSpace κ k) ∈ doublyStochastic ℝ _ := by
    rcases hκ with rfl | rfl | rfl
    exacts [(lemma2_16 k).1, (lemma2_16 k).2.1, (lemma2_16 k).2.2]
  have hconn : StronglyConnected (vertexGraphOfGraphs k (vertexSpace κ k)) := by
    rcases hκ with rfl | rfl | rfl
    exacts [(lemma2_14 k).1, (lemma2_14 k).2.1, (lemma2_14 k).2.2]
  have hκ' : κ = .simple ∨ κ = .multigraph ∨ κ = .loopyMultigraph := by tauto
  exact isUniformSampler_swapChain (vertexSpace_subset κ k) h hds hconn (lemma2_15 h).1
    (fun G _ u v x y h => (accept2_pos h).le) (fun G _ u v x y h => accept2_le_one h)
    fun G _ u v x y h _ => accept2_pos h

end Fosdick2018
