module

public import Fosdick2018.Graph.Swaps
public import MarkovChains
public import NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible

/-! # Section 2.1: Markov chains on graphs of graphs

The graph of graphs of a space, and the three conditions (regularity, strong connectivity,
aperiodicity) under which a Markov chain samples uniformly from a finite set. -/

@[expose] public section

open Finset

namespace Fosdick2018

section Weights

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

open Classical in
/-- **Definition 2.7** (`stub_graph_of_graphs`). Between two distinct graphs of the space there is
one directed edge when a double edge swap transforms the first into the second, and none
otherwise. -/
theorem graphOfGraphs_apply_of_ne {α : Type*} [DecidableEq α] {T : Finset (LoopyMultigraph α)}
    {E E' : T} (h : E ≠ E') :
    graphOfGraphs T E E' = if IsSwap (E : LoopyMultigraph α) E' then 1 else 0 := by
  have hne : (E : LoopyMultigraph α) ≠ E' := fun h' => h (Subtype.ext h')
  have hs : {F | IsSwap (E : LoopyMultigraph α) F ∧
      (if F ∈ T then F else E) = (E' : LoopyMultigraph α)} =
      if IsSwap (E : LoopyMultigraph α) E' then {(E' : LoopyMultigraph α)} else ∅ := by
    ext F
    rw [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      split_ifs at h2 with hF
      · subst h2; rw [ite_eq_left h1]; exact rfl
      · exact absurd h2 hne
    · intro hF
      split_ifs at hF with h1
      · obtain rfl : F = E' := hF
        exact ⟨h1, ite_eq_left E'.2⟩
      · exact absurd hF (Set.notMem_empty F)
  rw [graphOfGraphs, hs]
  split_ifs <;> simp

/-- **Section 2.2** (`reciprocated`). The edges of a graph of stub-labeled graphs are
reciprocated: it has as many from `E` to `E'` as from `E'` to `E`. -/
theorem graphOfGraphs_symm {α : Type*} [DecidableEq α] (T : Finset (LoopyMultigraph α))
    (E E' : T) : graphOfGraphs T E E' = graphOfGraphs T E' E := by
  classical
  by_cases h : E = E'
  · rw [h]
  · rw [graphOfGraphs_apply_of_ne h, graphOfGraphs_apply_of_ne (Ne.symm h), isSwap_comm]

/-- Each double edge swap of `E` gives one edge that leaves `E`. -/
theorem sum_graphOfGraphs {α : Type*} [DecidableEq α] (T : Finset (LoopyMultigraph α)) (E : T) :
    ∑ E', graphOfGraphs T E E' = {F | IsSwap (E : LoopyMultigraph α) F}.ncard := by
  classical
  have hfin := finite_isSwap (E : LoopyMultigraph α)
  let tgt : LoopyMultigraph α → T := fun F => if h : F ∈ T then ⟨F, h⟩ else E
  have htgt : ∀ F, (tgt F : LoopyMultigraph α) = if F ∈ T then F else E := fun F => by
    simp only [tgt]; split_ifs <;> rfl
  rw [Set.ncard_eq_toFinset_card _ hfin,
    Finset.card_eq_sum_card_fiberwise (f := tgt) (t := univ) fun _ _ =>
      Finset.mem_coe.2 (mem_univ _)]
  refine Finset.sum_congr rfl fun E' _ => ?_
  rw [graphOfGraphs, ← Set.ncard_coe_finset]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, coe_filter, Set.Finite.mem_toFinset, ← htgt, Subtype.ext_iff]

open Classical in
/-- **Definition 2.7** (`stub_graph_of_graphs_loop`). The self-loops at a stub-labeled graph are the
double edge swaps that would leave the space `T`. -/
theorem graphOfGraphs_apply_self {T : Finset (LoopyMultigraph (Stub k))}
    (hT : T ⊆ stubSpace .loopyMultigraph k) (E : T) :
    graphOfGraphs T E E = {F | IsSwap (E : LoopyMultigraph (Stub k)) F ∧ F ∉ T}.ncard := by
  have hE := (mem_stubSpace.1 (hT E.2)).1
  rw [graphOfGraphs]
  congr 1
  ext F
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  refine and_congr_right fun h => ?_
  split_ifs with hF
  · simp only [hF, not_true, iff_false]
    rintro rfl
    exact not_isSwap_self hE h
  · simp [hF]

open Classical in
/-- **Definition 2.2** (`stub_loopy_graph_of_graphs`). In the graph of stub-labeled loopy
multigraphs there is one directed edge from `E` to `E'` when a double edge swap transforms `E` into
`E'`, and none otherwise. -/
theorem graphOfGraphs_loopyMultigraph (E E' : stubSpace .loopyMultigraph k) :
    graphOfGraphs (stubSpace .loopyMultigraph k) E E' =
      if IsSwap (E : LoopyMultigraph (Stub k)) E' then 1 else 0 := by
  by_cases h : E = E'
  · subst h
    have hE := (mem_stubSpace.1 E.2).1
    have h0 : {F | IsSwap (E : LoopyMultigraph (Stub k)) F ∧
        F ∉ stubSpace .loopyMultigraph k} = ∅ := by
      ext F
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro hF
      exact mem_stubSpace.2 ⟨fun s => (hF.degree_eq s).trans (hE s), allows_loopyMultigraph _⟩
    rw [ite_eq_right (not_isSwap_self hE), graphOfGraphs_apply_self subset_rfl, h0,
      Set.ncard_empty]
  · exact graphOfGraphs_apply_of_ne h

end Weights

section Conditions

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Condition (i)** (`condition_regular`). The random walk on a regular weighted directed graph
has a doubly stochastic transition matrix. -/
theorem randomWalk_mem_doublyStochastic {W : Matrix S S ℕ} {d : ℕ} (hd : 0 < d)
    (h : ∀ s, ∑ t, W s t = d ∧ ∑ t, W t s = d) :
    randomWalk W ∈ doublyStochastic ℝ S := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hrow : ∀ s, ∑ t', (W s t' : ℝ) = d := fun s => by exact_mod_cast (h s).1
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · rw [randomWalk]; positivity
  · simp only [randomWalk]
    rw [← Finset.sum_div, hrow, div_self hd'.ne']
  · simp only [randomWalk, hrow]
    rw [← Finset.sum_div, show ∑ i, (W i j : ℝ) = d by exact_mod_cast (h j).2, div_self hd'.ne']

omit [DecidableEq S] in
theorem randomWalk_nonneg (W : Matrix S S ℕ) (s t : S) : 0 ≤ randomWalk W s t := by
  rw [randomWalk]; positivity

omit [DecidableEq S] in
theorem randomWalk_pos_iff {W : Matrix S S ℕ} {s t : S} : 0 < randomWalk W s t ↔ 0 < W s t := by
  rw [randomWalk]
  constructor
  · intro h
    by_contra h0
    simp [Nat.eq_zero_of_not_pos h0] at h
  · intro h
    have h1 : (0 : ℝ) < W s t := by exact_mod_cast h
    exact div_pos h1 (h1.trans_le (Finset.single_le_sum (f := fun t' => (W s t' : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ t)))

/-- A graph that has every edge of an aperiodic graph is aperiodic. -/
theorem Aperiodic.mono {R R' : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [CommSemiring R'] [LinearOrder R'] [IsStrictOrderedRing R'] {A : Matrix S S R}
    {B : Matrix S S R'} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (h : ∀ i j, 0 < A i j → 0 < B i j) (haper : Aperiodic A) : Aperiodic B :=
  fun d hd => haper d fun n hn s hs => hd n hn s (Matrix.pow_apply_pos_map id hA hB h hs)

set_option linter.unusedSectionVars false in
/-- **Condition (ii)** (`condition_connected`). When each vertex has an outgoing edge, the random
walk is irreducible if and only if the graph is strongly connected. -/
theorem isIrreducible_randomWalk_iff {W : Matrix S S ℕ} (hW : ∀ s, 0 < ∑ t, W s t) :
    (randomWalk W).IsIrreducible ↔ StronglyConnected W := by
  have hrow : ∀ i, ∃ j, 0 < randomWalk W i j := fun i => by
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hW i).ne'
    exact ⟨j, randomWalk_pos_iff.2 (Nat.pos_of_ne_zero hj)⟩
  rw [Matrix.isIrreducible_iff_reflTransGen (randomWalk_nonneg W) hrow]
  simp only [randomWalk_pos_iff, StronglyConnected]

/-- **Condition (iii)** (`condition_aperiodic`). The random walk is aperiodic if and only if the
graph is. -/
theorem aperiodic_randomWalk_iff (W : Matrix S S ℕ) :
    Aperiodic (randomWalk W) ↔ Aperiodic W := by
  exact ⟨.mono (randomWalk_nonneg W) (fun _ _ => Nat.zero_le _) fun _ _ => randomWalk_pos_iff.1,
    .mono (fun _ _ => Nat.zero_le _) (randomWalk_nonneg W) fun _ _ => randomWalk_pos_iff.2⟩

/-- **Section 2.1** (`regular_uniform`). The uniform distribution is a stationary distribution of a
doubly stochastic transition matrix, the random walk on a regular directed graph among them. -/
theorem vecMul_uniform_of_mem_doublyStochastic {P : Matrix S S ℝ} (hP : P ∈ doublyStochastic ℝ S) :
    Matrix.vecMul (fun _ => 1 / (Fintype.card S : ℝ)) P = fun _ => 1 / (Fintype.card S : ℝ) := by
  ext j
  rw [Matrix.vecMul, dotProduct, ← Finset.mul_sum, (mem_doublyStochastic_iff_sum.1 hP).2.2 j,
    mul_one]

/-- An irreducible and aperiodic matrix with nonnegative entries is primitive. -/
theorem isPrimitive_of_aperiodic {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : Matrix S S ℝ} (h0 : ∀ i j, 0 ≤ P i j) (hirr : P.IsIrreducible) (haper : Aperiodic P) :
    P.IsPrimitive := by
  refine (Matrix.isPrimitive_iff_isIrreducible_and_isCircuitGcd_one h0).2 ⟨hirr, fun m => ?_⟩
  rw [Nat.dvd_one]
  constructor
  · exact fun h => haper m fun n hn s hs => h n ⟨hn, s, hs⟩
  · rintro rfl k -; exact one_dvd k

/-- **Section 2.1** (`ergodic`). A Markov chain on a finite set that is irreducible and aperiodic
has a unique stationary distribution, which describes its long-term behavior: from any initial state
the distribution of the chain converges to it. -/
theorem existsUnique_isStationary {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (haper : Aperiodic P) :
    ∃ π : S → ℝ,
      (∀ ρ : S → ℝ, ((∀ s, 0 ≤ ρ s) ∧ ∑ s, ρ s = 1 ∧ Matrix.vecMul ρ P = ρ) ↔ ρ = π) ∧
      ∀ s t, Filter.Tendsto (fun N : ℕ => (P ^ N) s t) Filter.atTop (nhds (π t)) := by
  obtain ⟨π, hπ⟩ := MarkovChain.exists_isStationary hP
  refine ⟨π, fun ρ => ⟨fun h => MarkovChain.IsStationary.eq_of_isIrreducible hirr h hπ, ?_⟩,
    fun s t => MarkovChain.tendsto_pow_apply hP
      (isPrimitive_of_aperiodic (Matrix.mem_rowStochastic_iff_sum.1 hP).1 hirr haper) hπ s t⟩
  rintro rfl
  exact hπ

/-- **Section 2.1** (`three_conditions`). A Markov chain with a doubly stochastic transition matrix
that is irreducible and aperiodic has the uniform distribution as its unique stationary
distribution, and its samples obey the uniform distribution asymptotically. -/
theorem isUniformSampler_of_doublyStochastic {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : Matrix S S ℝ} (hP : P ∈ doublyStochastic ℝ S) (hirr : P.IsIrreducible)
    (haper : Aperiodic P) :
    IsUniformSampler P := by
  have hP' := mem_doublyStochastic_iff_sum.1 hP
  have hrow : P ∈ Matrix.rowStochastic ℝ S :=
    Matrix.mem_rowStochastic_iff_sum.2 ⟨hP'.1, hP'.2.1⟩
  have hunif : MarkovChain.IsStationary P fun _ => 1 / (Fintype.card S : ℝ) :=
    ⟨fun _ => by positivity, by simp, vecMul_uniform_of_mem_doublyStochastic hP⟩
  have hprim := isPrimitive_of_aperiodic hP'.1 hirr haper
  refine ⟨hrow, hirr, haper, fun π h0 h1 => ⟨fun h s => ?_, fun h => ?_⟩, fun s t => ?_⟩
  · exact congrFun (MarkovChain.IsStationary.eq_of_isIrreducible hirr ⟨h0, h1, h⟩ hunif) s
  · rw [funext h]; exact hunif.2.2
  · exact MarkovChain.tendsto_pow_apply hrow hprim hunif s t

end Conditions

end Fosdick2018
