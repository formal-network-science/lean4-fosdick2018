module

public import Fosdick2018.Section2.Regular
public import Fosdick2018.Section2.Connected
public import Fosdick2018.Section2.Aperiodic
public import Fosdick2018.Section2.SwapChain

/-! # Algorithm 1 and Theorems 2.6 and 2.12: sampling stub-labeled graphs -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

section Walk

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Two stochastic matrices with the same entries off the diagonal are equal. -/
theorem eq_of_mem_rowStochastic_of_ne {P Q : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hQ : Q ∈ Matrix.rowStochastic ℝ S) (h : ∀ i j, i ≠ j → P i j = Q i j) : P = Q := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have h1 := (Matrix.mem_rowStochastic_iff_sum.1 hP).2 i
    have h2 := (Matrix.mem_rowStochastic_iff_sum.1 hQ).2 i
    rw [← add_sum_erase _ _ (mem_univ i)] at h1 h2
    rw [sum_congr rfl fun l hl => h i l (ne_of_mem_erase hl).symm] at h1
    linarith
  · exact h i j hij

omit [DecidableEq S] in
theorem randomWalk_mem_rowStochastic [DecidableEq S] {W : Matrix S S ℕ}
    (hW : ∀ i, 0 < ∑ j, W i j) : randomWalk W ∈ Matrix.rowStochastic ℝ S := by
  refine Matrix.mem_rowStochastic_iff_sum.2 ⟨randomWalk_nonneg W, fun i => ?_⟩
  simp only [randomWalk]
  rw [← sum_div, div_self]
  have : ((∑ j, W i j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (hW i).ne'
  exact_mod_cast this

/-- **Section 2.1** (`regular_connected_aperiodic`). A random walk on a regular directed graph that
is strongly connected and aperiodic is ergodic, with a uniform stationary distribution. -/
theorem isUniformSampler_randomWalk [Nonempty S] {W : Matrix S S ℕ} (hreg : IsRegularDigraph W)
    (hconn : StronglyConnected W) (haper : Aperiodic W) : IsUniformSampler (randomWalk W) := by
  obtain ⟨d, hd⟩ := hreg
  have hd0 : 0 < d := by
    by_contra h0
    have hW : W = 0 := by
      ext i j
      have := (hd i).1
      rw [Nat.eq_zero_of_not_pos h0, sum_eq_zero_iff] at this
      exact this j (mem_univ j)
    refine absurd (haper 2 fun n hn s hs => absurd hs ?_) (by norm_num)
    rw [hW, zero_pow hn.ne']
    exact lt_irrefl _
  exact isUniformSampler_of_doublyStochastic (randomWalk_mem_doublyStochastic hd0 hd)
    ((isIrreducible_randomWalk_iff fun s => (hd s).1 ▸ hd0).2 hconn)
    ((aperiodic_randomWalk_iff W).2 haper)

/-- The chain on a single state. -/
theorem isUniformSampler_of_card_eq_one (h : Fintype.card S = 1) {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) : IsUniformSampler P := by
  obtain ⟨s, hs⟩ := Fintype.card_eq_one_iff.1 h
  have : Nonempty S := ⟨s⟩
  have : Subsingleton S := ⟨fun a b => (hs a).trans (hs b).symm⟩
  have hP1 : P = 1 := eq_of_mem_rowStochastic_of_ne hP (one_mem _) fun i j hij =>
    absurd (Subsingleton.elim i j) hij
  subst hP1
  refine isUniformSampler_of_doublyStochastic (one_mem _) ?_ fun d hd => ?_
  · refine (Matrix.isIrreducible_iff_reflTransGen (fun i j => ?_) fun i => ⟨i, ?_⟩).2 fun i j => ?_
    · rw [Matrix.one_apply]; split_ifs <;> norm_num
    · rw [Matrix.one_apply_eq]; exact one_pos
    · rw [Subsingleton.elim i j]
  · exact Nat.dvd_one.1 (hd 1 one_pos s (by rw [pow_one, Matrix.one_apply_eq]; exact one_pos))

end Walk

/-- **Algorithm 1** (`alg_stub`). On any space `T` of stub-labeled graphs with at least two edges,
Algorithm 1 is the random walk on the graph of graphs. -/
theorem algorithm1_eq_randomWalk {T : Finset (LoopyMultigraph (Stub k))}
    (hT : T ⊆ stubSpace .loopyMultigraph k) (hM : 2 ≤ numEdges k) :
    algorithm1 T = randomWalk (graphOfGraphs T) := by
  have hcard : ∀ E : T, E.1.card = numEdges k := fun E =>
    (card_eq_numEdges (k := fun _ => 1) (mem_stubSpace.1 (hT E.2)).1).trans numEdges_one
  have hM' : (2 : ℝ) ≤ numEdges k := by exact_mod_cast hM
  have hrow : ∀ E : T, ∑ E', (graphOfGraphs T E E' : ℝ) = numEdges k * (numEdges k - 1) :=
    fun E => by
      have h := (regular_of_subset hT E).1
      have h' : ((∑ E', graphOfGraphs T E E' : ℕ) : ℝ) = (numEdges k * (numEdges k - 1) : ℕ) := by
        rw [h]
      push_cast [Nat.cast_sub (show 1 ≤ numEdges k by omega)] at h'
      exact h'
  have hW : ∀ i, 0 < ∑ j, graphOfGraphs T i j := fun i => by
    rw [(regular_of_subset hT i).1]
    exact Nat.mul_pos (by omega) (by omega)
  refine eq_of_mem_rowStochastic_of_ne
    (swapChain_mem_rowStochastic (fun _ _ _ _ _ _ _ => zero_le_one) fun _ _ _ _ _ _ _ => le_rfl)
    (randomWalk_mem_rowStochastic hW) fun E E' hne => ?_
  rw [randomWalk, hrow, graphOfGraphs_apply_of_ne hne]
  by_cases h : IsSwap (E : LoopyMultigraph (Stub k)) E'
  · rw [ite_eq_left h]
    obtain ⟨u, v, x, y, hle, heq⟩ := h
    rw [algorithm1, swapChain_apply_of_ne ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ hne hle heq,
      swapsTo_eq_one (mem_stubSpace.1 (hT E.2)).1 hle, hcard]
    norm_num
  · rw [ite_eq_right h, algorithm1, swapChain_apply_eq_zero hne h]
    norm_num

/-- **Section 2.3** (`stub_MCMC_any`). For any nonempty space `T` of stub-labeled graphs with degree
sequence `k` whose graph of graphs is strongly connected, Algorithm 1 samples uniformly from `T`. -/
theorem isUniformSampler_algorithm1 {T : Finset (LoopyMultigraph (Stub k))}
    (hT : T ⊆ stubSpace .loopyMultigraph k) (hne : T.Nonempty)
    (hconn : StronglyConnected (graphOfGraphs T)) : IsUniformSampler (algorithm1 T) := by
  have : Nonempty T := hne.to_subtype
  by_cases hM : 2 ≤ numEdges k
  · rw [algorithm1_eq_randomWalk hT hM]
    exact isUniformSampler_randomWalk ⟨_, regular_of_subset hT⟩ hconn
      (aperiodic_of_subset hT hM hne)
  · refine isUniformSampler_of_card_eq_one ?_
      (swapChain_mem_rowStochastic (fun _ _ _ _ _ _ _ => zero_le_one) fun _ _ _ _ _ _ _ => le_rfl)
    rw [Fintype.card_coe]
    exact card_eq_one_of_subset hT (by omega) hne

/-- **Theorem 2.6** (`stub_MCMC`). A random walk on the graph of stub-labeled loopy multigraphs is
ergodic and has a uniform stationary distribution, when the graphs have at least two edges.
`algorithm1`, which resamples a graph with fewer than two edges (a case that Algorithm 1 leaves
open), has this property for every degree sequence that has graphs. -/
theorem theorem2_6 (h : (stubSpace .loopyMultigraph k).Nonempty) :
    (2 ≤ numEdges k →
        IsUniformSampler (randomWalk (graphOfGraphs (stubSpace .loopyMultigraph k)))) ∧
      IsUniformSampler (algorithm1 (stubSpace .loopyMultigraph k)) := by
  have : Nonempty (stubSpace .loopyMultigraph k) := h.to_subtype
  have key : 2 ≤ numEdges k →
      IsUniformSampler (randomWalk (graphOfGraphs (stubSpace .loopyMultigraph k))) := fun hM =>
    isUniformSampler_randomWalk (lemma2_3 k) (lemma2_4 k) ((lemma2_5 h).1 hM)
  refine ⟨key, ?_⟩
  by_cases hM : 2 ≤ numEdges k
  · rw [algorithm1_eq_randomWalk subset_rfl hM]
    exact key hM
  · refine isUniformSampler_of_card_eq_one ?_
      (swapChain_mem_rowStochastic (fun _ _ _ _ _ _ _ => zero_le_one) fun _ _ _ _ _ _ _ => le_rfl)
    rw [Fintype.card_coe]
    exact (lemma2_5 h).2 (by omega)

/-- **Theorem 2.12** (`stub_MCMC_all`). A random walk on the graph of stub-labeled multigraphs or on
the graph of stub-labeled simple graphs is ergodic and has a uniform stationary distribution, when
the graphs have at least two edges. Algorithm 1 has this property for every degree sequence that has
such graphs. -/
theorem theorem2_12 {κ : Kind} (hκ : κ = .multigraph ∨ κ = .simple)
    (h : (stubSpace κ k).Nonempty) :
    (2 ≤ numEdges k → IsUniformSampler (randomWalk (graphOfGraphs (stubSpace κ k)))) ∧
      IsUniformSampler (algorithm1 (stubSpace κ k)) := by
  have : Nonempty (stubSpace κ k) := h.to_subtype
  have hreg : IsRegularDigraph (graphOfGraphs (stubSpace κ k)) := by
    rcases hκ with rfl | rfl
    · exact (lemma2_8 k).2
    · exact (lemma2_8 k).1
  have hconn : StronglyConnected (graphOfGraphs (stubSpace κ k)) := by
    rcases hκ with rfl | rfl
    · exact lemma2_10 k
    · exact lemma2_11 k
  have key : 2 ≤ numEdges k → IsUniformSampler (randomWalk (graphOfGraphs (stubSpace κ k))) :=
    fun hM => isUniformSampler_randomWalk hreg hconn ((lemma2_9 h).1 hM)
  refine ⟨key, ?_⟩
  by_cases hM : 2 ≤ numEdges k
  · rw [algorithm1_eq_randomWalk (stubSpace_subset κ k) hM]
    exact key hM
  · refine isUniformSampler_of_card_eq_one ?_
      (swapChain_mem_rowStochastic (fun _ _ _ _ _ _ _ => zero_le_one) fun _ _ _ _ _ _ _ => le_rfl)
    rw [Fintype.card_coe]
    exact (lemma2_9 h).2 (by omega)

end Fosdick2018
