module

public import Fosdick2018.Section3.OtherModels
public import Fosdick2018.Section5.Assortativity
public import Fosdick2018.Section5.Modularity

/-! # Section 5.3: modularity and the Chung–Lu model for other spaces of graphs -/

@[expose] public section

open Finset

namespace Fosdick2018

/-- **Section 5.3** (`expected_edges_generic_diag_stub`). Under the uniform distribution on
the stub-labeled graphs of a space without self-loops, the expected number of edges between two
vertices of the same degree `d` is `E[C_{d,d}]` divided by the number `n_d (n_d - 1) / 2` of pairs
of vertices of degree `d`, and not the paper's expression `E[C_{d,d}] / n_d²`. -/
theorem mean_weight_eq_degreeClassEdges_self_stub {V : Type*} [DecidableEq V] [Fintype V]
    {k : V → ℕ} {κ : Kind} (hκ : κ.loops = false) {i j : V} (hij : i ≠ j) (hk : k i = k j) :
    (∑ E ∈ stubSpace κ k, (weight (unlabel E) i j : ℝ)) / #(stubSpace κ k) =
      (∑ E ∈ stubSpace κ k, (degreeClassEdges k (unlabel E) (k i) (k i) : ℝ)) / #(stubSpace κ k) /
        (numOfDegree k (k i) * (numOfDegree k (k i) - 1) / 2) := by
  have h := oth_sum_weight_eq_of_exchangeable_self (k := k) (stubSpace κ k) unlabel
    (fun E hE l => Multiset.count_eq_zero.2 fun hl =>
      (mem_stubSpace.1 hE).2.1 hκ _ hl (Sym2.mk_isDiag_iff.2 rfl))
    (fun i j i' j' h1 h2 h3 h4 => by
      obtain ⟨π, hπ, rfl, rfl⟩ := oth_exists_perm h1 h2 h3 h4
      exact oth_sum_weight_unlabel_relabel κ hπ i j) hij hk
  have h1 : 1 < numOfDegree k (k i) := one_lt_card.2
    ⟨i, mem_filter.2 ⟨mem_univ _, rfl⟩, j, mem_filter.2 ⟨mem_univ _, hk.symm⟩, hij⟩
  have h2 : (1 : ℝ) < numOfDegree k (k i) := by exact_mod_cast h1
  have h3 : (numOfDegree k (k i) - 1 : ℝ) ≠ 0 := by linarith
  have h4 : (2 : ℝ) * ∑ E ∈ stubSpace κ k, (degreeClassEdges k (unlabel E) (k i) (k i) : ℝ) =
      numOfDegree k (k i) * (numOfDegree k (k i) - 1) *
        ∑ E ∈ stubSpace κ k, (weight (unlabel E) i j : ℝ) := by
    rw [← Nat.cast_pred (by omega)]
    exact_mod_cast h
  rw [eq_div_iff (by positivity), div_mul_eq_mul_div]
  congr 1
  linarith

/-- The value `k_i k_j / 2M` differs from the mean of the entry `A_ij` in the space of simple graphs
by at most a constant times `k_i k_j / M²`, and by at most `Δ k_i / 2M` more when `i = j`. The
bound is zero when one of the two degrees is, as both values are. -/
theorem vas_abs_mean_adjacency_sub_le {n : ℕ} {k : Fin n → ℕ} {Δ : ℕ} {C : ℝ}
    (hk : ∀ i, k i ≤ Δ) (hC : ∀ i j, i ≠ j →
      |(∑ G ∈ vertexSpace .simple k, (weight G i j : ℝ)) / #(vertexSpace .simple k) -
        k i * k j / (2 * numEdges k)| ≤ C / (numEdges k : ℝ) ^ 2) (i j : Fin n) :
    |(∑ G ∈ vertexSpace .simple k, (adjacency G i j : ℝ)) / #(vertexSpace .simple k) -
        k i * k j / (2 * numEdges k)| ≤
      |C| / (numEdges k : ℝ) ^ 2 * (k i * k j) +
        if i = j then (Δ * k i / (2 * numEdges k) : ℝ) else 0 := by
  by_cases hij : i = j
  · subst hij
    have h0 : ∑ G ∈ vertexSpace .simple k, (adjacency G i i : ℝ) = 0 := sum_eq_zero fun G hG => by
      rw [adjacency_of_allows_simple (mem_vertexSpace.1 hG).2, ite_eq_right fun h =>
        (allows_simple.1 (mem_vertexSpace.1 hG).2).1 _ h (Sym2.mk_isDiag_iff.2 rfl), Nat.cast_zero]
    have h1 : (k i : ℝ) ≤ Δ := by exact_mod_cast hk i
    rw [h0, zero_div, zero_sub, abs_neg, abs_of_nonneg (by positivity), ite_eq_left rfl]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    gcongr
  · rw [ite_eq_right hij, add_zero]
    have h1 : ∀ G : LoopyMultigraph (Fin n), adjacency G i j = weight G i j := fun G =>
      adjacency_of_ne G hij
    simp only [h1]
    by_cases h0 : k i * k j = 0
    · have h2 : ∑ G ∈ vertexSpace .simple k, (weight G i j : ℝ) = 0 := sum_eq_zero fun G hG => by
        have h3 := (mem_vertexSpace.1 hG).1
        rw [Nat.cast_eq_zero, weight, Multiset.count_eq_zero]
        intro h
        rcases Nat.mul_eq_zero.1 h0 with h4 | h4
        · exact (degree_pos_of_mem h).ne' ((h3 i).trans h4)
        · exact (degree_pos_of_mem (Sym2.eq_swap ▸ h)).ne' ((h3 j).trans h4)
      have h3 : (k i * k j : ℝ) = 0 := by exact_mod_cast h0
      rw [h2, h3]
      simp
    · have h2 : (1 : ℝ) ≤ k i * k j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      refine (hC i j hij).trans ((div_le_div_of_nonneg_right (le_abs_self C)
        (by positivity)).trans (le_mul_of_one_le_right (by positivity) h2))

/-- **Section 5.3** (`simple_modularity`). For bounded degree sequences equation (6) gives
asymptotically correct values for simple graphs: it differs from the modularity with the expected
numbers of edges in the space of simple graphs by at most a constant, which depends only on the
largest degree, divided by the number `M` of edges. The terms with `i = j`, whose expected value is
zero for simple graphs, are included. -/
theorem modularity_simple_asymptotic (Δ : ℕ) :
    ∃ C : ℝ, ∀ (n : ℕ) (k : Fin n → ℕ), (∀ i, k i ≤ Δ) → 0 < numEdges k →
      ∀ G ∈ vertexSpace .simple k, ∀ {β : Type} [DecidableEq β] (g : Fin n → β),
        |modularity k G g - 1 / (2 * numEdges k) * ∑ i, ∑ j, ((adjacency G i j : ℝ) -
            (∑ H ∈ vertexSpace .simple k, (adjacency H i j : ℝ)) / #(vertexSpace .simple k)) *
              if g i = g j then 1 else 0| ≤ C / numEdges k := by
  obtain ⟨C₀, hC₀⟩ := mean_weight_simple Δ
  refine ⟨2 * |C₀| + Δ / 2, fun n k hk hM G hG β _ g => ?_⟩
  have hM' : (0 : ℝ) < numEdges k := by exact_mod_cast hM
  have hsum : ∑ i, (k i : ℝ) = 2 * numEdges k := by
    have h1 := (mem_vertexSpace.1 hG).1
    have h2 := sum_degree G
    rw [card_eq_numEdges h1, sum_congr rfl fun i _ => h1 i] at h2
    exact_mod_cast h2
  have hterm := vas_abs_mean_adjacency_sub_le hk (hC₀ n k hk ⟨G, hG⟩)
  set e : Fin n → Fin n → ℝ := fun i j =>
    (∑ H ∈ vertexSpace .simple k, (adjacency H i j : ℝ)) / #(vertexSpace .simple k)
  have hdiff : modularity k G g - 1 / (2 * numEdges k) * ∑ i, ∑ j,
      ((adjacency G i j : ℝ) - e i j) * (if g i = g j then 1 else 0) =
      1 / (2 * numEdges k) * ∑ i, ∑ j,
        (e i j - k i * k j / (2 * numEdges k)) * if g i = g j then 1 else 0 := by
    rw [modularity, ← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hbound : |∑ i, ∑ j, (e i j - k i * k j / (2 * numEdges k)) *
      if g i = g j then 1 else 0| ≤ 4 * |C₀| + Δ := by
    calc _ ≤ ∑ i, ∑ j, |(e i j - k i * k j / (2 * numEdges k)) * if g i = g j then 1 else 0| :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, (|C₀| / (numEdges k : ℝ) ^ 2 * (k i * k j) +
            if i = j then (Δ * k i / (2 * numEdges k) : ℝ) else 0) := by
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => le_trans ?_ (hterm i j)
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (by split_ifs <;> simp)
      _ = |C₀| / (numEdges k : ℝ) ^ 2 * ((2 * numEdges k) * (2 * numEdges k)) +
            Δ * (2 * numEdges k) / (2 * numEdges k) := by
          simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum, ← sum_mul,
            ← sum_div, hsum]
      _ = 4 * |C₀| + Δ := by field_simp; ring
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ 1 / (2 * (numEdges k : ℝ)) * (4 * |C₀| + Δ) := by gcongr
    _ = _ := by field_simp; ring

/-- **Section 5.3, footnote** (`chung_lu_other_spaces`). For other spaces the Chung–Lu model cannot
be used, although `k_i k_j ≤ ∑ k_l` for all `i` and `j`: with the degree sequence `{2,2,1,1}` its
value for the two vertices of degree one is `1/6`, and the expected number of edges between them is
`1/3` over the vertex-labeled loopy multigraphs and `0` over the simple graphs. Over the
stub-labeled loopy multigraphs it is `1/5`. -/
theorem chungLu_other_spaces :
    (∀ i j, ![2, 2, 1, 1] i * ![2, 2, 1, 1] j ≤ ∑ l, ![2, 2, 1, 1] l) ∧
      ((![2, 2, 1, 1] : Fin 4 → ℕ) 2 : ℝ) * (![2, 2, 1, 1] : Fin 4 → ℕ) 3 /
        (2 * numEdges ![2, 2, 1, 1]) = 1 / 6 ∧
      (∑ G ∈ vertexSpace .loopyMultigraph ![2, 2, 1, 1], (weight G 2 3 : ℝ)) /
        #(vertexSpace .loopyMultigraph ![2, 2, 1, 1]) = 1 / 3 ∧
      (∑ G ∈ vertexSpace .simple ![2, 2, 1, 1], (weight G 2 3 : ℝ)) /
        #(vertexSpace .simple ![2, 2, 1, 1]) = 0 ∧
      (∑ E ∈ stubSpace .loopyMultigraph ![2, 2, 1, 1], (weight (unlabel E) 2 3 : ℝ)) /
        #(stubSpace .loopyMultigraph ![2, 2, 1, 1]) = 1 / 5 := by
  have hM : numEdges ![2, 2, 1, 1] = 3 := by decide
  have h1 : #(vertexSpace .loopyMultigraph ![2, 2, 1, 1]) = 6 ∧
      ∑ G ∈ vertexSpace .loopyMultigraph ![2, 2, 1, 1], weight G 2 3 = 2 := by
    rw [vertexSpace_loopyMultigraph_eq]; decide +kernel
  have h2 : ∑ G ∈ vertexSpace .simple ![2, 2, 1, 1], weight G 2 3 = 0 := by
    rw [vertexSpace_eq_filter]; decide +kernel
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · rw [hM]
    norm_num [Matrix.cons_val]
  · rw [← Nat.cast_sum, h1.1, h1.2]
    norm_num
  · rw [← Nat.cast_sum, h2, Nat.cast_zero, zero_div]
  · have h := stubExpectation_adjacency (k := ![2, 2, 1, 1]) (by decide) 2 3
    simp only [stubExpectation, adjacency_of_ne _ h23, hM, ite_eq_right h23] at h
    rw [h]
    simp
    norm_num

end Fosdick2018
