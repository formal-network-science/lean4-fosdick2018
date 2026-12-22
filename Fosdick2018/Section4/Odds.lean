module

public import Fosdick2018.Section1.StubMatching
public import Fosdick2018.Section4.Enumeration
public import Mathlib.Topology.Algebra.Order.Floor

/-! # Sections 1.2 and 4: self-loops and multiedges in the two uniform distributions -/

@[expose] public section

open Finset

namespace Fosdick2018

/-! ### The loopy multigraphs with a hub that has only self-loops -/

/-- The graph on a hub and the leaves `Fin n` in which the hub has `n / 2` self-loops and the leaves
are connected as in the graph `G`. -/
def vas_hubLoops {n : ℕ} (G : LoopyMultigraph (Fin n)) : LoopyMultigraph (Option (Fin n)) :=
  G.map (Sym2.map some) + Multiset.replicate (n / 2) s(none, none)

theorem vas_hubLoops_injective (n : ℕ) : Function.Injective (vas_hubLoops (n := n)) :=
  fun _ _ h => Multiset.map_injective (Sym2.map.injective (Option.some_injective _))
    (Multiset.add_left_inj.1 h)

theorem vas_degree_replicate {V : Type*} [DecidableEq V] (m : ℕ) (e : Sym2 V) (i : V) :
    degree (Multiset.replicate m e) i = m * e.toMultiset.count i := by
  simp [degree]

theorem vas_degree_map_some {n : ℕ} (G : LoopyMultigraph (Fin n)) (i : Option (Fin n)) :
    degree (G.map (Sym2.map some)) i = i.elim 0 (degree G) := by
  induction G using Multiset.induction_on with
  | empty => cases i <;> rfl
  | cons e G ih =>
    rw [Multiset.map_cons, degree_cons, ih]
    induction e with
    | h a b =>
      rw [Sym2.map_mk, count_toMultiset_mk]
      cases i <;> simp [count_toMultiset_mk]

/-- When the leaves are matched perfectly, their graph with the self-loops at the hub has the degree
sequence `{n, 1, …, 1}`. -/
theorem vas_hubLoops_mem {n : ℕ} (hn : Even n) {G : LoopyMultigraph (Fin n)}
    (hG : ∀ i, degree G i = 1) :
    vas_hubLoops G ∈ vertexSpace .loopyMultigraph (starDegrees n) := by
  refine mem_vertexSpace.2 ⟨fun i => ?_, allows_loopyMultigraph _⟩
  rw [vas_hubLoops, degree_add, vas_degree_map_some, vas_degree_replicate, count_toMultiset_mk]
  cases i with
  | none => simpa [starDegrees] using Nat.div_mul_cancel hn.two_dvd
  | some i => simp [starDegrees, hG]

theorem vas_not_allows_hubLoops {n : ℕ} (hn : 2 ≤ n) (G : LoopyMultigraph (Fin n)) :
    ¬ Kind.simple.Allows (vas_hubLoops G) := fun h =>
  (allows_simple.1 h).1 s(none, none) (Multiset.mem_add.2 (.inr
    (Multiset.mem_replicate.2 ⟨by omega, rfl⟩))) (Sym2.mk_isDiag_iff.2 rfl)

/-- There are at least `(n - 1)!!` vertex-labeled graphs with self-loops or multiedges and the
degree sequence `{n, 1, …, 1}`: one for each perfect matching of the leaves. -/
theorem vas_doubleFactorial_le_card {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) :
    (n - 1).doubleFactorial ≤
      #{G ∈ vertexSpace .loopyMultigraph (starDegrees n) | ¬ Kind.simple.Allows G} := by
  have h1 : (vertexSpace .loopyMultigraph fun _ : Fin n => 1 : Set (LoopyMultigraph (Fin n))) =
      matchings univ := by
    ext G
    simp [mem_matchings]
  have h3 := ncard_matchings (A := (univ : Finset (Fin n))) (by simpa using hn)
  rw [← h1, Set.ncard_coe_finset, card_univ, Fintype.card_fin] at h3
  rw [← h3]
  refine card_le_card_of_injOn vas_hubLoops (fun G hG => ?_) (vas_hubLoops_injective n).injOn
  exact mem_filter.2 ⟨vas_hubLoops_mem hn (mem_vertexSpace.1 hG).1, vas_not_allows_hubLoops h2 G⟩

/-! ### The growth of the double factorials -/

theorem vas_doubleFactorial_le (n : ℕ) : (2 * n - 1).doubleFactorial ≤ 2 ^ n * n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.doubleFactorial_add_one, pow_succ,
      Nat.factorial_succ]
    calc (2 * n + 1) * (2 * n - 1).doubleFactorial
        ≤ (2 * (n + 1)) * (2 ^ n * n.factorial) := Nat.mul_le_mul (by omega) ih
      _ = _ := by ring

theorem vas_factorial_le (m : ℕ) : m.factorial ≤ (2 * m - 1).doubleFactorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.doubleFactorial_add_one,
      Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

/-- For even `n` the quotient `(n - 1)!! / 2 ^ n` is as large as one likes. -/
theorem vas_exists_mul_two_pow_le (B : ℕ) :
    ∃ N, ∀ n ≥ N, Even n → B * 2 ^ n ≤ (n - 1).doubleFactorial := by
  have h := (FloorSemiring.tendsto_pow_div_factorial_atTop (4 : ℝ)).const_mul (B : ℝ)
  rw [mul_zero] at h
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 (h.eventually_le_const one_pos)
  refine ⟨2 * m₀, fun n hn he => ?_⟩
  obtain ⟨m, rfl⟩ := he.two_dvd
  have h1 := hm₀ m (by omega)
  rw [mul_div_assoc', div_le_one (by exact_mod_cast m.factorial_pos)] at h1
  rw [pow_mul]
  exact (by exact_mod_cast h1 : B * (2 ^ 2) ^ m ≤ m.factorial).trans (vas_factorial_le m)

/-- There is one simple vertex-labeled graph with the degree sequence `{n, 1, …, 1}`, the star. -/
theorem vas_card_vertexSpace_star (n : ℕ) : #(vertexSpace .simple (starDegrees n)) = 1 := by
  have h := enum_card_stubSpace_simple (k := starDegrees n)
  rw [mat_card_stubSpace_star, Fintype.prod_option] at h
  have h1 : (starDegrees n none).factorial * ∏ i, (starDegrees n (some i)).factorial =
      n.factorial := by simp [starDegrees]
  rw [h1] at h
  exact (Nat.eq_of_mul_eq_mul_left n.factorial_pos (by rw [mul_one]; exact h)).symm

/-- **Section 1.2** (`vastly_more_common`). For many degree sequences self-loops and multiedges are
vastly more common among the vertex-labeled than among the stub-labeled graphs: whatever the bound
`B`, for every large even `n` the odds of a graph with self-loops or multiedges against a simple
graph, under the degree sequence `{n, 1, …, 1}`, are at least `B` times as large in the uniform
distribution over the vertex-labeled graphs as in the one over the stub-labeled graphs. The
comparison is of the odds: for these degree sequences the proportion of the graphs with self-loops
or multiedges tends to one in both spaces. -/
theorem nonsimple_vastly_more_common (B : ℕ) :
    ∃ N, ∀ n ≥ N, Even n → 0 < #(vertexSpace .simple (starDegrees n)) ∧
      B * ((#{E ∈ stubSpace .loopyMultigraph (starDegrees n) |
            ¬ Kind.simple.Allows (unlabel E)} : ℝ) / #(stubSpace .simple (starDegrees n))) ≤
        (#{G ∈ vertexSpace .loopyMultigraph (starDegrees n) | ¬ Kind.simple.Allows G} : ℝ) /
          #(vertexSpace .simple (starDegrees n)) := by
  obtain ⟨N, hN⟩ := vas_exists_mul_two_pow_le B
  refine ⟨max N 2, fun n hn he => ⟨by rw [vas_card_vertexSpace_star]; exact one_pos, ?_⟩⟩
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [vas_card_vertexSpace_star, mat_card_stubSpace_star, Nat.cast_one, div_one]
  calc (B : ℝ) * (#{E ∈ stubSpace .loopyMultigraph (starDegrees n) |
          ¬ Kind.simple.Allows (unlabel E)} / n.factorial)
      ≤ B * 2 ^ n := by
        gcongr
        rw [div_le_iff₀ hf]
        have h1 := card_filter_le (stubSpace .loopyMultigraph (starDegrees n))
          fun E => ¬ Kind.simple.Allows (unlabel E)
        rw [card_stubSpace_loopyMultigraph (mat_sum_starDegrees n ▸ even_two_mul n),
          mat_sum_starDegrees] at h1
        exact_mod_cast h1.trans (vas_doubleFactorial_le n)
    _ ≤ (n - 1).doubleFactorial := by exact_mod_cast hN n (le_of_max_le_left hn) he
    _ ≤ _ := by exact_mod_cast vas_doubleFactorial_le_card he (le_of_max_le_right hn)

end Fosdick2018
