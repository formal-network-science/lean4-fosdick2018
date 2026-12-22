module

public import Fosdick2018.Basic.Algebra.BigOperators
public import Fosdick2018.Graph.Adjacency
public import Fosdick2018.Section1.Asymptotics
public import Fosdick2018.Section1.Figure1
public import Fosdick2018.External.Rao1996.Directed
public import Fosdick2018.Section3.TriangleSearch

/-! # Sections 3.2 to 3.4: directed graphs, weights and other distributions -/

@[expose] public section

open Finset

namespace Fosdick2018

/-! ### Directed graphs -/

section Directed

variable {V : Type*} [DecidableEq V]

/-- The out-degree of a vertex in a set of directed edges. -/
def outDegree (D : Finset (V × V)) (i : V) : ℕ := #{e ∈ D | e.1 = i}

/-- The in-degree of a vertex in a set of directed edges. -/
def inDegree (D : Finset (V × V)) (i : V) : ℕ := #{e ∈ D | e.2 = i}

/-- **Section 3.2** (`directed_sums`). The sum of the in-degrees of a directed graph equals the sum
of its out-degrees. -/
theorem sum_inDegree_eq_sum_outDegree [Fintype V] (D : Finset (V × V)) :
    ∑ i, inDegree D i = ∑ i, outDegree D i := by
  simp only [inDegree, outDegree]
  rw [← card_eq_sum_card_fiberwise fun e _ => mem_coe.2 (mem_univ e.2),
    ← card_eq_sum_card_fiberwise fun e _ => mem_coe.2 (mem_univ e.1)]

/-- The directed double edge swap `(u → v), (x → y) ⇝ (u → y), (x → v)` between simple directed
graphs, without self-loops or repeated edges. -/
def IsDirectedSwap (D D' : Finset (V × V)) : Prop :=
  ∃ u v x y, (u, v) ∈ D ∧ (x, y) ∈ D ∧ (u, v) ≠ (x, y) ∧ (u, y) ∉ D ∧ (x, v) ∉ D ∧ u ≠ y ∧ x ≠ v ∧
    D' = (D \ {(u, v), (x, y)}) ∪ {(u, y), (x, v)}

/-- The directed triangle reversal, which reverses the direction of a three-edge cycle, without
creating a repeated edge. -/
def IsTriangleReversal (D D' : Finset (V × V)) : Prop :=
  ∃ u v w, u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ (u, v) ∈ D ∧ (v, w) ∈ D ∧ (w, u) ∈ D ∧
    (v, u) ∉ D ∧ (w, v) ∉ D ∧ (u, w) ∉ D ∧
    D' = (D \ {(u, v), (v, w), (w, u)}) ∪ {(v, u), (w, v), (u, w)}

/-- **Section 3.2** (`directed_triangle`). Directed double edge swaps do not connect the simple
directed graphs with given in- and out-degrees, and a directed triangle reversal is needed: on three
vertices, the two directed cycles have all in- and out-degrees equal to one, no swap applies to
them, and the reversal transforms one into the other. -/
theorem directed_triangle :
    let C : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2), (2, 0)}
    let C' : Finset (Fin 3 × Fin 3) := {(1, 0), (2, 1), (0, 2)}
    (∀ i, outDegree C i = 1 ∧ inDegree C i = 1) ∧ (∀ i, outDegree C' i = 1 ∧ inDegree C' i = 1) ∧
      (∀ D, ¬ IsDirectedSwap C D) ∧ (∀ D, ¬ IsDirectedSwap C' D) ∧ IsTriangleReversal C C' := by
  intro C C'
  have h : ∀ u v x y, ¬ ((u, v) ∈ C ∧ (x, y) ∈ C ∧ (u, v) ≠ (x, y) ∧ (u, y) ∉ C ∧ (x, v) ∉ C ∧
      u ≠ y ∧ x ≠ v) := by decide
  have h' : ∀ u v x y, ¬ ((u, v) ∈ C' ∧ (x, y) ∈ C' ∧ (u, v) ≠ (x, y) ∧ (u, y) ∉ C' ∧
      (x, v) ∉ C' ∧ u ≠ y ∧ x ≠ v) := by decide
  refine ⟨by decide, by decide, ?_, ?_, 0, 1, 2, by decide⟩
  · rintro D ⟨u, v, x, y, h1, h2, h3, h4, h5, h6, h7, -⟩
    exact h u v x y ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · rintro D ⟨u, v, x, y, h1, h2, h3, h4, h5, h6, h7, -⟩
    exact h' u v x y ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- **Section 3.2** (`directed_connected`). With directed triangle reversals, directed double edge
swaps transform any simple directed graph into any other with the same out- and in-degrees (Kleitman
and Wang 1973, Rao, Jana and Bandyopadhyay 1996, LaMar 2011). The proof is an argument of this
formalization (`External/Rao1996`). -/
theorem directed_connected {D D' : Finset (V × V)} (hD : ∀ a, (a, a) ∉ D) (hD' : ∀ a, (a, a) ∉ D')
    (hout : ∀ i, outDegree D i = outDegree D' i) (hin : ∀ i, inDegree D i = inDegree D' i) :
    Relation.ReflTransGen (fun A B => IsDirectedSwap A B ∨ IsTriangleReversal A B) D D' :=
  External.Rao1996.switching_reversal_connected hD hD' hout hin

end Directed

/-! ### Edge weights -/

/-- **Section 3.3** (`weighted_swap`). A double edge swap `(u,v), (x,y) ⇝ (u,x), (v,y)` of two edges
on four vertices, with different weights `a` and `b`, does not preserve the total weights of the
vertices when the weights are assigned to the two new edges, in either order. -/
theorem weighted_swap {a b : ℝ} (hab : a ≠ b) :
    let strength (w₁ w₂ : ℝ) (e₁ e₂ : Finset (Fin 4)) (i : Fin 4) : ℝ :=
      (if i ∈ e₁ then w₁ else 0) + if i ∈ e₂ then w₂ else 0
    strength a b {0, 2} {1, 3} ≠ strength a b {0, 1} {2, 3} ∧
      strength b a {0, 2} {1, 3} ≠ strength a b {0, 1} {2, 3} := by
  intro strength
  constructor
  · intro h
    have h1 := congrFun h 1
    simp [strength] at h1
    exact hab h1.symm
  · intro h
    have h1 := congrFun h 0
    simp [strength] at h1
    exact hab h1.symm

/-! ### The Chung–Lu model -/

section ChungLu

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The probability that the Chung–Lu model with the expected degrees `d` gives to the set of edges
`E`, where each unordered pair `{i,j}`, `i = j` included, is an edge independently with probability
`d_i d_j / ∑ d_l`. -/
noncomputable def chungLuProb (d : V → ℝ) (E : Finset (Sym2 V)) : ℝ :=
  ∏ e, if e ∈ E then (e.toMultiset.map d).prod / ∑ l, d l
    else 1 - (e.toMultiset.map d).prod / ∑ l, d l

/-- **Section 3.4** (`chung_lu`). When `d_i d_j ≤ ∑ d_l` for all `i` and `j`, this is a probability
distribution, under which the vertex `i` has the expected degree `d_i`, a self-loop counted
once. -/
theorem chungLu_expected_degree {d : V → ℝ} (h0 : ∀ i, 0 ≤ d i) (hpos : 0 < ∑ l, d l)
    (h1 : ∀ i j, d i * d j ≤ ∑ l, d l) :
    (∀ E, 0 ≤ chungLuProb d E) ∧ ∑ E, chungLuProb d E = 1 ∧
      ∀ i, ∑ E, chungLuProb d E * #{e ∈ E | i ∈ e} = d i := by
  refine ⟨fun E => prod_nonneg fun e _ => ?_, sum_prod_ite_mem_one_sub _, fun i => ?_⟩
  · induction e with
    | h i j =>
      have h2 : (s(i, j).toMultiset.map d).prod = d i * d j := by simp [Sym2.toMultiset]
      rw [h2]
      split_ifs
      · exact div_nonneg (mul_nonneg (h0 i) (h0 j)) hpos.le
      · rw [sub_nonneg, div_le_one hpos]
        exact h1 i j
  · have h2 : ∀ E : Finset (Sym2 V), (#{e ∈ E | i ∈ e} : ℝ) =
        ∑ j, if s(i, j) ∈ E then 1 else 0 := by
      intro E
      rw [sum_boole]
      congr 1
      symm
      refine card_bij (fun j _ => s(i, j)) (fun j hj => ?_) (fun j _ l _ h => ?_) fun e he => ?_
      · exact mem_filter.2 ⟨(mem_filter.1 hj).2, Sym2.mem_mk_left i j⟩
      · exact Sym2.congr_right.1 h
      · obtain ⟨he, hi⟩ := mem_filter.1 he
        obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.1 hi
        exact ⟨j, mem_filter.2 ⟨mem_univ _, he⟩, rfl⟩
    simp only [h2, mul_sum]
    rw [sum_comm]
    refine (sum_congr rfl fun j _ => sum_prod_ite_mem_one_sub_mul _ s(i, j)).trans ?_
    have h3 : ∀ j, ((s(i, j) : Sym2 V).toMultiset.map d).prod = d i * d j := fun j => by
      simp [Sym2.toMultiset]
    simp only [h3, ← sum_div, ← mul_sum]
    field_simp

/-- **Section 5.3, footnote** (`chung_lu_edge`). The expected number of edges between `i` and `j` in
the Chung–Lu model is `d_i d_j / ∑ d_l`, also for `i = j`. The condition of the footnote is
what makes the weights probabilities (`chungLu_expected_degree`). The footnote says that the
expectation over the stub-labeled loopy multigraphs is identical, but that one is
`k_i k_j / (2M - 1)` for `i ≠ j` (`stubExpectation_adjacency`). -/
theorem chungLu_expected_edge (d : V → ℝ) (i j : V) :
    ∑ E, chungLuProb d E * (if s(i, j) ∈ E then 1 else 0) = d i * d j / ∑ l, d l := by
  exact (sum_prod_ite_mem_one_sub_mul _ s(i, j)).trans (by simp [Sym2.toMultiset])

end ChungLu

/-! ### The erased configuration model -/

section Erased

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-- The simple graph that remains when all self-loops and all repeated edges are removed. -/
def erased (G : LoopyMultigraph V) : LoopyMultigraph V := (G.dedup).filter fun e => ¬ e.IsDiag

omit [Fintype V] in
/-- **Section 3.4** (`erased_simple`). Removing the self-loops and the multiedges leaves a simple
graph. -/
theorem allows_erased (G : LoopyMultigraph V) : Kind.simple.Allows (erased G) :=
  allows_simple.2 ⟨fun _ he => (Multiset.mem_filter.1 he).2, (Multiset.nodup_dedup G).filter _⟩

omit [Fintype V] in
theorem oth_erased_le (G : LoopyMultigraph V) : erased G ≤ G :=
  (Multiset.filter_le _ _).trans (Multiset.dedup_le G)

/-- **Section 3.4** (`erased_degrees`). Deleting an edge necessarily changes the degree sequence:
the erased graph has the same degrees only when the graph was simple. -/
theorem degree_erased_eq_iff (G : LoopyMultigraph V) :
    (∀ i, degree (erased G) i = degree G i) ↔ Kind.simple.Allows G := by
  constructor
  · intro h
    have h1 := sum_degree (erased G)
    rw [sum_congr rfl fun i _ => h i, sum_degree] at h1
    rw [← Multiset.eq_of_le_of_card_le (oth_erased_le G) (by omega)]
    exact allows_erased G
  · intro h i
    obtain ⟨h1, h2⟩ := allows_simple.1 h
    rw [erased, h2.dedup, Multiset.filter_eq_self.2 h1]

/-- The self-loops and the pairs of parallel edges bound the number of deleted edges. -/
theorem oth_card_sub_card_erased_le (G : LoopyMultigraph V) :
    G.card ≤ (erased G).card + (∑ i, weight G i i +
      ∑ i, ∑ j, if i = j then 0 else weight G i j * (weight G i j - 1)) := by
  have hdiag : ∑ i, weight G i i = ∑ e : Sym2 V, if e.IsDiag then G.count e else 0 := by
    have h1 : ∑ e ∈ univ.image Sym2.diag, (if e.IsDiag then G.count e else 0) =
        ∑ i, weight G i i := by
      rw [sum_image fun i _ j _ h => Sym2.diag_injective h]
      exact sum_congr rfl fun i _ => ite_eq_left (Sym2.diag_isDiag i)
    rw [← h1]
    refine sum_subset (subset_univ _) fun e _ he => ite_eq_right fun hd => he ?_
    induction e with
    | h i j => exact mem_image.2 ⟨i, mem_univ _, by rw [Sym2.mk_isDiag_iff.1 hd]; rfl⟩
  have hpair : ∀ F : Sym2 V → ℕ, ∑ e, F e ≤ ∑ i, ∑ j, F s(i, j) := by
    intro F
    have hout : ∀ e : Sym2 V, s((Quot.out e).1, (Quot.out e).2) = e := fun e => Quot.out_eq e
    have hinj : Function.Injective (Quot.out : Sym2 V → V × V) := fun e f h => by
      rw [← hout e, h, hout f]
    rw [← Fintype.sum_prod_type' fun i j => F s(i, j)]
    calc ∑ e, F e = ∑ p ∈ univ.image (Quot.out : Sym2 V → V × V), F s(p.1, p.2) := by
          rw [sum_image fun _ _ _ _ h => hinj h]
          exact sum_congr rfl fun e _ => by rw [hout]
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have h2 := hpair fun e => if e.IsDiag then 0 else G.count e * (G.count e - 1)
  simp only [Sym2.mk_isDiag_iff] at h2
  refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add_left h2 _) _)
  rw [hdiag, ← Multiset.sum_count_eq_card (s := univ) (m := G) fun _ _ => mem_univ _,
    ← Multiset.sum_count_eq_card (s := univ) (m := erased G) fun _ _ => mem_univ _,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [erased, Multiset.count_filter, Multiset.count_dedup]
  by_cases hd : e.IsDiag
  · simp [hd]
  · by_cases he : e ∈ G
    · have h3 := Multiset.count_pos.2 he
      have h4 : G.count e - 1 ≤ G.count e * (G.count e - 1) := Nat.le_mul_of_pos_left _ h3
      simp only [hd, he, not_false_eq_true, ite_true, ite_false]
      omega
    · simp [Multiset.count_eq_zero_of_notMem he]

/-- Two parallel edges use different stubs at both of their ends. -/
theorem oth_weight_mul_weight_sub_one_le {E : LoopyMultigraph (Stub k)} (hE : ∀ s, degree E s = 1)
    {i j : V} (hij : i ≠ j) :
    weight (unlabel E) i j * (weight (unlabel E) i j - 1) ≤
      ∑ p : Fin (k i) × Fin (k j), ∑ q : Fin (k i) × Fin (k j),
        if p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ s(⟨i, p.1⟩, ⟨j, p.2⟩) ∈ E ∧ s(⟨i, q.1⟩, ⟨j, q.2⟩) ∈ E
          then 1 else 0 := by
  set X : Fin (k i) × Fin (k j) → ℕ := fun p => if s(⟨i, p.1⟩, ⟨j, p.2⟩) ∈ E then 1 else 0 with hX
  have hw : weight (unlabel E) i j = ∑ p, X p := by
    rw [← adjacency_of_ne _ hij, adjacency_unlabel, Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [adjacency_of_ne _ (by simp [hij])]
    simp only [hX]
    split_ifs with h
    · exact weight_eq_one hE h
    · exact Multiset.count_eq_zero_of_notMem h
  have h1 : ∀ p q, X p * X q ≤ (if p = q then X p else 0) +
      if p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ s(⟨i, p.1⟩, ⟨j, p.2⟩) ∈ E ∧ s(⟨i, q.1⟩, ⟨j, q.2⟩) ∈ E
        then 1 else 0 := by
    rintro ⟨p1, p2⟩ ⟨q1, q2⟩
    by_cases hp : s(⟨i, p1⟩, ⟨j, p2⟩) ∈ E
    · by_cases hq : s(⟨i, q1⟩, ⟨j, q2⟩) ∈ E
      · by_cases h1 : p1 = q1
        · subst h1
          have := eq_of_mem_of_degree_eq_one hE hp hq (Sym2.mem_mk_left _ _)
          have h2 : p2 = q2 := by simpa [eq_comm] using Sym2.congr_right.1 this
          subst h2
          simp [hX, hp]
        · by_cases h2 : p2 = q2
          · subst h2
            have := eq_of_mem_of_degree_eq_one hE (Sym2.eq_swap ▸ hp) hq (Sym2.mem_mk_right _ _)
            rw [Sym2.eq_swap] at this
            exact absurd (by simpa [eq_comm] using Sym2.congr_right.1 this) h1
          · simp [h1, h2, hp, hq, hX]
      · simp [hX, hq]
    · simp [hX, hp]
  have h2 : (∑ p, X p) * ∑ p, X p ≤ ∑ p, X p + ∑ p : Fin (k i) × Fin (k j),
      ∑ q : Fin (k i) × Fin (k j),
        if p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ s(⟨i, p.1⟩, ⟨j, p.2⟩) ∈ E ∧ s(⟨i, q.1⟩, ⟨j, q.2⟩) ∈ E
          then 1 else 0 := by
    rw [sum_mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    refine (sum_le_sum fun q _ => h1 p q).trans ?_
    rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ p)]
  rw [hw, Nat.mul_sub_one]
  omega

/-- **Section 3.4** (`erased_deletions`). For bounded degree sequences there are only `O(1)`
deletions: the expected number of the edges that the erased configuration model deletes has a bound
that depends only on the largest degree. The paper cites Molloy and Reed 1995; the proof here adds
the expected numbers of self-loops and of pairs of parallel edges. -/
theorem expected_deletions_le (Δ : ℕ) :
    ∃ C : ℝ, ∀ (n : ℕ) (k : Fin n → ℕ), (∀ i, k i ≤ Δ) → Even (∑ i, k i) →
      (∑ E ∈ stubSpace .loopyMultigraph k,
          ((unlabel E).card - (erased (unlabel E)).card : ℝ)) /
        #(stubSpace .loopyMultigraph k) ≤ C := by
  refine ⟨1 + Δ + 6 * Δ ^ 2, fun n k hk heven => ?_⟩
  have hC : (0 : ℝ) ≤ 1 + Δ + 6 * Δ ^ 2 := by positivity
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hC ?_
  set N : ℝ := ((#(stubSpace .loopyMultigraph k) : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hcard : ∀ E ∈ stubSpace .loopyMultigraph k, 2 * (unlabel E).card = ∑ i, k i := by
    intro E hE
    rw [← sum_degree]
    exact sum_congr rfl fun i _ => degree_unlabel_of_forall_eq_one (mem_stubSpace.1 hE).1 i
  have hΔ : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  by_cases hS : ∑ i, k i < 4
  · -- At most one edge.
    calc ∑ E ∈ stubSpace .loopyMultigraph k,
          ((unlabel E).card - (erased (unlabel E)).card : ℝ)
        ≤ ∑ E ∈ stubSpace .loopyMultigraph k, (1 : ℝ) := by
          refine sum_le_sum fun E hE => ?_
          have h1 : (unlabel E).card ≤ 1 := by
            have := hcard E hE
            obtain ⟨m, hm⟩ := heven
            omega
          have h2 : ((unlabel E).card : ℝ) ≤ 1 := by exact_mod_cast h1
          have h3 : (0 : ℝ) ≤ (erased (unlabel E)).card := Nat.cast_nonneg _
          linarith
      _ = 1 * N := by rw [sum_const, nsmul_eq_mul, mul_one, one_mul]
      _ ≤ (1 + Δ + 6 * Δ ^ 2) * N := by gcongr; nlinarith
  push Not at hS
  set S : ℝ := ((∑ i, k i : ℕ) : ℝ) with hSdef
  have hS4 : 4 ≤ S := by rw [hSdef]; exact_mod_cast hS
  have hSsum : ∑ i, (k i : ℝ) = S := by rw [hSdef]; push_cast; rfl
  -- The expected number of self-loops.
  have hloops : ∑ E ∈ stubSpace .loopyMultigraph k, ∑ i, (weight (unlabel E) i i : ℝ) ≤ Δ * N := by
    have h1 : ∀ i, ∑ E ∈ stubSpace .loopyMultigraph k, (weight (unlabel E) i i : ℝ) ≤
        Δ * k i * (N / (S - 1)) / 2 := by
      intro i
      have h2 : ∀ E : LoopyMultigraph (Stub k), (weight (unlabel E) i i : ℝ) =
          (∑ p : Fin (k i), ∑ q : Fin (k i), (adjacency E ⟨i, p⟩ ⟨i, q⟩ : ℝ)) / 2 := by
        intro E
        have h3 := adjacency_unlabel E i i
        rw [adjacency_self] at h3
        have h4 : (2 : ℝ) * weight (unlabel E) i i =
            ∑ p : Fin (k i), ∑ q : Fin (k i), (adjacency E ⟨i, p⟩ ⟨i, q⟩ : ℝ) := by
          exact_mod_cast h3
        linarith
      simp only [h2]
      rw [← sum_div, sum_comm]
      gcongr
      calc _ ≤ ∑ p : Fin (k i), ∑ q : Fin (k i), N / (S - 1) := by
            refine sum_le_sum fun p _ => ?_
            rw [sum_comm]
            refine sum_le_sum fun q _ => ?_
            rw [sum_adjacency_stubSpace]
            have : 0 ≤ S - 1 := by linarith
            gcongr
            split_ifs
            · exact hN0
            · exact le_rfl
        _ = k i * k i * (N / (S - 1)) := by simp; ring
        _ ≤ Δ * k i * (N / (S - 1)) := by
            have : 0 ≤ N / (S - 1) := div_nonneg hN0 (by linarith)
            gcongr
            exact hk i
    rw [sum_comm]
    refine (sum_le_sum fun i _ => h1 i).trans ?_
    rw [← sum_div, ← sum_mul, ← mul_sum, hSsum]
    have h5 : S * (N / (S - 1)) ≤ 2 * N := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith
  -- The expected number of pairs of parallel edges.
  have hpairs : ∑ E ∈ stubSpace .loopyMultigraph k, ∑ i, ∑ j, (if i = j then (0 : ℝ) else
      (weight (unlabel E) i j * (weight (unlabel E) i j - 1) : ℕ)) ≤ 6 * Δ ^ 2 * N := by
    have h1 : ∀ i j, ∑ E ∈ stubSpace .loopyMultigraph k, (if i = j then (0 : ℝ) else
        (weight (unlabel E) i j * (weight (unlabel E) i j - 1) : ℕ)) ≤
        (Δ * k i) * (Δ * k j) * (N / ((S - 1) * (S - 3))) := by
      intro i j
      have hD : 0 ≤ N / ((S - 1) * (S - 3)) :=
        div_nonneg hN0 (mul_nonneg (by linarith) (by linarith))
      by_cases hij : i = j
      · simp only [hij, ite_true, sum_const_zero]
        positivity
      simp only [hij, ite_false]
      calc _ ≤ ∑ E ∈ stubSpace .loopyMultigraph k,
            ∑ p : Fin (k i) × Fin (k j), ∑ q : Fin (k i) × Fin (k j),
              (if p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ s(⟨i, p.1⟩, ⟨j, p.2⟩) ∈ E ∧
                s(⟨i, q.1⟩, ⟨j, q.2⟩) ∈ E then (1 : ℝ) else 0) := by
            refine sum_le_sum fun E hE => ?_
            exact_mod_cast oth_weight_mul_weight_sub_one_le (mem_stubSpace.1 hE).1 hij
        _ = ∑ p : Fin (k i) × Fin (k j), ∑ q : Fin (k i) × Fin (k j),
            ∑ E ∈ stubSpace .loopyMultigraph k,
              (if p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ s(⟨i, p.1⟩, ⟨j, p.2⟩) ∈ E ∧
                s(⟨i, q.1⟩, ⟨j, q.2⟩) ∈ E then (1 : ℝ) else 0) := by
            rw [sum_comm]; exact sum_congr rfl fun p _ => sum_comm
        _ ≤ ∑ p : Fin (k i) × Fin (k j), ∑ q : Fin (k i) × Fin (k j),
            N / ((S - 1) * (S - 3)) := by
            refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
            by_cases hpq : p.1 ≠ q.1 ∧ p.2 ≠ q.2
            · simp only [hpq.1, hpq.2, ne_eq, not_false_eq_true, true_and, sum_boole]
              have h2 := card_stubSpace_mem_mem (k := k) (a := ⟨i, p.1⟩) (b := ⟨j, p.2⟩)
                (c := ⟨i, q.1⟩) (d := ⟨j, q.2⟩) (by simp [hij, Ne.symm hij, hpq])
              rw [le_div_iff₀ (mul_pos (by linarith) (by linarith)), hN, ← h2]
              push_cast [Nat.cast_sub (show 1 ≤ ∑ i, k i by omega),
                Nat.cast_sub (show 3 ≤ ∑ i, k i by omega)]
              rw [hSsum]
            · refine le_trans (le_of_eq (sum_eq_zero fun E _ => ite_eq_right fun h => hpq ?_)) hD
              exact ⟨h.1, h.2.1⟩
        _ = (k i * k i) * (k j * k j) * (N / ((S - 1) * (S - 3))) := by simp; ring
        _ ≤ (Δ * k i) * (Δ * k j) * (N / ((S - 1) * (S - 3))) := by
            gcongr
            · exact hk i
            · exact hk j
    rw [sum_comm]
    refine (sum_le_sum fun i _ => ?_).trans (b := ∑ i, ∑ j,
      (Δ * k i : ℝ) * (Δ * k j) * (N / ((S - 1) * (S - 3)))) ?_
    · rw [sum_comm]
      exact sum_le_sum fun j _ => h1 i j
    · simp only [← sum_mul, ← mul_sum, hSsum]
      rw [mul_div_assoc', div_le_iff₀ (mul_pos (by linarith) (by linarith))]
      have h3 : S * S ≤ 6 * ((S - 1) * (S - 3)) := by nlinarith
      have h4 : 0 ≤ Δ ^ 2 * N := by positivity
      nlinarith
  calc ∑ E ∈ stubSpace .loopyMultigraph k, ((unlabel E).card - (erased (unlabel E)).card : ℝ)
      ≤ ∑ E ∈ stubSpace .loopyMultigraph k, (∑ i, (weight (unlabel E) i i : ℝ) +
          ∑ i, ∑ j, (if i = j then (0 : ℝ) else
            (weight (unlabel E) i j * (weight (unlabel E) i j - 1) : ℕ))) := by
        refine sum_le_sum fun E _ => ?_
        rw [sub_le_iff_le_add']
        exact_mod_cast oth_card_sub_card_erased_le (unlabel E)
    _ ≤ Δ * N + 6 * Δ ^ 2 * N := by
        rw [sum_add_distrib]
        exact add_le_add hloops hpairs
    _ ≤ (1 + Δ + 6 * Δ ^ 2) * N := by nlinarith

end Erased

/-! ### Degree-degree matrices -/

section DegreeDegree

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The entry `C_{d,d'}` of the degree-degree matrix: the number of edges between vertices of degree
`d` and vertices of degree `d'`. -/
def degreeMatrix (G : LoopyMultigraph V) (d d' : ℕ) : ℕ :=
  weight (G.map (Sym2.map (degree G))) d d'

/-- **Section 3.4, footnote** (`degree_matrix`). The degree-degree matrix gives the number `n_d` of
vertices of each degree `d ≥ 1`: `d n_d = ∑_{d'} C_{d,d'} + C_{d,d}`. The number of vertices of
degree zero is not determined by it (`degreeMatrix_zero`). -/
theorem degreeMatrix_row (G : LoopyMultigraph V) (d : ℕ) :
    d * #{i | degree G i = d} =
      ∑ d' ∈ range (2 * G.card + 1), degreeMatrix G d d' + degreeMatrix G d d := by
  have hle : ∀ i, degree G i ∈ range (2 * G.card + 1) := fun i => by
    rw [mem_range, ← sum_degree G]
    exact Nat.lt_succ_of_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  have h1 : d * #{i | degree G i = d} =
      ∑ d' ∈ range (2 * G.card + 1), adjacency (G.map (Sym2.map (degree G))) d d' := by
    simp only [← sum_adjacency_map]
    rw [sum_comm, card_filter, mul_sum, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [sum_fiberwise_of_maps_to fun j _ => hle j, sum_adjacency, h, mul_one]
    · rfl
  have h2 : ∀ d', adjacency (G.map (Sym2.map (degree G))) d d' =
      degreeMatrix G d d' + if d = d' then degreeMatrix G d d else 0 := fun d' => by
    rw [adjacency]
    split_ifs with h
    · subst h; rw [degreeMatrix, two_mul]
    · rfl
  rw [h1, sum_congr rfl fun d' _ => h2 d', sum_add_distrib, sum_ite_eq]
  split_ifs with h
  · rfl
  · have h3 := sum_adjacency_map (degree G) G d d
    rw [filter_false_of_mem fun i _ (hi : degree G i = d) => h (hi ▸ hle i), sum_empty,
      adjacency_self] at h3
    rw [degreeMatrix]
    omega

/-- **Section 3.4, footnote** (`degree_matrix_zero`). Two graphs with different numbers of vertices
of degree zero can have the same degree-degree matrix. -/
theorem degreeMatrix_zero :
    degreeMatrix ({s(0, 1)} : LoopyMultigraph (Fin 2)) =
      degreeMatrix ({s(0, 1)} : LoopyMultigraph (Fin 3)) := by
  have h1 : ({s(0, 1)} : LoopyMultigraph (Fin 2)).map (Sym2.map (degree {s(0, 1)})) =
      {s(1, 1)} := by decide
  have h2 : ({s(0, 1)} : LoopyMultigraph (Fin 3)).map (Sym2.map (degree {s(0, 1)})) =
      {s(1, 1)} := by decide
  funext d d'
  rw [degreeMatrix, degreeMatrix, h1, h2]

/-- **Section 3.4** (`degree_one`). A connected graph of more than two vertices has no edge between
two vertices of degree one. The paper says "of more than three vertices". -/
theorem degreeMatrix_one_one {G : LoopyMultigraph V} (hG : IsConnected G)
    (hV : 2 < Fintype.card V) : degreeMatrix G 1 1 = 0 := by
  rw [degreeMatrix, weight, Multiset.count_eq_zero, Multiset.mem_map]
  rintro ⟨e, he, h⟩
  induction e with
  | h a b =>
    have h' : degree G a = 1 ∧ degree G b = 1 := by
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨h1, h2⟩
    have hab : a ≠ b := by
      rintro rfl
      have := degree_mono (Multiset.singleton_le.2 he) a
      rw [degree_singleton, count_toMultiset_mk, h'.1] at this
      simp at this
    have key : ∀ {a b y : V}, s(a, b) ∈ G → degree G a = 1 → a ≠ b → s(a, y) ∈ G → y = b := by
      intro a b y h1 h2 h3 h4
      by_contra hne
      have h5 := degree_erase h1 h3
      have h6 := degree_pos_of_mem (G := G.erase s(a, b)) (i := a) (j := y)
        ((Multiset.mem_erase_of_ne fun h => hne (Sym2.congr_right.1 h)).2 h4)
      omega
    have hreach : ∀ x, Joined G a x → x = a ∨ x = b := by
      intro x hx
      induction hx with
      | refl => exact .inl rfl
      | tail _ h2 ih =>
        rcases ih with rfl | rfl
        · exact .inr (key he h'.1 hab h2)
        · exact .inl (key (Sym2.eq_swap ▸ he) h'.2 hab.symm h2)
    have hle : (univ : Finset V) ⊆ {a, b} := fun x _ => by
      simpa using hreach x (hG.2 a x)
    have := card_le_card hle
    rw [card_univ, card_pair hab] at this
    omega

end DegreeDegree

/-! ### Graphs with a fixed number of triangles -/

/-- The number of triangles of a graph on `Fin n`. -/
def numTriangles {n : ℕ} (G : LoopyMultigraph (Fin n)) : ℕ :=
  #{t : Fin n × Fin n × Fin n | t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
    s(t.1, t.2.1) ∈ G ∧ s(t.2.1, t.2.2) ∈ G ∧ s(t.1, t.2.2) ∈ G}

theorem oth_adjacency_eq_toNat {V : Type*} [DecidableEq V] {G : LoopyMultigraph V}
    (hG : Kind.simple.Allows G) (i j : V) : adjacency G i j = (decide (s(i, j) ∈ G)).toNat := by
  rw [adjacency_of_allows_simple hG]
  by_cases h : s(i, j) ∈ G <;> simp [h]

open TriangleSearch in
theorem oth_numTriangles_eq (G : LoopyMultigraph (Fin 8)) :
    numTriangles G = ∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, if a < b ∧ b < c then
      tri (decide (s(a, b) ∈ G)) (decide (s(a, c) ∈ G)) (decide (s(b, c) ∈ G)) else 0 := by
  rw [numTriangles, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  by_cases h1 : a < b <;> by_cases h2 : b < c <;> by_cases h3 : s(a, b) ∈ G <;>
    by_cases h4 : s(b, c) ∈ G <;> by_cases h5 : s(a, c) ∈ G <;> simp [h1, h2, h3, h4, h5, tri]

/-- The six edges between the vertices `0, 1, 2, 3` are in the graph. -/
def oth_HasK4 (G : LoopyMultigraph (Fin 8)) : Prop :=
  s(0, 1) ∈ G ∧ s(0, 2) ∈ G ∧ s(0, 3) ∈ G ∧ s(1, 2) ∈ G ∧ s(1, 3) ∈ G ∧ s(2, 3) ∈ G

/-- The degrees of a simple graph on eight vertices, by its edges. -/
theorem oth_degree_eight {G : LoopyMultigraph (Fin 8)} (hG : Kind.simple.Allows G) :
    let x : Fin 8 → Fin 8 → ℕ := fun i j => (decide (s(i, j) ∈ G)).toNat
    degree G 0 = x 0 1 + x 0 2 + x 0 3 + x 0 4 + x 0 5 + x 0 6 + x 0 7 ∧
    degree G 1 = x 0 1 + x 1 2 + x 1 3 + x 1 4 + x 1 5 + x 1 6 + x 1 7 ∧
    degree G 2 = x 0 2 + x 1 2 + x 2 3 + x 2 4 + x 2 5 + x 2 6 + x 2 7 ∧
    degree G 3 = x 0 3 + x 1 3 + x 2 3 + x 3 4 + x 3 5 + x 3 6 + x 3 7 ∧
    degree G 4 = x 0 4 + x 1 4 + x 2 4 + x 3 4 + x 4 5 + x 4 6 + x 4 7 ∧
    degree G 5 = x 0 5 + x 1 5 + x 2 5 + x 3 5 + x 4 5 + x 5 6 + x 5 7 ∧
    degree G 6 = x 0 6 + x 1 6 + x 2 6 + x 3 6 + x 4 6 + x 5 6 + x 6 7 ∧
    degree G 7 = x 0 7 + x 1 7 + x 2 7 + x 3 7 + x 4 7 + x 5 7 + x 6 7 := by
  intro x
  have hd : ∀ i, x i i = 0 := fun i => by
    rw [show x i i = _ from (oth_adjacency_eq_toNat hG i i).symm, adjacency_self, weight,
      Multiset.count_eq_zero_of_notMem fun h =>
        (allows_simple.1 hG).1 _ h (Sym2.mk_isDiag_iff.2 rfl)]
  have hs : ∀ i j, x i j = x j i := fun i j => by simp only [x, Sym2.eq_swap (a := i)]
  have h : ∀ i, degree G i = ∑ j, x i j := fun i => by
    rw [← sum_adjacency]; exact sum_congr rfl fun j _ => oth_adjacency_eq_toNat hG i j
  simp only [h, Fin.sum_univ_eight, hd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · rw [hs 1 0]; ring
  · rw [hs 2 0, hs 2 1]; ring
  · rw [hs 3 0, hs 3 1, hs 3 2]; ring
  · rw [hs 4 0, hs 4 1, hs 4 2, hs 4 3]; ring
  · rw [hs 5 0, hs 5 1, hs 5 2, hs 5 3, hs 5 4]; ring
  · rw [hs 6 0, hs 6 1, hs 6 2, hs 6 3, hs 6 4, hs 6 5]; ring
  · rw [hs 7 0, hs 7 1, hs 7 2, hs 7 3, hs 7 4, hs 7 5, hs 7 6]; ring
theorem oth_sum_triples (f : Fin 8 → Fin 8 → Fin 8 → ℕ) :
    ∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, (if a < b ∧ b < c then f a b c else 0) =
      f 0 1 2 + f 0 1 3 + f 0 1 4 + f 0 1 5 + f 0 1 6 + f 0 1 7 + f 0 2 3 + f 0 2 4 + f 0 2 5 +
        f 0 2 6 + f 0 2 7 + f 0 3 4 + f 0 3 5 + f 0 3 6 + f 0 3 7 + f 0 4 5 + f 0 4 6 + f 0 4 7 +
        f 0 5 6 + f 0 5 7 + f 0 6 7 + f 1 2 3 + f 1 2 4 + f 1 2 5 + f 1 2 6 + f 1 2 7 + f 1 3 4 +
        f 1 3 5 + f 1 3 6 + f 1 3 7 + f 1 4 5 + f 1 4 6 + f 1 4 7 + f 1 5 6 + f 1 5 7 + f 1 6 7 +
        f 2 3 4 + f 2 3 5 + f 2 3 6 + f 2 3 7 + f 2 4 5 + f 2 4 6 + f 2 4 7 + f 2 5 6 + f 2 5 7 +
        f 2 6 7 + f 3 4 5 + f 3 4 6 + f 3 4 7 + f 3 5 6 + f 3 5 7 + f 3 6 7 + f 4 5 6 + f 4 5 7 +
        f 4 6 7 + f 5 6 7 := by
  simp [Fin.sum_univ_eight]
  ring

theorem oth_toNat_decide_eq_one {p : Prop} [Decidable p] : (decide p).toNat = 1 ↔ p := by
  by_cases h : p <;> simp [h]

/-- A step of the space that replaces at most four edges leaves the complete graph on the vertices
`0, 1, 2, 3` in place. If `j` of its edges were removed, then `j` edges between the other vertices
would be removed as well, so that `j ≤ 2`, and there would be fewer than four triangles. -/
theorem oth_HasK4.step {k : Fin 8 → ℕ} (hk : k = ![3, 3, 3, 3, 2, 2, 2, 2])
    {A B : LoopyMultigraph (Fin 8)} (hA : A ∈ vertexSpace .simple k)
    (hB : B ∈ vertexSpace .simple k) (hT : numTriangles B = 4)
    (hAB : (A - B).card ≤ 4) (h : oth_HasK4 A) : oth_HasK4 B := by
  obtain ⟨hAd, hAs⟩ := mem_vertexSpace.1 hA
  obtain ⟨hBd, hBs⟩ := mem_vertexSpace.1 hB
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := oth_degree_eight hAs
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := oth_degree_eight hBs
  simp only [hAd] at a0 a1 a2 a3 a4 a5 a6 a7
  simp only [hBd] at b0 b1 b2 b3 b4 b5 b6 b7
  simp only [hk, Fin.isValue, Matrix.cons_val] at a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
  -- The edges of `A` that `B` does not have.
  have hcard : ∑ e ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3), s(4, 5), s(4, 6),
      s(4, 7), s(5, 6), s(5, 7), s(6, 7)} : Finset (Sym2 (Fin 8))), (A - B).count e ≤ 4 := by
    refine le_trans ?_ hAB
    rw [← Multiset.sum_count_eq_card (s := univ) (m := A - B) fun _ _ => mem_univ _]
    exact sum_le_sum_of_subset (subset_univ _)
  have hcount : ∀ i j : Fin 8, i ≠ j → (decide (s(i, j) ∈ A)).toNat ≤
      (A - B).count s(i, j) + (decide (s(i, j) ∈ B)).toNat := by
    intro i j hij
    rw [← oth_adjacency_eq_toNat hAs, ← oth_adjacency_eq_toNat hBs, adjacency_of_ne _ hij,
      adjacency_of_ne _ hij, Multiset.count_sub, weight, weight]
    exact le_tsub_add
  repeat rw [sum_insert (by decide)] at hcard
  rw [sum_singleton] at hcard
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  -- As many edges are missing among the other four vertices.
  have hj : 4 ≤ TriangleSearch.sum3 (decide (s(0, 1) ∈ B)) (decide (s(0, 2) ∈ B))
      (decide (s(0, 3) ∈ B)) + TriangleSearch.sum3 (decide (s(1, 2) ∈ B)) (decide (s(1, 3) ∈ B))
      (decide (s(2, 3) ∈ B)) := by
    simp only [TriangleSearch.sum3]
    linarith only [hcard, a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7,
      oth_toNat_decide_eq_one.2 h1, oth_toNat_decide_eq_one.2 h2, oth_toNat_decide_eq_one.2 h3,
      oth_toNat_decide_eq_one.2 h4, oth_toNat_decide_eq_one.2 h5, oth_toNat_decide_eq_one.2 h6,
      hcount 0 1 (by decide), hcount 0 2 (by decide), hcount 0 3 (by decide),
      hcount 1 2 (by decide), hcount 1 3 (by decide), hcount 2 3 (by decide),
      hcount 4 5 (by decide), hcount 4 6 (by decide), hcount 4 7 (by decide),
      hcount 5 6 (by decide), hcount 5 7 (by decide), hcount 6 7 (by decide)]
  by_contra hK
  have hj' : TriangleSearch.sum3 (decide (s(0, 1) ∈ B)) (decide (s(0, 2) ∈ B))
      (decide (s(0, 3) ∈ B)) + TriangleSearch.sum3 (decide (s(1, 2) ∈ B)) (decide (s(1, 3) ∈ B))
      (decide (s(2, 3) ∈ B)) ≤ 5 := by
    by_contra hlt
    simp only [TriangleSearch.sum3] at hlt
    refine hK ⟨oth_toNat_decide_eq_one.1 ?_, oth_toNat_decide_eq_one.1 ?_,
      oth_toNat_decide_eq_one.1 ?_, oth_toNat_decide_eq_one.1 ?_, oth_toNat_decide_eq_one.1 ?_,
      oth_toNat_decide_eq_one.1 ?_⟩ <;>
    linarith only [hlt, Bool.toNat_le (decide (s(0, 1) ∈ B)), Bool.toNat_le (decide (s(0, 2) ∈ B)),
      Bool.toNat_le (decide (s(0, 3) ∈ B)), Bool.toNat_le (decide (s(1, 2) ∈ B)),
      Bool.toNat_le (decide (s(1, 3) ∈ B)), Bool.toNat_le (decide (s(2, 3) ∈ B))]
  have hs := TriangleSearch.triangles_le_three
  simp only [TriangleSearch.allBool_iff, TriangleSearch.implies_iff, Nat.ble_eq, Nat.beq_eq] at hs
  have hs := hs _ _ _ _ _ _ hj hj'
    _ _ _ _ (by simpa only [TriangleSearch.sum3, TriangleSearch.sum4, ← add_assoc] using b0.symm)
    _ _ _ _ (by simpa only [TriangleSearch.sum3, TriangleSearch.sum4, ← add_assoc] using b1.symm)
    _ _ _ _ (by simpa only [TriangleSearch.sum3, TriangleSearch.sum4, ← add_assoc] using b2.symm)
    _ _ _ _ (by simpa only [TriangleSearch.sum3, TriangleSearch.sum4, ← add_assoc] using b3.symm)
    _ _ _ (by simpa only [TriangleSearch.sum3, TriangleSearch.sum4, ← add_assoc] using b4.symm)
    _ _ (by simpa only [TriangleSearch.sum3, TriangleSearch.sum4, ← add_assoc] using b5.symm)
    _ (by simpa only [TriangleSearch.sum3, TriangleSearch.sum4, ← add_assoc] using b6.symm)
    (by simpa only [TriangleSearch.sum3, TriangleSearch.sum4, ← add_assoc] using b7.symm)
  rw [oth_numTriangles_eq, oth_sum_triples fun a b c => TriangleSearch.tri (decide (s(a, b) ∈ B))
    (decide (s(a, c) ∈ B)) (decide (s(b, c) ∈ B))] at hT
  rw [hT] at hs
  exact absurd hs (by decide)

/-- **Section 3.4** (`triangles_disconnected`). The space of the simple graphs with a fixed degree
sequence and a fixed number of triangles can be disconnected even for swaps of three or four edges:
for the degree sequence `{3,3,3,3,2,2,2,2}` and four triangles, some two graphs of the space are not
joined by steps in the space that replace at most four edges (Nishimura 2017, arXiv:1704.01951, who
enumerates isomorphism classes). In the proof here a complete graph on the four vertices of degree
three stays in place in such a step. -/
theorem triangles_disconnected :
    let S := {G ∈ vertexSpace .simple ![3, 3, 3, 3, 2, 2, 2, 2] | numTriangles G = 4}
    ∃ G ∈ S, ∃ H ∈ S,
      ¬ Relation.ReflTransGen (fun A B => B ∈ S ∧ (A - B).card ≤ 4) G H := by
  generalize hk : ![3, 3, 3, 3, 2, 2, 2, 2] = k
  intro S
  refine ⟨{s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3), s(4, 5), s(4, 6), s(5, 7),
    s(6, 7)}, ?_, {s(0, 1), s(0, 4), s(0, 5), s(1, 4), s(1, 5), s(2, 3), s(2, 6), s(2, 7), s(3, 6),
    s(3, 7)}, ?_, fun h => ?_⟩
  · exact mem_filter.2 ⟨mem_vertexSpace.2 (by subst hk; decide +kernel), by decide +kernel⟩
  · exact mem_filter.2 ⟨mem_vertexSpace.2 (by subst hk; decide +kernel), by decide +kernel⟩
  · have key : ∀ {B}, Relation.ReflTransGen (fun A B => B ∈ S ∧ (A - B).card ≤ 4)
        {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3), s(4, 5), s(4, 6), s(5, 7),
          s(6, 7)} B → B ∈ vertexSpace .simple k ∧ oth_HasK4 B := by
      intro B h
      induction h with
      | refl =>
        exact ⟨mem_vertexSpace.2 (by subst hk; decide +kernel), by unfold oth_HasK4; decide⟩
      | tail _ h ih =>
        obtain ⟨h1, h2⟩ := mem_filter.1 h.1
        exact ⟨h1, ih.2.step hk.symm ih.1 h1 h2 h.2⟩
    have h1 := (key h).2.2.1
    revert h1
    decide

end Fosdick2018
