module

public import Fosdick2018.Graph.Adjacency
public import Fosdick2018.Graph.Stubs
public import Fosdick2018.Graph.Switching
public import Fosdick2018.Section1.StubMatching
public import Fosdick2018.Section4.Enumeration

/-! # Section 5.3: modularity -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-- **Section 5.3** (`expected_edges`). Over the stub-labeled loopy multigraphs the expected number
of edges between two vertices `i ≠ j` is `k_i k_j / (2M - 1)`, and the expected entry `A_ii` is `k_i
(k_i - 1) / (2M - 1)`. The paper gives `k_i k_j / 2M`. -/
theorem stubExpectation_adjacency (heven : Even (∑ i, k i)) (i j : V) :
    stubExpectation k (fun G => adjacency G i j) =
      (if i = j then (k i * (k i - 1) : ℝ) else k i * k j) / (2 * numEdges k - 1) := by
  have h2 := two_mul_numEdges heven
  have hpos : (0 : ℝ) < #(stubSpace .loopyMultigraph k) := by
    exact_mod_cast card_pos.2 (stubSpace_nonempty_iff.2 heven)
  have hsum : ∑ E ∈ stubSpace .loopyMultigraph k, (adjacency (unlabel E) i j : ℝ) =
      ∑ p : Fin (k i), ∑ q : Fin (k j), (if (⟨i, p⟩ : Stub k) = ⟨j, q⟩ then 0 else
        (#(stubSpace .loopyMultigraph k) : ℝ)) / ((∑ i, k i : ℕ) - 1 : ℝ) := by
    calc ∑ E ∈ stubSpace .loopyMultigraph k, (adjacency (unlabel E) i j : ℝ)
        = ∑ E ∈ stubSpace .loopyMultigraph k, ∑ p : Fin (k i), ∑ q : Fin (k j),
            (adjacency E ⟨i, p⟩ ⟨j, q⟩ : ℝ) :=
          sum_congr rfl fun E _ => by rw [adjacency_unlabel]; push_cast; rfl
      _ = ∑ p : Fin (k i), ∑ q : Fin (k j), ∑ E ∈ stubSpace .loopyMultigraph k,
            (adjacency E ⟨i, p⟩ ⟨j, q⟩ : ℝ) := by
          rw [sum_comm]; exact sum_congr rfl fun p _ => sum_comm
      _ = _ := sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_adjacency_stubSpace _ _
  have h3 : (2 * numEdges k - 1 : ℝ) = ((∑ i, k i : ℕ) - 1 : ℝ) := by rw [← h2]; push_cast; rfl
  rw [stubExpectation, hsum, h3, div_eq_iff hpos.ne']
  by_cases hij : i = j
  · subst hij
    have : ∀ p : Fin (k i), ∑ q : Fin (k i), (if (⟨i, p⟩ : Stub k) = ⟨i, q⟩ then 0 else
        (#(stubSpace .loopyMultigraph k) : ℝ)) / ((∑ i, k i : ℕ) - 1 : ℝ) =
        (k i - 1) * #(stubSpace .loopyMultigraph k) / ((∑ i, k i : ℕ) - 1 : ℝ) := by
      intro p
      rw [← sum_div, ← sum_filter_add_sum_filter_not univ (fun q => q = p)]
      congr 1
      rw [sum_filter, sum_ite_eq' univ p, ite_eq_left (mem_univ p), ite_eq_left rfl, zero_add,
        sum_congr rfl (g := fun _ => (#(stubSpace .loopyMultigraph k) : ℝ)) fun q hq =>
          ite_eq_right (by have := (mem_filter.1 hq).2; simpa [eq_comm] using this), sum_const,
        filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub p.pos, Nat.cast_one]
    rw [sum_congr rfl fun p _ => this p, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ite_eq_left rfl]
    ring
  · simp only [Sigma.mk.injEq, hij, false_and, ite_false, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring

/-- **Section 5.3** (`expected_edges_error`). The value `k_i k_j / 2M` of the paper differs from the
expected number of edges by the relative error `1 / 2M`. -/
theorem stubExpectation_adjacency_sub (heven : Even (∑ i, k i)) (hM : 0 < numEdges k) {i j : V}
    (hij : i ≠ j) :
    stubExpectation k (fun G => adjacency G i j) - (k i * k j : ℝ) / (2 * numEdges k) =
      1 / (2 * numEdges k) * stubExpectation k (fun G => adjacency G i j) := by
  have h1 : (1 : ℝ) ≤ numEdges k := by exact_mod_cast hM
  have h2 : (2 * numEdges k - 1 : ℝ) ≠ 0 := by linarith
  rw [stubExpectation_adjacency heven, ite_eq_right hij]
  field_simp
  ring

variable {β : Type*} [DecidableEq β]

/-- **Equation (6)** (`q_newman`). The modularity of the division `g` of the vertices into
groups. -/
noncomputable def modularity (k : V → ℕ) (G : LoopyMultigraph V) (g : V → β) : ℝ :=
  1 / (2 * numEdges k) * ∑ i, ∑ j,
    ((adjacency G i j : ℝ) - k i * k j / (2 * numEdges k)) * if g i = g j then 1 else 0

/-- The number `C_{d,d'}` of the edges between the vertices of degree `d` and those of degree `d'`,
in a graph with degree sequence `k`. -/
def degreeClassEdges (k : V → ℕ) (G : LoopyMultigraph V) (d d' : ℕ) : ℕ :=
  weight (G.map (Sym2.map k)) d d'

/-- The number `n_d` of the vertices of degree `d`. -/
def numOfDegree (k : V → ℕ) (d : ℕ) : ℕ := #{i | k i = d}

/-- **Equation (7)** (`q_ckk`). The generic modularity, for the expected numbers of edges `C`
between the degree classes under a null model, as the paper prints it. For two different vertices of
the same degree `d`, without self-loops, the subtracted term is `(n_d - 1) / (2 n_d)` of the
expected number of edges, less than half (`mean_weight_eq_degreeClassEdges_self`,
`modularityGeneric_const`). -/
noncomputable def modularityGeneric (k : V → ℕ) (C : ℕ → ℕ → ℝ) (G : LoopyMultigraph V)
    (g : V → β) : ℝ :=
  1 / (2 * numEdges k) * ∑ i, ∑ j,
    ((adjacency G i j : ℝ) - C (k i) (k j) / (numOfDegree k (k i) * numOfDegree k (k j))) *
      if g i = g j then 1 else 0

/-! ### Vertices of the same degree are exchangeable -/

section Exchange

omit [DecidableEq V] [Fintype V] in
theorem Kind.Allows.oth_relabel {κ : Kind} {G : LoopyMultigraph V} (h : κ.Allows G)
    (π : Equiv.Perm V) : κ.Allows (relabel π G) := by
  refine ⟨fun hl e he => ?_, fun hm => (h.2 hm).map (Sym2.map.injective π.injective)⟩
  obtain ⟨e, he', rfl⟩ := Multiset.mem_map.1 he
  rw [Sym2.isDiag_map π.injective]
  exact h.1 hl e he'

omit [Fintype V] in
theorem oth_weight_relabel (π : Equiv.Perm V) (G : LoopyMultigraph V) (i j : V) :
    weight (relabel π G) (π i) (π j) = weight G i j := by
  rw [weight, relabel, ← Sym2.map_mk, Multiset.count_map_eq_count' _ _
    (Sym2.map.injective π.injective), weight]

omit [DecidableEq V] [Fintype V] in
theorem oth_relabel_symm (π : Equiv.Perm V) (G : LoopyMultigraph V) :
    relabel π.symm (relabel π G) = G := by
  rw [relabel, relabel, Multiset.map_map, Sym2.map_comp.symm, π.symm_comp_self, Sym2.map_id,
    Multiset.map_id]

theorem oth_relabel_mem_vertexSpace {κ : Kind} {G : LoopyMultigraph V} (hG : G ∈ vertexSpace κ k)
    {π : Equiv.Perm V} (hπ : ∀ l, k (π l) = k l) : relabel π G ∈ vertexSpace κ k := by
  rw [mem_vertexSpace] at hG ⊢
  refine ⟨fun i => ?_, hG.2.oth_relabel π⟩
  rw [← π.apply_symm_apply i, degree_relabel, hG.1, hπ]

/-- A permutation of the vertices that preserves the degrees does not change the mean of an entry
of the adjacency matrix. -/
theorem oth_sum_weight_relabel (κ : Kind) {π : Equiv.Perm V} (hπ : ∀ l, k (π l) = k l) (i j : V) :
    ∑ G ∈ vertexSpace κ k, weight G (π i) (π j) = ∑ G ∈ vertexSpace κ k, weight G i j := by
  have hπ' : ∀ l, k (π.symm l) = k l := fun l => by rw [← hπ, π.apply_symm_apply]
  refine (sum_nbij' (relabel π) (relabel π.symm) (fun G hG => oth_relabel_mem_vertexSpace hG hπ)
    (fun G hG => oth_relabel_mem_vertexSpace hG hπ') (fun G _ => oth_relabel_symm π G)
    (fun G _ => oth_relabel_symm π.symm G) fun G _ => (oth_weight_relabel π G i j).symm).symm

/-- The permutation of the stubs that a permutation of the vertices with the same degrees
induces. -/
def oth_stubPerm {π : Equiv.Perm V} (hπ : ∀ l, k (π l) = k l) : Equiv.Perm (Stub k) :=
  Equiv.sigmaCongr π fun i => finCongr (hπ i).symm

omit [DecidableEq V] [Fintype V] in
theorem oth_unlabel_relabel_stubPerm {π : Equiv.Perm V} (hπ : ∀ l, k (π l) = k l)
    (E : LoopyMultigraph (Stub k)) :
    unlabel (relabel (oth_stubPerm hπ) E) = relabel π (unlabel E) := by
  rw [unlabel, relabel, relabel, unlabel, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun e _ => ?_
  induction e with | h a b => rfl

theorem oth_sum_weight_unlabel_relabel (κ : Kind) {π : Equiv.Perm V} (hπ : ∀ l, k (π l) = k l)
    (i j : V) :
    ∑ E ∈ stubSpace κ k, weight (unlabel E) (π i) (π j) =
      ∑ E ∈ stubSpace κ k, weight (unlabel E) i j := by
  have hmem : ∀ {E}, E ∈ stubSpace κ k → relabel (oth_stubPerm hπ) E ∈ stubSpace κ k := by
    intro E hE
    rw [mem_stubSpace] at hE ⊢
    exact ⟨degree_relabel_eq_one hE.1, by
      rw [oth_unlabel_relabel_stubPerm]; exact hE.2.oth_relabel π⟩
  symm
  refine sum_bij (fun E _ => relabel (oth_stubPerm hπ) E) (fun E hE => hmem hE)
    (fun E _ F _ h => ?_) (fun F hF => ?_) fun E _ => ?_
  · rw [← oth_relabel_symm (oth_stubPerm hπ) E, h, oth_relabel_symm]
  · have hinj : Set.InjOn (relabel (oth_stubPerm hπ)) (stubSpace κ k) := fun E _ F _ h => by
      rw [← oth_relabel_symm (oth_stubPerm hπ) E, h, oth_relabel_symm]
    obtain ⟨E, hE, h⟩ := surjOn_of_injOn_of_card_le _ (fun E hE => hmem hE) hinj le_rfl hF
    exact ⟨E, hE, h⟩
  · rw [oth_unlabel_relabel_stubPerm, oth_weight_relabel]

omit [Fintype V] in
/-- Two pairs of different vertices with the same degrees are exchanged by a permutation of the
vertices that preserves the degrees. -/
theorem oth_exists_perm {i j i' j' : V} (hij : i ≠ j) (hij' : i' ≠ j') (hi : k i' = k i)
    (hj : k j' = k j) : ∃ π : Equiv.Perm V, (∀ l, k (π l) = k l) ∧ π i = i' ∧ π j = j' := by
  have hswap : ∀ {x y : V}, k x = k y → ∀ l, k (Equiv.swap x y l) = k l := by
    intro x y h l
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2 <;> simp [*]
  have h1 := hswap hi.symm
  refine ⟨(Equiv.swap i i').trans (Equiv.swap (Equiv.swap i i' j) j'), fun l => ?_, ?_, ?_⟩
  · rw [Equiv.trans_apply, hswap (by rw [h1, hj]), h1]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne _ hij']
    intro h
    exact hij ((Equiv.swap i i').injective (by rw [← h, Equiv.swap_apply_left]))
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- When the mean of `w_ij` is the same for all the pairs of different vertices with the same
degrees, the edges between two different classes of degrees are divided equally among the pairs. -/
theorem oth_sum_weight_eq_of_exchangeable {ι : Type*} (T : Finset ι) (g : ι → LoopyMultigraph V)
    (hT : ∀ i j i' j', i ≠ j → i' ≠ j' → k i' = k i → k j' = k j →
      ∑ t ∈ T, weight (g t) i' j' = ∑ t ∈ T, weight (g t) i j) {i j : V} (hij : k i ≠ k j) :
    ∑ t ∈ T, degreeClassEdges k (g t) (k i) (k j) =
      numOfDegree k (k i) * numOfDegree k (k j) * ∑ t ∈ T, weight (g t) i j := by
  have h1 : ∀ t, degreeClassEdges k (g t) (k i) (k j) =
      ∑ i' with k i' = k i, ∑ j' with k j' = k j, adjacency (g t) i' j' := fun t => by
    rw [sum_adjacency_map, adjacency_of_ne _ hij, degreeClassEdges]
  simp only [h1]
  rw [sum_comm, sum_congr rfl (g := fun _ => numOfDegree k (k j) * ∑ t ∈ T, weight (g t) i j),
    sum_const, smul_eq_mul, ← numOfDegree, mul_assoc]
  intro i' hi'
  rw [sum_comm, sum_congr rfl (g := fun _ => ∑ t ∈ T, weight (g t) i j), sum_const, smul_eq_mul,
    numOfDegree]
  intro j' hj'
  have hi := (mem_filter.1 hi').2
  have hj := (mem_filter.1 hj').2
  have hne : i' ≠ j' := by rintro rfl; exact hij (hi.symm.trans hj)
  rw [← hT i j i' j' (fun h => hij (by rw [h])) hne hi hj]
  exact sum_congr rfl fun t _ => adjacency_of_ne _ hne

/-- The same within one class of degrees, for graphs without self-loops. -/
theorem oth_sum_weight_eq_of_exchangeable_self {ι : Type*} (T : Finset ι)
    (g : ι → LoopyMultigraph V) (hg : ∀ t ∈ T, ∀ i, weight (g t) i i = 0)
    (hT : ∀ i j i' j', i ≠ j → i' ≠ j' → k i' = k i → k j' = k j →
      ∑ t ∈ T, weight (g t) i' j' = ∑ t ∈ T, weight (g t) i j) {i j : V} (hij : i ≠ j)
    (hk : k i = k j) :
    2 * ∑ t ∈ T, degreeClassEdges k (g t) (k i) (k i) =
      numOfDegree k (k i) * (numOfDegree k (k i) - 1) * ∑ t ∈ T, weight (g t) i j := by
  have h1 : ∀ t, 2 * degreeClassEdges k (g t) (k i) (k i) =
      ∑ i' with k i' = k i, ∑ j' with k j' = k i, adjacency (g t) i' j' := fun t => by
    rw [sum_adjacency_map, adjacency_self, degreeClassEdges]
  rw [mul_sum]
  simp only [h1]
  rw [sum_comm,
    sum_congr rfl (g := fun _ => (numOfDegree k (k i) - 1) * ∑ t ∈ T, weight (g t) i j),
    sum_const, smul_eq_mul, mul_assoc, ← numOfDegree]
  intro i' hi'
  have hi := (mem_filter.1 hi').2
  rw [sum_comm, ← add_sum_erase _ _ hi',
    sum_eq_zero fun t ht => by rw [adjacency_self, hg t ht, mul_zero], zero_add,
    sum_congr rfl (g := fun _ => ∑ t ∈ T, weight (g t) i j), sum_const, smul_eq_mul,
    card_erase_of_mem hi', numOfDegree]
  intro j' hj'
  have hj := (mem_filter.1 (mem_of_mem_erase hj')).2
  have hne : i' ≠ j' := (ne_of_mem_erase hj').symm
  rw [← hT i j i' j' hij hne hi (hj.trans hk)]
  exact sum_congr rfl fun t _ => adjacency_of_ne _ hne

omit [DecidableEq V] in
theorem oth_numOfDegree_pos (i : V) : 0 < numOfDegree k (k i) :=
  card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, rfl⟩⟩

end Exchange

/-- **Section 5.3** (`expected_edges_generic`). Under the uniform distribution on any of the spaces
of vertex-labeled graphs, the expected number of edges between two vertices of different degrees `d`
and `d'` is `E[C_{d,d'}] / (n_d n_d')`. -/
theorem mean_weight_eq_degreeClassEdges (κ : Kind) {i j : V} (hij : k i ≠ k j) :
    (∑ G ∈ vertexSpace κ k, (weight G i j : ℝ)) / #(vertexSpace κ k) =
      (∑ G ∈ vertexSpace κ k, (degreeClassEdges k G (k i) (k j) : ℝ)) / #(vertexSpace κ k) /
        (numOfDegree k (k i) * numOfDegree k (k j)) := by
  have h := oth_sum_weight_eq_of_exchangeable (k := k) (vertexSpace κ k) (fun G => G)
    (fun i j i' j' h1 h2 h3 h4 => by
      obtain ⟨π, hπ, rfl, rfl⟩ := oth_exists_perm h1 h2 h3 h4
      exact oth_sum_weight_relabel κ hπ i j) hij
  have h1 : (numOfDegree k (k i) : ℝ) ≠ 0 := by exact_mod_cast (oth_numOfDegree_pos i).ne'
  have h2 : (numOfDegree k (k j) : ℝ) ≠ 0 := by exact_mod_cast (oth_numOfDegree_pos j).ne'
  rw [← Nat.cast_sum, ← Nat.cast_sum, h]
  push_cast
  field_simp

/-- **Section 5.3** (`expected_edges_generic_stub`). The same holds for the vertex-labeled graphs of
the stub-labeled graphs of any of the spaces. -/
theorem mean_weight_eq_degreeClassEdges_stub (κ : Kind) {i j : V} (hij : k i ≠ k j) :
    (∑ E ∈ stubSpace κ k, (weight (unlabel E) i j : ℝ)) / #(stubSpace κ k) =
      (∑ E ∈ stubSpace κ k, (degreeClassEdges k (unlabel E) (k i) (k j) : ℝ)) / #(stubSpace κ k) /
        (numOfDegree k (k i) * numOfDegree k (k j)) := by
  have h := oth_sum_weight_eq_of_exchangeable (k := k) (stubSpace κ k) unlabel
    (fun i j i' j' h1 h2 h3 h4 => by
      obtain ⟨π, hπ, rfl, rfl⟩ := oth_exists_perm h1 h2 h3 h4
      exact oth_sum_weight_unlabel_relabel κ hπ i j) hij
  have h1 : (numOfDegree k (k i) : ℝ) ≠ 0 := by exact_mod_cast (oth_numOfDegree_pos i).ne'
  have h2 : (numOfDegree k (k j) : ℝ) ≠ 0 := by exact_mod_cast (oth_numOfDegree_pos j).ne'
  rw [← Nat.cast_sum, ← Nat.cast_sum, h]
  push_cast
  field_simp

/-- **Section 5.3** (`expected_edges_generic_diag`). For two vertices of the same degree `d` the
paper's expression `E[C_{d,d}] / n_d²` is not the expected number of edges: without self-loops, this
is `E[C_{d,d}]` divided by the number `n_d (n_d - 1) / 2` of pairs of vertices of degree `d`. -/
theorem mean_weight_eq_degreeClassEdges_self {κ : Kind} (hκ : κ.loops = false) {i j : V}
    (hij : i ≠ j) (hk : k i = k j) :
    (∑ G ∈ vertexSpace κ k, (weight G i j : ℝ)) / #(vertexSpace κ k) =
      (∑ G ∈ vertexSpace κ k, (degreeClassEdges k G (k i) (k i) : ℝ)) / #(vertexSpace κ k) /
        (numOfDegree k (k i) * (numOfDegree k (k i) - 1) / 2) := by
  have h := oth_sum_weight_eq_of_exchangeable_self (k := k) (vertexSpace κ k) (fun G => G)
    (fun G hG l => Multiset.count_eq_zero.2 fun hl =>
      (mem_vertexSpace.1 hG).2.1 hκ _ hl (Sym2.mk_isDiag_iff.2 rfl))
    (fun i j i' j' h1 h2 h3 h4 => by
      obtain ⟨π, hπ, rfl, rfl⟩ := oth_exists_perm h1 h2 h3 h4
      exact oth_sum_weight_relabel κ hπ i j) hij hk
  have h1 : 1 < numOfDegree k (k i) := one_lt_card.2
    ⟨i, mem_filter.2 ⟨mem_univ _, rfl⟩, j, mem_filter.2 ⟨mem_univ _, hk.symm⟩, hij⟩
  have h2 : (1 : ℝ) < numOfDegree k (k i) := by exact_mod_cast h1
  have h3 : (numOfDegree k (k i) - 1 : ℝ) ≠ 0 := by linarith
  have h4 : (2 : ℝ) * ∑ G ∈ vertexSpace κ k, (degreeClassEdges k G (k i) (k i) : ℝ) =
      numOfDegree k (k i) * (numOfDegree k (k i) - 1) *
        ∑ G ∈ vertexSpace κ k, (weight G i j : ℝ) := by
    rw [← Nat.cast_pred (by omega)]
    exact_mod_cast h
  rw [eq_div_iff (by positivity), div_mul_eq_mul_div]
  congr 1
  linarith

/-- **Section 5.3** (`class_sums`). The entries of the adjacency matrix between two classes of
degrees add up to the number of edges between them, and to twice this number within one class. -/
theorem sum_adjacency_class (G : LoopyMultigraph V) (d d' : ℕ) :
    ∑ i with k i = d, ∑ j with k j = d', adjacency G i j =
      (if d = d' then 2 else 1) * degreeClassEdges k G d d' := by
  rw [sum_adjacency_map, adjacency, degreeClassEdges]
  split_ifs with h
  · rw [h]
  · rw [one_mul]

/-- **Section 5.3** (`q_ckk_const`). With all the vertices in one group, equation (6) gives the
modularity zero, and equation (7) gives the expected number of the edges between vertices of the
same degree divided by `2M`. It is zero when the numbers `C_{d,d}` count each edge twice, but then
(7) still differs from (6) for other groups (`modularityGeneric_double`). -/
theorem modularityGeneric_const {κ : Kind} (hM : 0 < numEdges k) {G : LoopyMultigraph V}
    (hG : G ∈ vertexSpace κ k) :
    modularity k G (fun _ => ()) = 0 ∧
      modularityGeneric k (fun d d' => (∑ H ∈ vertexSpace κ k, (degreeClassEdges k H d d' : ℝ)) /
          #(vertexSpace κ k)) G (fun _ => ()) =
        (∑ d ∈ univ.image k, (∑ H ∈ vertexSpace κ k, (degreeClassEdges k H d d : ℝ)) /
          #(vertexSpace κ k)) / (2 * numEdges k) := by
  have hM' : (2 * numEdges k : ℝ) ≠ 0 := by positivity
  have hdeg : ∀ {H}, H ∈ vertexSpace κ k → ∑ i, ∑ j, (adjacency H i j : ℝ) = 2 * numEdges k := by
    intro H hH
    have h1 := (mem_vertexSpace.1 hH).1
    have h2 := sum_degree H
    rw [card_eq_numEdges h1, sum_congr rfl fun i _ => (sum_adjacency H i).symm] at h2
    exact_mod_cast h2
  have hk : ∑ i, (k i : ℝ) = 2 * numEdges k := by
    have h1 := (mem_vertexSpace.1 hG).1
    have h2 := sum_degree G
    rw [card_eq_numEdges h1, sum_congr rfl fun i _ => h1 i] at h2
    exact_mod_cast h2
  constructor
  · have h1 : ∑ i, ∑ j, (k i * k j / (2 * numEdges k) : ℝ) = 2 * numEdges k := by
      simp_rw [← sum_div, ← mul_sum, ← sum_mul, hk]
      field_simp
    simp only [modularity, ite_true, mul_one, sum_sub_distrib]
    rw [hdeg hG, h1, sub_self, mul_zero]
  · set c : ℕ → ℕ → ℝ := fun d d' =>
      (∑ H ∈ vertexSpace κ k, (degreeClassEdges k H d d' : ℝ)) / #(vertexSpace κ k) with hc
    have hN : (#(vertexSpace κ k) : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 ⟨G, hG⟩).ne'
    have hfib : ∀ f : ℕ → ℝ, ∑ i, f (k i) / numOfDegree k (k i) = ∑ d ∈ univ.image k, f d := by
      intro f
      rw [sum_comp (fun d => f d / numOfDegree k d) k]
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨i, -, rfl⟩ := mem_image.1 hd
      have : (numOfDegree k (k i) : ℝ) ≠ 0 := by exact_mod_cast (oth_numOfDegree_pos i).ne'
      rw [nsmul_eq_mul, ← numOfDegree]
      field_simp
    have h1 : ∑ i, ∑ j, c (k i) (k j) / (numOfDegree k (k i) * numOfDegree k (k j)) =
        ∑ d ∈ univ.image k, ∑ d' ∈ univ.image k, c d d' := by
      rw [← hfib fun d => ∑ d' ∈ univ.image k, c d d']
      refine sum_congr rfl fun i _ => ?_
      rw [← hfib fun d' => c (k i) d', sum_div]
      exact sum_congr rfl fun j _ => by
        rw [mul_comm (numOfDegree k (k i) : ℝ), ← div_div]
    have h2 : ∀ H ∈ vertexSpace κ k, ∑ d ∈ univ.image k, ∑ d' ∈ univ.image k,
        (if d = d' then 2 else 1 : ℝ) * degreeClassEdges k H d d' = 2 * numEdges k := by
      intro H hH
      rw [← hdeg hH, ← sum_fiberwise_of_maps_to fun i _ => mem_image_of_mem k (mem_univ i)]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_congr rfl fun i _ => (sum_fiberwise_of_maps_to (s := univ) (t := univ.image k)
        (fun j _ => mem_image_of_mem k (mem_univ j)) fun j => (adjacency H i j : ℝ)).symm, sum_comm]
      refine sum_congr rfl fun d' _ => ?_
      have := sum_adjacency_class (k := k) H d d'
      exact_mod_cast this.symm
    have h3 : ∑ d ∈ univ.image k, ∑ d' ∈ univ.image k, (if d = d' then 2 else 1 : ℝ) * c d d' =
        2 * numEdges k := by
      have h5 := sum_congr rfl h2
      rw [sum_const, nsmul_eq_mul', sum_comm] at h5
      rw [← mul_left_inj' hN, ← h5, sum_mul]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_comm, sum_mul]
      refine sum_congr rfl fun d' _ => ?_
      rw [← mul_sum, hc]
      field_simp
    have h4 : ∑ d ∈ univ.image k, ∑ d' ∈ univ.image k, (if d = d' then 2 else 1 : ℝ) * c d d' =
        ∑ d ∈ univ.image k, ∑ d' ∈ univ.image k, c d d' + ∑ d ∈ univ.image k, c d d := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun d hd => ?_
      have h6 := sum_ite_eq (univ.image k) d fun d' => c d d'
      rw [ite_eq_left hd] at h6
      rw [← h6, ← sum_add_distrib]
      refine sum_congr rfl fun d' _ => ?_
      split_ifs <;> ring
    simp only [modularityGeneric, ite_true, mul_one, sum_sub_distrib]
    rw [hdeg hG, h1, one_div, inv_mul_eq_div]
    congr 1
    linarith

/-- The number of edges between two classes of degrees, each edge within a class counted twice, has
over the stub-labeled loopy multigraphs the expected value that the pairs of vertices add up to. -/
theorem stubExpectation_degreeClassEdges (heven : Even (∑ i, k i)) (d d' : ℕ) :
    (if d = d' then 2 else 1) * stubExpectation k (fun G => degreeClassEdges k G d d') =
      ∑ i with k i = d, ∑ j with k j = d',
        (if i = j then (k i * (k i - 1) : ℝ) else k i * k j) / (2 * numEdges k - 1) := by
  simp only [← stubExpectation_adjacency heven]
  simp only [stubExpectation, ← sum_div]
  rw [mul_div_assoc']
  congr 1
  rw [mul_sum, sum_congr rfl fun i _ => sum_comm, sum_comm]
  refine sum_congr rfl fun E _ => ?_
  have h := sum_adjacency_class (k := k) (unlabel E) d d'
  rw [← Nat.cast_inj (R := ℝ)] at h
  push_cast at h
  exact h.symm

/-- **Section 5.3** (`q_ckk_double`). Equation (7) does not extend equation (6), even when the numbers
`C_{d,d}` count each edge twice. For the degree sequence `{3,3,2,2}`, the graph with the edge `(0,1)`
and a self-loop at each vertex, and the groups `{0,1}` and `{2,3}`, equation (6) gives `12/25`. With
the expected numbers of edges over the stub-labeled loopy multigraphs, equation (7) gives `23/30`, and
`8/15` when `C_{d,d}` counts each edge twice. -/
theorem modularityGeneric_double :
    let k : Fin 4 → ℕ := ![3, 3, 2, 2]
    let G : LoopyMultigraph (Fin 4) := {s(0, 0), s(0, 1), s(1, 1), s(2, 2), s(3, 3)}
    let g : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    let C : ℕ → ℕ → ℝ := fun d d' => stubExpectation k fun H => degreeClassEdges k H d d'
    G ∈ vertexSpace .loopyMultigraph k ∧ modularity k G g = 12 / 25 ∧
      modularityGeneric k C G g = 23 / 30 ∧
      modularityGeneric k (fun d d' => (if d = d' then 2 else 1) * C d d') G g = 8 / 15 := by
  intro k G g C
  have hM : numEdges k = 5 := by decide
  have hf3 : ({i | k i = 3} : Finset (Fin 4)) = {0, 1} := by decide
  have hf2 : ({i | k i = 2} : Finset (Fin 4)) = {2, 3} := by decide
  have hC3 : C 3 3 = 5 / 3 := by
    have h := stubExpectation_degreeClassEdges (k := k) (by decide) 3 3
    rw [hf3, hM] at h
    norm_num [k] at h
    simp only [C, k]
    linarith
  have hC2 : C 2 2 = 2 / 3 := by
    have h := stubExpectation_degreeClassEdges (k := k) (by decide) 2 2
    rw [hf2, hM] at h
    norm_num [k] at h
    simp only [C, k]
    linarith
  have hn3 : numOfDegree k 3 = 2 := by decide
  have hn2 : numOfDegree k 2 = 2 := by decide
  have hA : adjacency G 0 0 = 2 ∧ adjacency G 0 1 = 1 ∧ adjacency G 1 0 = 1 ∧ adjacency G 1 1 = 2 ∧
      adjacency G 2 2 = 2 ∧ adjacency G 2 3 = 0 ∧ adjacency G 3 2 = 0 ∧ adjacency G 3 3 = 2 := by
    decide
  obtain ⟨h00, h01, h10, h11, h22, h23, h32, h33⟩ := hA
  have hk : k 0 = 3 ∧ k 1 = 3 ∧ k 2 = 2 ∧ k 3 = 2 := by decide
  have hg : g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 1 ∧ g 3 = 1 := by decide
  refine ⟨mem_vertexSpace.2 ⟨by decide, allows_loopyMultigraph _⟩, ?_, ?_, ?_⟩
  · rw [modularity, hM]
    simp only [Fin.sum_univ_four, h00, h01, h10, h11, h22, h23, h32, h33, hk, hg]
    norm_num
  · rw [modularityGeneric, hM]
    simp only [Fin.sum_univ_four, h00, h01, h10, h11, h22, h23, h32, h33, hk, hg, hn3, hn2, hC3,
      hC2]
    norm_num
  · rw [modularityGeneric, hM]
    simp only [Fin.sum_univ_four, h00, h01, h10, h11, h22, h23, h32, h33, hk, hg, hn3, hn2, hC3,
      hC2]
    norm_num

/-- **Section 5.3** (`simple_expectation`). For bounded degree sequences the expected number of
edges between two vertices in the space of simple graphs is asymptotically `k_i k_j / 2M`: the
difference is at most a constant, which depends only on the largest degree, divided by `M²`. The
paper cites Newman 2010; the proof here counts the switchings between the simple graphs with the
edge `(i,j)` and those without it. -/
theorem mean_weight_simple (Δ : ℕ) :
    ∃ C : ℝ, ∀ (n : ℕ) (k : Fin n → ℕ), (∀ i, k i ≤ Δ) → (vertexSpace .simple k).Nonempty →
      ∀ i j, i ≠ j →
        |(∑ G ∈ vertexSpace .simple k, (weight G i j : ℝ)) / #(vertexSpace .simple k) -
          k i * k j / (2 * numEdges k)| ≤ C / (numEdges k : ℝ) ^ 2 := by
  set c : ℝ := 2 * (Δ * (Δ + 1)) with hc
  set C₁ : ℝ := (c + Δ ^ 2) * Δ ^ 2 + Δ ^ 2 * (Δ + Δ ^ 2) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨C₁ + (1 + Δ ^ 2) * (c + 4) ^ 2, fun n k hk hne i j hij => ?_⟩
  have hX : ∑ G ∈ vertexSpace .simple k, (weight G i j : ℝ) =
      #{G ∈ vertexSpace .simple k | s(i, j) ∈ G} := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun G hG => ?_
    rw [← adjacency_of_ne G hij, adjacency_of_allows_simple (mem_vertexSpace.1 hG).2]
  have hXY := card_filter_add_card_filter_not (s := vertexSpace .simple k) fun G => s(i, j) ∈ G
  rw [hX]
  set x : ℝ := ((#{G ∈ vertexSpace .simple k | s(i, j) ∈ G} : ℕ) : ℝ) with hx
  set y : ℝ := ((#{G ∈ vertexSpace .simple k | s(i, j) ∉ G} : ℕ) : ℝ) with hy
  set N : ℝ := ((#(vertexSpace .simple k) : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast card_pos.2 hne
  have hxy : x + y = N := by rw [hx, hy, hN]; exact_mod_cast hXY
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hy0 : 0 ≤ y := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ k i * k j := by positivity
  have hK : (k i * k j : ℝ) ≤ Δ ^ 2 := by
    rw [sq]; exact_mod_cast Nat.mul_le_mul (hk i) (hk j)
  rcases Nat.eq_zero_or_pos (numEdges k) with h0 | hpos
  · -- No edge at all.
    have : #{G ∈ vertexSpace .simple k | s(i, j) ∈ G} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro G hG h
      have h1 := card_eq_numEdges (mem_vertexSpace.1 hG).1
      rw [h0, Multiset.card_eq_zero] at h1
      rw [h1] at h
      exact Multiset.notMem_zero _ h
    rw [hx, this, h0]
    simp
  set m : ℝ := ((numEdges k : ℕ) : ℝ) with hm
  have hm1 : 1 ≤ m := by rw [hm]; exact_mod_cast hpos
  by_cases hM : 2 * (Δ * (Δ + 1)) + 4 ≤ numEdges k
  · -- The switchings.
    obtain ⟨h1, h2⟩ := card_mul_two_mul_numEdges (k := k) hk hij
    have h3 := sum_card_blocked_mul_le (k := k) hk hM hij
    have h4 : #{G ∈ vertexSpace .simple k | s(i, j) ∈ G} * numEdges k ≤
        Δ ^ 2 * #(vertexSpace .simple k) := by
      simpa [numContaining] using
        numContaining_insert_mul_numEdges_le hk hM (F := ∅) (by simp) hij (notMem_empty _)
    set B : ℕ := ∑ G ∈ vertexSpace .simple k with s(i, j) ∉ G,
      #{p : Fin n × Fin n | s(i, p.1) ∈ G ∧ s(j, p.2) ∈ G ∧ (p.1 = p.2 ∨ s(p.1, p.2) ∈ G)}
    have h1' : x * (2 * m) + B ≤ y * (k i * k j) + x * c := by
      rw [hx, hy, hm, hc]; exact_mod_cast h1
    have h2' : y * (k i * k j) ≤ x * (2 * m) + B := by rw [hx, hy, hm]; exact_mod_cast h2
    have h3' : B * m ≤ Δ ^ 2 * (Δ + Δ ^ 2) * N := by rw [hm, hN]; exact_mod_cast h3
    have h4' : x * m ≤ Δ ^ 2 * N := by rw [hx, hm, hN]; exact_mod_cast h4
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    have hc0 : 0 ≤ c := by positivity
    have h5 : |x * (2 * m) - N * (k i * k j)| ≤ (c + Δ ^ 2) * x + B := by
      have h6 : x * (k i * k j) ≤ x * Δ ^ 2 := by gcongr
      have h7 : 0 ≤ x * (k i * k j) := by positivity
      have h8 : 0 ≤ c * x := by positivity
      have h9 : 0 ≤ (Δ : ℝ) ^ 2 * x := by positivity
      rw [abs_le, ← hxy]
      constructor <;> nlinarith
    have h6 : |x * (2 * m) - N * (k i * k j)| * m ≤ C₁ * N := by
      calc _ ≤ ((c + Δ ^ 2) * x + B) * m := by gcongr
        _ = (c + Δ ^ 2) * (x * m) + B * m := by ring
        _ ≤ (c + Δ ^ 2) * (Δ ^ 2 * N) + Δ ^ 2 * (Δ + Δ ^ 2) * N := by gcongr
        _ = C₁ * N := by rw [hC₁]; ring
    rw [div_sub_div _ _ hN0.ne' (by positivity), abs_div, abs_of_pos (a := N * (2 * m))
      (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ = |x * (2 * m) - N * (k i * k j)| * m * m := by ring
      _ ≤ C₁ * N * m := by gcongr
      _ ≤ (C₁ + (1 + Δ ^ 2) * (c + 4) ^ 2) * (N * (2 * m)) := by
        have h7 : 0 ≤ (1 + (Δ : ℝ) ^ 2) * (c + 4) ^ 2 * (N * (2 * m)) := by positivity
        have h8 : 0 ≤ C₁ * N * m := by positivity
        nlinarith
  · -- Few edges.
    have hmc : m ≤ c + 4 := by
      rw [hm, hc]; exact_mod_cast (not_le.1 hM).le
    have h1 : x / N ≤ 1 := by rw [div_le_one hN0]; linarith
    have h2 : 0 ≤ x / N := by positivity
    have h3 : (k i * k j : ℝ) / (2 * m) ≤ Δ ^ 2 := by
      refine (div_le_self hK0 (by linarith)).trans hK
    have h4 : 0 ≤ (k i * k j : ℝ) / (2 * m) := by positivity
    calc |x / N - k i * k j / (2 * m)| ≤ 1 + Δ ^ 2 := by
          rw [abs_le]; constructor <;> linarith
      _ ≤ (C₁ + (1 + Δ ^ 2) * (c + 4) ^ 2) / m ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          have h5 : m ^ 2 ≤ (c + 4) ^ 2 := by gcongr
          have h6 : (1 + (Δ : ℝ) ^ 2) * m ^ 2 ≤ (1 + Δ ^ 2) * (c + 4) ^ 2 := by gcongr
          linarith

end Fosdick2018
