module

public import Fosdick2018.Section1.StubMatching
public import Fosdick2018.Section2.Remarks
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Section 1.3: the number of graphs that are not simple, in large graphs -/

@[expose] public section

open Finset Filter Topology

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-! ### The expected numbers of self-loops and of parallel edges -/

/-- The ordered pairs of different stubs of one vertex. -/
def mat_loopPairs (k : V → ℕ) : Finset (Stub k × Stub k) := {p | p.1 ≠ p.2 ∧ p.1.1 = p.2.1}

/-- The ways to choose two edges `(a,b)` and `(c,d)` between different stubs that become parallel
edges: `a` and `c` are stubs of one vertex, and `b` and `d` are stubs of one vertex. -/
def mat_parallelPairs (k : V → ℕ) : Finset ((Stub k × Stub k) × (Stub k × Stub k)) :=
  {q | [q.1.1, q.1.2, q.2.1, q.2.2].Nodup ∧ q.1.1.1 = q.2.1.1 ∧ q.1.2.1 = q.2.2.1}

theorem mat_card_loopPairs (k : V → ℕ) : #(mat_loopPairs k) = pairSum k := by
  have h : ∀ a : Stub k, #{b : Stub k | a ≠ b ∧ a.1 = b.1} = k a.1 - 1 := by
    rintro ⟨i, s⟩
    have : ({b : Stub k | ⟨i, s⟩ ≠ b ∧ i = b.1} : Finset (Stub k)) =
        (univ.erase s).map ⟨Sigma.mk i, sigma_mk_injective⟩ := by
      ext ⟨j, t⟩
      simp only [mem_filter, mem_univ, true_and, Finset.mem_map, mem_erase, and_true,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨t, fun h' => h (h' ▸ rfl), rfl⟩
      · rintro ⟨t', h', h⟩
        obtain ⟨rfl, h⟩ := Sigma.mk.inj h
        obtain rfl := eq_of_heq h
        exact ⟨fun h => h' (eq_of_heq (Sigma.mk.inj h).2).symm, rfl⟩
    rw [this, card_map, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [mat_loopPairs, card_filter, Fintype.sum_prod_type]
  simp only [← card_filter, h, Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, pairSum]

theorem mat_card_parallelPairs_le (k : V → ℕ) : #(mat_parallelPairs k) ≤ pairSum k ^ 2 := by
  rw [← mat_card_loopPairs, sq, ← card_product]
  refine card_le_card_of_injOn (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))) (fun q hq => ?_) ?_
  · simp only [mat_parallelPairs, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hq
    simp only [mem_coe, mem_product, mat_loopPairs, mem_filter, mem_univ, true_and]
    grind
  · intro q _ q' _ h
    simp only [Prod.mk.injEq] at h
    grind

/-- A stub-labeled graph that is not simple connects two stubs of one vertex, in two orders, or it
has parallel edges, which can be chosen in two orders and written in two ways. -/
theorem mat_four_le_of_not_simple {E : LoopyMultigraph (Stub k)}
    (hE : E ∈ stubSpace .loopyMultigraph k) (hs : ¬ Kind.simple.Allows (unlabel E)) :
    4 ≤ 2 * #{p ∈ mat_loopPairs k | s(p.1, p.2) ∈ E} +
      #{q ∈ mat_parallelPairs k | s(q.1.1, q.1.2) ∈ E ∧ s(q.2.1, q.2.2) ∈ E} := by
  have hd := (mem_stubSpace.1 hE).1
  have hm : E ∈ matchings univ := by rwa [← coe_stubSpace_loopyMultigraph, mem_coe]
  rw [allows_simple, not_and_or] at hs
  rcases hs with hs | hs
  · push Not at hs
    obtain ⟨e', he', hdiag⟩ := hs
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 he'
    induction e with
    | h a b =>
      have hab : a.1 = b.1 := hdiag
      have hne := (ends_of_mem_matchings hm he).1
      have h1 : ({(a, b), (b, a)} : Finset (Stub k × Stub k)) ⊆
          {p ∈ mat_loopPairs k | s(p.1, p.2) ∈ E} := by
        intro p hp
        rw [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · simp [mat_loopPairs, hne, hab, he]
        · simp [mat_loopPairs, hne.symm, hab, Sym2.eq_swap (a := b), he]
      have h2 := card_le_card h1
      rw [card_pair fun h => hne (Prod.mk.inj h).1] at h2
      omega
  · rw [unlabel, Multiset.nodup_map_iff_inj_on (nodup_of_mem_matchings hm)] at hs
    push Not at hs
    obtain ⟨e, he, f, hf, hef, hne⟩ := hs
    obtain ⟨a, b, c, d, hac, hbd, rfl, rfl⟩ : ∃ a b c d : Stub k, a.1 = c.1 ∧ b.1 = d.1 ∧
        s(a, b) = e ∧ s(c, d) = f := by
      induction e with
      | h a b =>
        induction f with
        | h c d =>
          rcases Sym2.eq_iff.1 hef with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨a, b, c, d, h1, h2, rfl, rfl⟩
          · exact ⟨a, b, d, c, h1, h2, rfl, Sym2.eq_swap⟩
    obtain ⟨hab, hac', had, hbc, hbd', hcd⟩ := ends_ne hd
      (pair_le_iff.2 ⟨he, (Multiset.mem_erase_of_ne (Ne.symm hne)).2 hf⟩)
    have h1 : ({((a, b), (c, d)), ((c, d), (a, b)), ((b, a), (d, c)), ((d, c), (b, a))} :
        Finset ((Stub k × Stub k) × (Stub k × Stub k))) ⊆
          {q ∈ mat_parallelPairs k | s(q.1.1, q.1.2) ∈ E ∧ s(q.2.1, q.2.2) ∈ E} := by
      intro q hq
      simp only [mem_insert, mem_singleton] at hq
      simp only [mat_parallelPairs, mem_filter, mem_univ, true_and, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      have he' : s(b, a) ∈ E := Sym2.eq_swap ▸ he
      have hf' : s(d, c) ∈ E := Sym2.eq_swap ▸ hf
      rcases hq with rfl | rfl | rfl | rfl <;> grind
    have h2 := card_le_card h1
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair] at h2
    · omega
    all_goals simp only [mem_insert, mem_singleton, Prod.mk.injEq, ne_eq]; grind

/-- The union bound over the self-loops and the pairs of parallel edges. -/
theorem mat_four_mul_card_not_simple_le (k : V → ℕ) :
    4 * #{E ∈ stubSpace .loopyMultigraph k | ¬ Kind.simple.Allows (unlabel E)} ≤
      2 * ∑ p ∈ mat_loopPairs k, #{E ∈ stubSpace .loopyMultigraph k | s(p.1, p.2) ∈ E} +
        ∑ q ∈ mat_parallelPairs k,
          #{E ∈ stubSpace .loopyMultigraph k | s(q.1.1, q.1.2) ∈ E ∧ s(q.2.1, q.2.2) ∈ E} := by
  have h1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := stubSpace .loopyMultigraph k) (t := mat_loopPairs k) fun E p => s(p.1, p.2) ∈ E
  have h2 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := stubSpace .loopyMultigraph k) (t := mat_parallelPairs k)
    fun E q => s(q.1.1, q.1.2) ∈ E ∧ s(q.2.1, q.2.2) ∈ E
  simp only [bipartiteAbove, bipartiteBelow] at h1 h2
  rw [← h1, ← h2, mul_sum, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
  refine (sum_le_sum fun E hE => ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
  exact mat_four_le_of_not_simple (mem_filter.1 hE).1 (mem_filter.1 hE).2

/-- The first moments of the numbers of self-loops and of pairs of
parallel edges bound the proportion of the stub-labeled graphs that are not simple
(`nonsimple_bound`). -/
theorem nonsimpleProportion_le (heven : Even (∑ i, k i)) (hM : 2 ≤ numEdges k) :
    nonsimpleProportion k ≤ pairSum k / (2 * (2 * numEdges k - 1)) +
      (pairSum k : ℝ) ^ 2 / (4 * (2 * numEdges k - 1) * (2 * numEdges k - 3)) := by
  have hN : ∑ i, k i = 2 * numEdges k := by
    rw [numEdges, Nat.mul_div_cancel' heven.two_dvd]
  have hT : (0 : ℝ) < #(stubSpace .loopyMultigraph k) := by
    exact_mod_cast card_pos.2 (stubSpace_nonempty_iff.2 heven)
  have hM' : (2 : ℝ) ≤ numEdges k := by exact_mod_cast hM
  have h1 : (0 : ℝ) < 2 * numEdges k - 1 := by linarith
  have h3 : (0 : ℝ) < 2 * numEdges k - 3 := by linarith
  have c1 : ((2 * numEdges k - 1 : ℕ) : ℝ) = 2 * numEdges k - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c3 : ((2 * numEdges k - 3 : ℕ) : ℝ) = 2 * numEdges k - 3 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hp : ∀ p ∈ mat_loopPairs k, (#{E ∈ stubSpace .loopyMultigraph k | s(p.1, p.2) ∈ E} : ℝ) =
      #(stubSpace .loopyMultigraph k) / (2 * numEdges k - 1) := by
    intro p hp
    rw [eq_div_iff h1.ne', ← c1, ← hN]
    exact_mod_cast card_stubSpace_mem (mem_filter.1 hp).2.1
  have hq : ∀ q ∈ mat_parallelPairs k,
      (#{E ∈ stubSpace .loopyMultigraph k | s(q.1.1, q.1.2) ∈ E ∧ s(q.2.1, q.2.2) ∈ E} : ℝ) =
      #(stubSpace .loopyMultigraph k) / ((2 * numEdges k - 1) * (2 * numEdges k - 3)) := by
    intro q hq
    rw [eq_div_iff (mul_pos h1 h3).ne', ← c1, ← c3, ← hN]
    exact_mod_cast card_stubSpace_mem_mem (mem_filter.1 hq).2.1
  have h := mat_four_mul_card_not_simple_le k
  rify at h
  rw [sum_congr rfl hp, sum_congr rfl hq, sum_const, sum_const, mat_card_loopPairs, nsmul_eq_mul,
    nsmul_eq_mul] at h
  have hQ : (#(mat_parallelPairs k) : ℝ) ≤ (pairSum k : ℝ) ^ 2 := by
    exact_mod_cast mat_card_parallelPairs_le k
  have h' : (#(mat_parallelPairs k) : ℝ) * (#(stubSpace .loopyMultigraph k) /
      ((2 * numEdges k - 1) * (2 * numEdges k - 3))) ≤ (pairSum k : ℝ) ^ 2 *
        (#(stubSpace .loopyMultigraph k) / ((2 * numEdges k - 1) * (2 * numEdges k - 3))) := by
    gcongr
  rw [nonsimpleProportion, div_le_iff₀ hT]
  calc _ ≤ (2 * (pairSum k * (#(stubSpace .loopyMultigraph k) / (2 * numEdges k - 1))) +
        (pairSum k : ℝ) ^ 2 * (#(stubSpace .loopyMultigraph k) /
          ((2 * numEdges k - 1) * (2 * numEdges k - 3)))) / 4 := by linarith
    _ = _ := by field_simp; ring

/-! ### The swaps between simple graphs and graphs with a self-loop -/

omit [DecidableEq V] in
theorem mat_two_mul_sum_choose_two (k : V → ℕ) : 2 * ∑ i, (k i).choose 2 = pairSum k := by
  rw [mul_sum, pairSum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]

omit [Fintype V] in
/-- A swap from a simple graph to a graph with the self-loop `(a,b)` removes the edges `(a,c)` and
`(b,d)` of the simple graph and adds `(a,b)` and `(c,d)`. -/
theorem mat_exists_of_isSwap_loop {E F : LoopyMultigraph (Stub k)}
    (hE : Kind.simple.Allows (unlabel E)) (h : IsSwap E F) {a b : Stub k} (hab : a.1 = b.1)
    (hF : s(a, b) ∈ F) :
    ∃ (R : LoopyMultigraph (Stub k)) (c d : Stub k),
      E = R + {s(a, c), s(b, d)} ∧ F = R + {s(a, b), s(c, d)} := by
  obtain ⟨R, u, v, x, y, rfl, rfl⟩ := isSwap_iff_exists_add.1 h
  have hR : s(a, b) ∉ R := fun h' => (allows_simple.1 hE).1 _
    (Multiset.mem_map_of_mem _ (Multiset.mem_add.2 (.inl h'))) hab
  have h' := (Multiset.mem_add.1 hF).resolve_left hR
  rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h'
  rcases h' with h' | h' <;> rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨R, v, y, rfl, rfl⟩
  · exact ⟨R, y, v, by rw [Multiset.pair_comm], by
      rw [Sym2.eq_swap (a := a), Sym2.eq_swap (a := y)]⟩
  · exact ⟨R, u, x, by rw [Sym2.eq_swap (a := a), Sym2.eq_swap (a := b)], by
      rw [Multiset.pair_comm]⟩
  · exact ⟨R, x, u, by rw [Sym2.eq_swap (a := a), Sym2.eq_swap (a := b), Multiset.pair_comm], by
      rw [Sym2.eq_swap (a := a), Sym2.eq_swap (a := x), Multiset.pair_comm]⟩

open Classical in
/-- A graph with a self-loop `(a,b)` has at most `2 (M - 1)` swaps to simple graphs: each is given
by the stub `c`, other than `a` and `b`, that the simple graph connects to `a`. -/
theorem mat_card_isSwap_simple_le {F : LoopyMultigraph (Stub k)}
    (hF : F ∈ stubSpace .loopyMultigraph k) {a b : Stub k} (hab : a.1 = b.1) (h : s(a, b) ∈ F) :
    #{E ∈ stubSpace .simple k | IsSwap E F} ≤ 2 * (numEdges k - 1) := by
  have hmem : ∀ {E}, E ∈ stubSpace .loopyMultigraph k → E ∈ matchings univ := fun {E} hE => by
    rwa [← coe_stubSpace_loopyMultigraph, mem_coe]
  have hne := (ends_of_mem_matchings (hmem hF) h).1
  have hc : #(univ \ {a, b} : Finset (Stub k)) = 2 * (numEdges k - 1) := by
    rw [card_sdiff_of_subset (subset_univ _), card_pair hne, card_univ_stub, numEdges]
    obtain ⟨m, hm⟩ := stubSpace_nonempty_iff.1 ⟨F, hF⟩
    omega
  rw [← hc]
  refine card_le_card_of_forall_subsingleton (fun E c => s(a, c) ∈ E) (fun E hE => ?_)
    fun c _ E hE E' hE' => ?_
  · obtain ⟨hE, hEF⟩ := mem_filter.1 hE
    obtain ⟨R, c, d, hR, -⟩ := mat_exists_of_isSwap_loop (mem_stubSpace.1 hE).2 hEF hab h
    have hle : {s(a, c), s(b, d)} ≤ E := hR ▸ Multiset.le_add_left _ R
    have h1 := ends_ne (mem_stubSpace.1 hE).1 hle
    refine ⟨c, ?_, Multiset.mem_of_le hle (by simp)⟩
    exact Finset.mem_sdiff.2 ⟨mem_univ _, by simp only [mem_insert, mem_singleton]; grind⟩
  · obtain ⟨hE₁, hcE⟩ : E ∈ _ ∧ s(a, c) ∈ E := hE
    obtain ⟨hE₁', hcE'⟩ : E' ∈ _ ∧ s(a, c) ∈ E' := hE'
    obtain ⟨hE₂, hEF⟩ := mem_filter.1 hE₁
    obtain ⟨hE₂', hEF'⟩ := mem_filter.1 hE₁'
    have hm := hmem (stubSpace_subset _ _ hE₂)
    have hm' := hmem (stubSpace_subset _ _ hE₂')
    obtain ⟨R, c₁, d, hR₁, hR₂⟩ := mat_exists_of_isSwap_loop (mem_stubSpace.1 hE₂).2 hEF hab h
    obtain ⟨R', c₂, d', hR₁', hR₂'⟩ := mat_exists_of_isSwap_loop (mem_stubSpace.1 hE₂').2 hEF' hab h
    obtain rfl : c = c₁ := eq_of_mem_matchings hm hcE (hR₁ ▸ by simp)
    obtain rfl : c = c₂ := eq_of_mem_matchings hm' hcE' (hR₁' ▸ by simp)
    obtain rfl : d = d' :=
      eq_of_mem_matchings (hmem hF) (a := c) (hR₂ ▸ by simp) (hR₂' ▸ by simp)
    rw [hR₁, hR₁', add_left_injective _ (hR₂.symm.trans hR₂')]

/-- Each stub-labeled simple graph has `∑ C(k_i, 2)` swaps to graphs with a self-loop, and each
graph with a self-loop has at most `2 (M - 1)` swaps to simple graphs (`nonsimple_lower_bound`). -/
theorem card_simple_mul_le (k : V → ℕ) :
    #(stubSpace .simple k) * ∑ i, (k i).choose 2 ≤
      2 * (numEdges k - 1) *
        #{E ∈ stubSpace .loopyMultigraph k | ¬ Kind.simple.Allows (unlabel E)} := by
  classical
  have hloop : ∀ {F : LoopyMultigraph (Stub k)}, (∃ i, 0 < weight (unlabel F) i i) →
      ∃ a b : Stub k, a.1 = b.1 ∧ s(a, b) ∈ F := by
    rintro F ⟨i, hi⟩
    obtain ⟨e, he, h⟩ := Multiset.mem_map.1 (Multiset.count_pos.1 hi)
    induction e with
    | h a b =>
      rw [Sym2.map_mk, Sym2.eq_iff] at h
      exact ⟨a, b, by grind, he⟩
  set T : Finset (LoopyMultigraph (Stub k)) :=
    {F ∈ stubSpace .loopyMultigraph k | ∃ i, 0 < weight (unlabel F) i i} with hT
  have h := card_mul_le_card_mul (s := stubSpace .simple k) (t := T) (fun E F => IsSwap E F)
    (m := ∑ i, (k i).choose 2) (n := 2 * (numEdges k - 1)) (fun E hE => ?_) (fun F hF => ?_)
  · refine h.trans ?_
    rw [mul_comm]
    refine Nat.mul_le_mul_left _ (card_le_card fun F hF => ?_)
    obtain ⟨hF, hi⟩ := mem_filter.1 hF
    obtain ⟨a, b, hab, h⟩ := hloop hi
    exact mem_filter.2 ⟨hF, fun hs => (allows_simple.1 hs).1 _ (Multiset.mem_map_of_mem _ h) hab⟩
  · rw [← ncard_swaps_creating_loops_simple hE, ← Set.ncard_coe_finset]
    refine le_of_eq (congrArg _ ?_)
    ext F
    simp only [bipartiteAbove, hT, coe_filter, mem_filter, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2⟩ => ⟨⟨?_, h2⟩, h1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    exact mem_stubSpace.2 ⟨fun s => (h1.degree_eq s).trans ((mem_stubSpace.1 hE).1 s),
      allows_loopyMultigraph _⟩
  · obtain ⟨hF, hi⟩ := mem_filter.1 hF
    obtain ⟨a, b, hab, h⟩ := hloop hi
    exact mat_card_isSwap_simple_le hF hab h

/-! ### Large graphs -/

theorem mat_nonsimpleProportion_nonneg (k : V → ℕ) : 0 ≤ nonsimpleProportion k := by
  rw [nonsimpleProportion]; positivity

theorem mat_nonsimpleProportion_le_one (k : V → ℕ) : nonsimpleProportion k ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast card_le_card (filter_subset _ _)) (Nat.cast_nonneg _)

/-- The bound on the proportion of the graphs that are not simple, in terms of the ratio
`∑ k_i (k_i - 1) / M`. -/
theorem mat_nonsimpleProportion_le_ratio (heven : Even (∑ i, k i)) :
    nonsimpleProportion k ≤
      (pairSum k / numEdges k : ℝ) / 2 + (pairSum k / numEdges k : ℝ) ^ 2 := by
  have hρ : (0 : ℝ) ≤ pairSum k / numEdges k := by positivity
  rcases (pairSum k).eq_zero_or_pos with h0 | h0
  · have h1 : #(mat_loopPairs k) = 0 := (mat_card_loopPairs k).trans h0
    have h2 : #(mat_parallelPairs k) = 0 := by
      simpa [h0] using mat_card_parallelPairs_le k
    have h := mat_four_mul_card_not_simple_le k
    rw [card_eq_zero.1 h1, card_eq_zero.1 h2, sum_empty, sum_empty] at h
    rw [nonsimpleProportion, show #{E ∈ stubSpace .loopyMultigraph k |
      ¬ Kind.simple.Allows (unlabel E)} = 0 by omega, Nat.cast_zero, zero_div]
    positivity
  · have hM : 1 ≤ numEdges k := by
      by_contra hM
      have h1 : ∑ i, k i = 0 := by
        obtain ⟨m, hm⟩ := heven
        rw [numEdges] at hM
        omega
      refine h0.ne' (sum_eq_zero fun i _ => ?_)
      rw [sum_eq_zero_iff.1 h1 i (mem_univ i), zero_mul]
    rcases hM.eq_or_lt with hM | hM
    · have h1 : (1 : ℝ) ≤ pairSum k / numEdges k := by
        rw [← hM, Nat.cast_one, div_one]; exact_mod_cast h0
      nlinarith [mat_nonsimpleProportion_le_one k]
    · refine (nonsimpleProportion_le heven hM).trans ?_
      have hM' : (2 : ℝ) ≤ numEdges k := by exact_mod_cast hM
      rw [div_pow, div_div]
      refine add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith))
        (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
      nlinarith

theorem mat_card_simple_add_card_not_simple (k : V → ℕ) :
    #(stubSpace .simple k) +
        #{E ∈ stubSpace .loopyMultigraph k | ¬ Kind.simple.Allows (unlabel E)} =
      #(stubSpace .loopyMultigraph k) := by
  rw [← card_filter_add_card_filter_not (s := stubSpace .loopyMultigraph k)
    fun E => Kind.simple.Allows (unlabel E)]
  congr 2
  ext E
  simp [mem_stubSpace]

/-- The bound on the ratio `∑ k_i (k_i - 1) / M` when at most half of the graphs are not simple. -/
theorem mat_ratio_le_nonsimpleProportion (heven : Even (∑ i, k i))
    (h : nonsimpleProportion k ≤ 1 / 2) :
    (pairSum k / numEdges k : ℝ) ≤ 8 * nonsimpleProportion k := by
  have hT : (0 : ℝ) < #(stubSpace .loopyMultigraph k) := by
    exact_mod_cast card_pos.2 (stubSpace_nonempty_iff.2 heven)
  have h1 := card_simple_mul_le k
  have h2 := mat_card_simple_add_card_not_simple k
  have h4 : #(stubSpace .simple k) * pairSum k ≤ 4 * numEdges k *
      #{E ∈ stubSpace .loopyMultigraph k | ¬ Kind.simple.Allows (unlabel E)} := by
    rw [← mat_two_mul_sum_choose_two]
    calc _ = 2 * (#(stubSpace .simple k) * ∑ i, (k i).choose 2) := by ring
      _ ≤ 2 * (2 * numEdges k *
          #{E ∈ stubSpace .loopyMultigraph k | ¬ Kind.simple.Allows (unlabel E)}) := by
        refine Nat.mul_le_mul_left 2 (h1.trans ?_)
        gcongr
        omega
      _ = _ := by ring
  rw [nonsimpleProportion] at h ⊢
  rify at h2 h4
  rcases (numEdges k).eq_zero_or_pos with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]; positivity
  · have h0' : (0 : ℝ) < numEdges k := by exact_mod_cast h0
    rw [div_le_iff₀ hT] at h
    rw [div_le_iff₀ h0', mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hT]
    have h5 : (#(stubSpace .loopyMultigraph k) : ℝ) / 2 ≤ #(stubSpace .simple k) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α := ℝ) (pairSum k))]

/-- **Section 1.3** (`nonsimple_small`). Along a sequence of degree sequences, the proportion of the
stub-labeled graphs with self-loops or multiedges tends to zero if and only if `∑ k_i (k_i - 1)` is
small compared with `M`. The paper states, after Bollobás 1980, that these graphs are asymptotically
few for degrees that do "not grow too quickly", which is not enough (`nonsimple_not_small`). -/
theorem nonsimple_small_iff {n : ℕ → ℕ} (k : ∀ t, Fin (n t) → ℕ)
    (heven : ∀ t, Even (∑ i, k t i)) :
    Tendsto (fun t => nonsimpleProportion (k t)) atTop (𝓝 0) ↔
      Tendsto (fun t => (pairSum (k t) : ℝ) / numEdges (k t)) atTop (𝓝 0) := by
  constructor
  · intro h
    have h8 := h.const_mul 8
    rw [mul_zero] at h8
    refine squeeze_zero' (.of_forall fun t => by positivity) ?_ h8
    filter_upwards [h.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    exact mat_ratio_le_nonsimpleProportion (heven t) ht
  · intro h
    have h' := (h.div_const 2).add (h.pow 2)
    norm_num at h'
    exact squeeze_zero (fun t => mat_nonsimpleProportion_nonneg _)
      (fun t => mat_nonsimpleProportion_le_ratio (heven t)) h'

/-- **Section 1.3** (`nonsimple_not_small`). The number of stub-labeled graphs with self-loops or
multiedges is not asymptotically small for bounded degrees: when all the degrees are two, at least
one stub-labeled graph in three is not simple, however large the graph. -/
theorem nonsimple_not_small {n : ℕ} (hn : 0 < n) :
    1 / 3 ≤ nonsimpleProportion fun _ : Fin n => 2 := by
  have h1 := card_simple_mul_le fun _ : Fin n => 2
  have h2 := mat_card_simple_add_card_not_simple fun _ : Fin n => 2
  have hT : (0 : ℝ) < #(stubSpace .loopyMultigraph fun _ : Fin n => 2) := by
    exact_mod_cast card_pos.2 (stubSpace_nonempty_iff.2 (by simp))
  have hM : numEdges (fun _ : Fin n => 2) = n := by simp [numEdges]
  rw [hM] at h1
  simp only [Nat.choose_self, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
  have h3 : #(stubSpace .simple fun _ : Fin n => 2) ≤ 2 *
      #{E ∈ stubSpace .loopyMultigraph fun _ : Fin n => 2 |
        ¬ Kind.simple.Allows (unlabel E)} := by
    refine Nat.le_of_mul_le_mul_right (h1.trans ?_) hn
    rw [mul_right_comm]
    gcongr
    omega
  rw [nonsimpleProportion, le_div_iff₀ hT, ← h2]
  rify at h3
  push_cast
  linarith

end Fosdick2018
