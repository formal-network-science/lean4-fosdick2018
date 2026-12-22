module

public import Fosdick2018.Graph.Adjacency
public import Fosdick2018.Graph.Paths
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Switchings of simple graphs, counted

The double edge swap `(i,a), (j,b) ⇝ (i,j), (a,b)` pairs the simple graphs without the edge `(i,j)`
and the simple graphs with it. A graph without `(i,j)` has at most `k_i k_j` choices of `(a,b)`, and
a graph with `(i,j)` has almost `2M` choices, the edges `(a,b)` that are not near `i` and `j`. The
comparison bounds the number of the simple graphs with a given degree sequence that contain a given
edge, also among the graphs that contain a set `F` of edges. -/

@[expose] public section

open Finset

namespace Fosdick2018

section Swap

variable {V : Type*} [DecidableEq V]

theorem mem_swap_of_nodup {G : LoopyMultigraph V} (hG : G.Nodup) {u v x y : V} {e : Sym2 V} :
    e ∈ swap G u v x y ↔
      (e ∈ G ∧ e ≠ s(u, v) ∧ e ≠ s(x, y)) ∨ e = s(u, x) ∨ e = s(v, y) := by
  rw [swap, Multiset.mem_add, Multiset.mem_sub_of_nodup hG]
  simp [Multiset.insert_eq_cons]

/-- A double edge swap that makes two edges that the graph does not have leaves the graph
simple. -/
theorem allows_simple_swap {G : LoopyMultigraph V} (hG : Kind.simple.Allows G) {u v x y : V}
    (hux : u ≠ x) (hvy : v ≠ y) (h1 : s(u, x) ∉ G) (h2 : s(v, y) ∉ G) (hne : s(u, x) ≠ s(v, y)) :
    Kind.simple.Allows (swap G u v x y) := by
  rw [allows_simple] at hG ⊢
  constructor
  · intro e he
    rcases (mem_swap_of_nodup hG.2).1 he with h | rfl | rfl
    · exact hG.1 e h.1
    · rwa [Sym2.mk_isDiag_iff]
    · rwa [Sym2.mk_isDiag_iff]
  · rw [swap, Multiset.nodup_add]
    refine ⟨Multiset.nodup_of_le tsub_le_self hG.2, by simpa using hne, ?_⟩
    rw [Multiset.disjoint_right]
    intro e he he'
    have h3 := Multiset.mem_of_le tsub_le_self he'
    rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact h1 h3
    · exact h2 h3

theorem pair_le_of_mem {G : LoopyMultigraph V} {e f : Sym2 V} (he : e ∈ G) (hf : f ∈ G)
    (hne : e ≠ f) : ({e, f} : LoopyMultigraph V) ≤ G :=
  pair_le_iff.2 ⟨he, (Multiset.mem_erase_of_ne hne.symm).2 hf⟩

end Swap

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-- The switching `(i,a), (j,b) ⇝ (i,j), (a,b)` is a bijection between the graphs without the edge
`(i,j)` and the graphs with it that it applies to, among the simple graphs that contain `F`. -/
theorem card_switch {F : Finset (Sym2 V)} {i j : V} (hij : i ≠ j) (hF : s(i, j) ∉ F) (a b : V) :
    #{G ∈ vertexSpace .simple k | (∀ e ∈ F, e ∈ G) ∧ s(i, j) ∉ G ∧ s(i, a) ∈ G ∧ s(j, b) ∈ G ∧
        s(i, a) ∉ F ∧ s(j, b) ∉ F ∧ a ≠ b ∧ s(a, b) ∉ G} =
      #{G ∈ vertexSpace .simple k | (∀ e ∈ F, e ∈ G) ∧ s(i, j) ∈ G ∧ s(a, b) ∈ G ∧
        s(a, b) ∉ F ∧ s(i, a) ∉ G ∧ s(j, b) ∉ G ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j} := by
  refine card_nbij' (fun G => swap G i a j b) (fun G => swap G i j a b) ?_ ?_ ?_ ?_
  · intro G hG
    simp only [coe_filter, Set.mem_ofPred_eq, mem_vertexSpace] at hG ⊢
    obtain ⟨⟨hd, hs⟩, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hG
    have hloop : ∀ x, s(x, x) ∉ G := fun x h => (allows_simple.1 hs).1 _ h (by simp)
    have hai : a ≠ i := by rintro rfl; exact hloop _ h3
    have hbj : b ≠ j := by rintro rfl; exact hloop _ h4
    have haj : a ≠ j := by rintro rfl; exact h2 h3
    have hbi : b ≠ i := by rintro rfl; exact h2 (Sym2.eq_swap ▸ h4)
    have hne : s(i, a) ≠ s(j, b) := by rw [Ne, Sym2.eq_iff]; grind
    have hne' : s(i, j) ≠ s(a, b) := by rw [Ne, Sym2.eq_iff]; grind
    have hP := pair_le_of_mem h3 h4 hne
    refine ⟨⟨fun l => (degree_swap hP l).trans (hd l),
      allows_simple_swap hs hij h7 h2 h8 hne'⟩, ?_⟩
    simp only [mem_swap_of_nodup (allows_simple.1 hs).2]
    refine ⟨fun e he => .inl ⟨h1 e he, ?_, ?_⟩, .inr (.inl trivial), .inr (.inr trivial), ?_, ?_,
      ?_, hai, haj, hbi, hbj⟩
    · rintro rfl; exact h5 he
    · rintro rfl; exact h6 he
    · exact fun he => h8 (h1 _ he)
    · simp only [Sym2.eq_iff]; grind
    · simp only [Sym2.eq_iff]; grind
  · intro G hG
    simp only [coe_filter, Set.mem_ofPred_eq, mem_vertexSpace] at hG ⊢
    obtain ⟨⟨hd, hs⟩, h1, h2, h3, h4, h5, h6, hai, haj, hbi, hbj⟩ := hG
    have hloop : ∀ x, s(x, x) ∉ G := fun x h => (allows_simple.1 hs).1 _ h (by simp)
    have hab : a ≠ b := by rintro rfl; exact hloop _ h3
    have hne : s(i, a) ≠ s(j, b) := by rw [Ne, Sym2.eq_iff]; grind
    have hne' : s(i, j) ≠ s(a, b) := by rw [Ne, Sym2.eq_iff]; grind
    have hP := pair_le_of_mem h2 h3 hne'
    refine ⟨⟨fun l => (degree_swap hP l).trans (hd l),
      allows_simple_swap hs hai.symm hbj.symm h5 h6 hne⟩, ?_⟩
    simp only [mem_swap_of_nodup (allows_simple.1 hs).2]
    refine ⟨fun e he => .inl ⟨h1 e he, ?_, ?_⟩, ?_, .inr (.inl trivial), .inr (.inr trivial),
      fun he => h5 (h1 _ he), fun he => h6 (h1 _ he), hab, ?_⟩
    · rintro rfl; exact hF he
    · rintro rfl; exact h4 he
    · simp only [Sym2.eq_iff]; grind
    · simp only [Sym2.eq_iff]; grind
  · intro G hG
    simp only [coe_filter, Set.mem_ofPred_eq, mem_vertexSpace] at hG
    obtain ⟨⟨hd, hs⟩, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hG
    refine (swap_swap (pair_le_of_mem h3 h4 ?_)).2
    rw [Ne, Sym2.eq_iff]
    rintro (⟨h, -⟩ | ⟨h, h'⟩)
    · exact hij h
    · subst h'; exact h2 h3
  · intro G hG
    simp only [coe_filter, Set.mem_ofPred_eq, mem_vertexSpace] at hG
    obtain ⟨⟨hd, hs⟩, h1, h2, h3, h4, h5, h6, hai, haj, hbi, hbj⟩ := hG
    refine (swap_swap (pair_le_of_mem h2 h3 ?_)).2
    rw [Ne, Sym2.eq_iff]
    grind

/-! ### The choices of a switching of one graph -/

theorem card_neighbors {G : LoopyMultigraph V} (hG : Kind.simple.Allows G) (i : V) :
    #{a | s(i, a) ∈ G} = degree G i := by
  rw [← sum_adjacency, card_filter]
  exact sum_congr rfl fun j _ => (adjacency_of_allows_simple hG i j).symm

/-- The edges that start in `A`, each edge written in both ways. -/
theorem card_edges_from {G : LoopyMultigraph V} (hG : Kind.simple.Allows G) (A : Finset V) :
    #{p : V × V | s(p.1, p.2) ∈ G ∧ p.1 ∈ A} = ∑ a ∈ A, degree G a := by
  rw [card_filter, Fintype.sum_prod_type, ← univ_inter A, ← sum_ite_mem]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ A
  · rw [ite_eq_left ha, ← card_neighbors hG, card_filter]
    simp [ha]
  · simp [ha]

theorem card_edges_to {G : LoopyMultigraph V} (hG : Kind.simple.Allows G) (A : Finset V) :
    #{p : V × V | s(p.1, p.2) ∈ G ∧ p.2 ∈ A} = ∑ a ∈ A, degree G a := by
  rw [← card_edges_from hG]
  refine card_equiv (Equiv.prodComm V V) fun p => ?_
  simp [Sym2.eq_swap (a := p.1)]

theorem card_edges {G : LoopyMultigraph V} (hG : Kind.simple.Allows G) :
    #{p : V × V | s(p.1, p.2) ∈ G} = 2 * G.card := by
  rw [← sum_degree, ← card_edges_from hG]
  simp

/-- The two ways to write the edges of `F`. -/
theorem card_pairs_le (F : Finset (Sym2 V)) :
    #{p : V × V | s(p.1, p.2) ∈ F} ≤ 2 * #F := by
  refine (card_le_mul_card_image (f := fun p : V × V => s(p.1, p.2)) _ 2 fun e _ => ?_).trans ?_
  · induction e with
    | h x y =>
      refine (card_le_card (t := {(x, y), (y, x)}) fun p hp => ?_).trans card_le_two
      have := (mem_filter.1 hp).2
      rw [Sym2.eq_iff] at this
      simpa [Prod.ext_iff] using this
  · refine Nat.mul_le_mul_left _ (card_le_card fun e he => ?_)
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    exact (mem_filter.1 hp).2

/-- In a graph with the edge `(i,j)`, all the edges but `O(Δ²)` can be chosen for a switching that
removes `(i,j)`. -/
theorem two_mul_card_le {G : LoopyMultigraph V} (hG : Kind.simple.Allows G) {Δ : ℕ}
    (hΔ : ∀ i, degree G i ≤ Δ) (F : Finset (Sym2 V)) {i j : V} (hij : s(i, j) ∈ G) :
    2 * G.card ≤ #{p : V × V | s(p.1, p.2) ∈ G ∧ s(p.1, p.2) ∉ F ∧ s(i, p.1) ∉ G ∧ s(j, p.2) ∉ G ∧
      p.1 ≠ i ∧ p.1 ≠ j ∧ p.2 ≠ i ∧ p.2 ≠ j} + (2 * (Δ * (Δ + 1)) + 2 * #F) := by
  have hN : ∀ l, ∑ a ∈ insert l ({a | s(l, a) ∈ G} : Finset V), degree G a ≤ Δ * (Δ + 1) := by
    intro l
    refine (sum_le_card_nsmul _ _ Δ fun a _ => hΔ a).trans ?_
    rw [smul_eq_mul, mul_comm]
    refine Nat.mul_le_mul_left _ ((card_insert_le _ _).trans ?_)
    rw [card_neighbors hG]
    exact Nat.add_le_add_right (hΔ l) 1
  rw [← card_edges hG]
  calc _ ≤ #(({p : V × V | s(p.1, p.2) ∈ G ∧ s(p.1, p.2) ∉ F ∧ s(i, p.1) ∉ G ∧ s(j, p.2) ∉ G ∧
          p.1 ≠ i ∧ p.1 ≠ j ∧ p.2 ≠ i ∧ p.2 ≠ j} : Finset (V × V)) ∪
        ((({p : V × V | s(p.1, p.2) ∈ G ∧ p.1 ∈ insert i ({a | s(i, a) ∈ G} : Finset V)} :
            Finset (V × V)) ∪
          ({p : V × V | s(p.1, p.2) ∈ G ∧ p.2 ∈ insert j ({a | s(j, a) ∈ G} : Finset V)} :
            Finset (V × V))) ∪
          ({p : V × V | s(p.1, p.2) ∈ F} : Finset (V × V)))) := by
        refine card_le_card fun p hp => ?_
        have hji : s(j, i) ∈ G := Sym2.eq_swap ▸ hij
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_insert] at hp ⊢
        by_cases h1 : p.1 = i
        · exact .inr (.inl (.inl ⟨hp, .inl h1⟩))
        by_cases h2 : s(i, p.1) ∈ G
        · exact .inr (.inl (.inl ⟨hp, .inr h2⟩))
        by_cases h3 : p.2 = j
        · exact .inr (.inl (.inr ⟨hp, .inl h3⟩))
        by_cases h4 : s(j, p.2) ∈ G
        · exact .inr (.inl (.inr ⟨hp, .inr h4⟩))
        by_cases h5 : s(p.1, p.2) ∈ F
        · exact .inr (.inr h5)
        exact .inl ⟨hp, h5, h2, h4, h1, fun h => h2 (h ▸ hij), fun h => h4 (h ▸ hji), h3⟩
    _ ≤ _ := by
        refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_pairs_le F))
        refine (card_union_le _ _).trans ?_
        rw [card_edges_from hG, card_edges_to hG, two_mul]
        exact Nat.add_le_add (hN i) (hN j)

/-- The choices of a neighbor of `i` and of a neighbor of `j`. -/
theorem card_neighbor_pairs {G : LoopyMultigraph V} (hG : Kind.simple.Allows G) (i j : V) :
    #{p : V × V | s(i, p.1) ∈ G ∧ s(j, p.2) ∈ G} = degree G i * degree G j := by
  rw [← card_neighbors hG, ← card_neighbors hG, ← card_product, ← filter_product, univ_product_univ]

/-! ### Counting the switchings -/

/-- The switchings between the simple graphs without and with the edge `(i,j)` that contain `F`,
counted from both sides. -/
theorem sum_card_switch {F : Finset (Sym2 V)} {i j : V} (hij : i ≠ j) (hF : s(i, j) ∉ F) :
    ∑ G ∈ vertexSpace .simple k with (∀ e ∈ F, e ∈ G) ∧ s(i, j) ∈ G,
        #{p : V × V | s(p.1, p.2) ∈ G ∧ s(p.1, p.2) ∉ F ∧ s(i, p.1) ∉ G ∧ s(j, p.2) ∉ G ∧
          p.1 ≠ i ∧ p.1 ≠ j ∧ p.2 ≠ i ∧ p.2 ≠ j} =
      ∑ G ∈ vertexSpace .simple k with (∀ e ∈ F, e ∈ G) ∧ s(i, j) ∉ G,
        #{p : V × V | s(i, p.1) ∈ G ∧ s(j, p.2) ∈ G ∧ s(i, p.1) ∉ F ∧ s(j, p.2) ∉ F ∧
          p.1 ≠ p.2 ∧ s(p.1, p.2) ∉ G} := by
  refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _).trans
    (Eq.trans ?_ (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _).symm)
  refine sum_congr rfl fun p _ => ?_
  rw [bipartiteBelow, bipartiteBelow, filter_filter, filter_filter]
  simpa only [and_assoc] using (card_switch hij hF p.1 p.2).symm

/-- The number of the simple graphs with the degree sequence `k` that contain the edges `F`. -/
def numContaining (k : V → ℕ) (F : Finset (Sym2 V)) : ℕ :=
  #{G ∈ vertexSpace .simple k | ∀ e ∈ F, e ∈ G}

/-- Among the simple graphs that contain `F`, a proportion `O(Δ² / M)` contains a further edge. -/
theorem numContaining_insert_mul_le {Δ : ℕ} (hΔ : ∀ i, k i ≤ Δ) {F : Finset (Sym2 V)} {i j : V}
    (hij : i ≠ j) (hF : s(i, j) ∉ F) :
    numContaining k (insert s(i, j) F) * (2 * numEdges k) ≤ Δ ^ 2 * numContaining k F +
      numContaining k (insert s(i, j) F) * (2 * (Δ * (Δ + 1)) + 2 * #F) := by
  have hins : numContaining k (insert s(i, j) F) =
      #{G ∈ vertexSpace .simple k | (∀ e ∈ F, e ∈ G) ∧ s(i, j) ∈ G} := by
    rw [numContaining]
    congr 1
    refine filter_congr fun G _ => ?_
    rw [forall_mem_insert, and_comm]
  have h1 := sum_card_switch (k := k) hij hF
  have h2 : #{G ∈ vertexSpace .simple k | (∀ e ∈ F, e ∈ G) ∧ s(i, j) ∈ G} * (2 * numEdges k) ≤
      ∑ G ∈ vertexSpace .simple k with (∀ e ∈ F, e ∈ G) ∧ s(i, j) ∈ G,
        #{p : V × V | s(p.1, p.2) ∈ G ∧ s(p.1, p.2) ∉ F ∧ s(i, p.1) ∉ G ∧ s(j, p.2) ∉ G ∧
          p.1 ≠ i ∧ p.1 ≠ j ∧ p.2 ≠ i ∧ p.2 ≠ j} +
      #{G ∈ vertexSpace .simple k | (∀ e ∈ F, e ∈ G) ∧ s(i, j) ∈ G} *
        (2 * (Δ * (Δ + 1)) + 2 * #F) := by
    rw [← smul_eq_mul, ← smul_eq_mul (b := 2 * (Δ * (Δ + 1)) + 2 * #F), ← sum_const, ← sum_const,
      ← sum_add_distrib]
    refine sum_le_sum fun G hG => ?_
    obtain ⟨hG, -, hG'⟩ := mem_filter.1 hG
    obtain ⟨hd, hs⟩ := mem_vertexSpace.1 hG
    rw [← card_eq_numEdges hd]
    exact two_mul_card_le hs (fun l => hd l ▸ hΔ l) F hG'
  have h3 : ∑ G ∈ vertexSpace .simple k with (∀ e ∈ F, e ∈ G) ∧ s(i, j) ∉ G,
        #{p : V × V | s(i, p.1) ∈ G ∧ s(j, p.2) ∈ G ∧ s(i, p.1) ∉ F ∧ s(j, p.2) ∉ F ∧
          p.1 ≠ p.2 ∧ s(p.1, p.2) ∉ G} ≤ Δ ^ 2 * numContaining k F := by
    rw [mul_comm, numContaining, ← smul_eq_mul, ← sum_const]
    refine (sum_le_sum fun G hG => ?_).trans (sum_le_sum_of_subset (f := fun _ => Δ ^ 2)
      fun G hG => mem_filter.2 ⟨(mem_filter.1 hG).1, (mem_filter.1 hG).2.1⟩)
    obtain ⟨hd, hs⟩ := mem_vertexSpace.1 (mem_filter.1 hG).1
    refine (card_le_card (t := {p : V × V | s(i, p.1) ∈ G ∧ s(j, p.2) ∈ G}) fun p hp => ?_).trans ?_
    · have := (mem_filter.1 hp).2
      exact mem_filter.2 ⟨mem_univ _, this.1, this.2.1⟩
    · rw [card_neighbor_pairs hs, hd, hd, sq]
      exact Nat.mul_le_mul (hΔ i) (hΔ j)
  rw [hins]
  omega

/-- For large `M` the proportion is at most `Δ² / M`, when `F` has at most two edges. -/
theorem numContaining_insert_mul_numEdges_le {Δ : ℕ} (hΔ : ∀ i, k i ≤ Δ)
    (hM : 2 * (Δ * (Δ + 1)) + 4 ≤ numEdges k) {F : Finset (Sym2 V)} (hF2 : #F ≤ 2) {i j : V}
    (hij : i ≠ j) (hF : s(i, j) ∉ F) :
    numContaining k (insert s(i, j) F) * numEdges k ≤ Δ ^ 2 * numContaining k F := by
  have h1 := numContaining_insert_mul_le hΔ hij hF
  have h2 : numContaining k (insert s(i, j) F) * (2 * (Δ * (Δ + 1)) + 2 * #F) ≤
      numContaining k (insert s(i, j) F) * numEdges k := Nat.mul_le_mul_left _ (by omega)
  have h3 : numContaining k (insert s(i, j) F) * (2 * numEdges k) =
      numContaining k (insert s(i, j) F) * numEdges k +
        numContaining k (insert s(i, j) F) * numEdges k := by ring
  omega

/-! ### The number of the simple graphs with a given edge -/

/-- The number of the triples of a simple graph, a neighbor `a` of `i` and a neighbor `b` of `j`
such that `a = b` or `(a,b)` is an edge is `O(1/M)` of the number of the simple graphs, for bounded
degrees. -/
theorem sum_card_blocked_mul_le {Δ : ℕ} (hΔ : ∀ i, k i ≤ Δ)
    (hM : 2 * (Δ * (Δ + 1)) + 4 ≤ numEdges k) {i j : V} (hij : i ≠ j) :
    (∑ G ∈ vertexSpace .simple k with s(i, j) ∉ G,
        #{p : V × V | s(i, p.1) ∈ G ∧ s(j, p.2) ∈ G ∧ (p.1 = p.2 ∨ s(p.1, p.2) ∈ G)}) *
      numEdges k ≤ Δ ^ 2 * (Δ + Δ ^ 2) * #(vertexSpace .simple k) := by
  set S := vertexSpace .simple k with hS
  have hloop : ∀ G ∈ S, ∀ x, s(x, x) ∉ G := fun G hG x h =>
    (allows_simple.1 (mem_vertexSpace.1 hG).2).1 _ h (by simp)
  -- A common neighbor of `i` and `j`.
  have h1 : ∀ a, #{G ∈ S | s(i, a) ∈ G ∧ s(j, a) ∈ G} * numEdges k ≤
      Δ ^ 2 * #{G ∈ S | s(i, a) ∈ G} := by
    intro a
    by_cases haj : a = j
    · subst haj
      rw [filter_false_of_mem fun G hG h => hloop G hG _ h.2]
      simp
    have := numContaining_insert_mul_numEdges_le hΔ hM (F := {s(i, a)}) (by simp)
      (i := j) (j := a) (Ne.symm haj) (by simp only [mem_singleton, Sym2.eq_iff]; grind)
    simpa [numContaining, and_comm] using this
  -- An edge between a neighbor of `i` and a neighbor of `j`.
  have h2 : ∀ a b, #{G ∈ S | s(i, j) ∉ G ∧ s(i, a) ∈ G ∧ s(j, b) ∈ G ∧ s(a, b) ∈ G} *
      numEdges k ≤ Δ ^ 2 * #{G ∈ S | s(i, a) ∈ G ∧ s(a, b) ∈ G} := by
    intro a b
    by_cases haj : a = j
    · subst haj
      rw [filter_false_of_mem fun G hG h => h.1 h.2.1]
      simp
    by_cases hbj : b = j
    · subst hbj
      rw [filter_false_of_mem fun G hG h => hloop G hG _ h.2.2.1]
      simp
    have := numContaining_insert_mul_numEdges_le hΔ hM (F := {s(i, a), s(a, b)}) card_le_two
      (i := j) (j := b) (Ne.symm hbj)
      (by simp only [mem_insert, mem_singleton, Sym2.eq_iff]; grind)
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun G hG => ?_)) (this.trans ?_)
    · obtain ⟨hG, h⟩ := mem_filter.1 hG
      exact mem_filter.2 ⟨hG, by simpa using ⟨h.2.2.1, h.2.1, h.2.2.2⟩⟩
    · simp [numContaining, hS]
  have h3 : ∑ a, #{G ∈ S | s(i, a) ∈ G} ≤ Δ * #S := by
    refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (G : LoopyMultigraph V) a => s(i, a) ∈ G)).symm.trans_le ?_
    refine (sum_le_card_nsmul _ _ Δ fun G hG => ?_).trans_eq (by rw [smul_eq_mul, mul_comm])
    obtain ⟨hd, hs⟩ := mem_vertexSpace.1 hG
    exact (card_neighbors hs i).trans_le (hd i ▸ hΔ i)
  have h4 : ∑ p : V × V, #{G ∈ S | s(i, p.1) ∈ G ∧ s(p.1, p.2) ∈ G} ≤ Δ ^ 2 * #S := by
    refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (G : LoopyMultigraph V) (p : V × V) => s(i, p.1) ∈ G ∧ s(p.1, p.2) ∈ G)).symm.trans_le ?_
    refine (sum_le_card_nsmul _ _ (Δ ^ 2) fun G hG => ?_).trans_eq (by rw [smul_eq_mul, mul_comm])
    obtain ⟨hd, hs⟩ := mem_vertexSpace.1 hG
    have h5 : #{p : V × V | s(i, p.1) ∈ G ∧ s(p.1, p.2) ∈ G} =
        ∑ a ∈ ({a | s(i, a) ∈ G} : Finset V), degree G a := by
      rw [← card_edges_from hs]
      exact congrArg card (filter_congr fun p _ => by simp [and_comm])
    refine h5.trans_le ((sum_le_card_nsmul _ _ Δ fun a _ => hd a ▸ hΔ a).trans ?_)
    rw [card_neighbors hs, smul_eq_mul, sq]
    exact Nat.mul_le_mul_right _ (hd i ▸ hΔ i)
  have h5 : ∑ G ∈ S with s(i, j) ∉ G,
      #{p : V × V | s(i, p.1) ∈ G ∧ s(j, p.2) ∈ G ∧ (p.1 = p.2 ∨ s(p.1, p.2) ∈ G)} ≤
      ∑ a, #{G ∈ S | s(i, a) ∈ G ∧ s(j, a) ∈ G} + ∑ p : V × V,
        #{G ∈ S | s(i, j) ∉ G ∧ s(i, p.1) ∈ G ∧ s(j, p.2) ∈ G ∧ s(p.1, p.2) ∈ G} := by
    refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (G : LoopyMultigraph V) (p : V × V) => s(i, p.1) ∈ G ∧ s(j, p.2) ∈ G ∧
        (p.1 = p.2 ∨ s(p.1, p.2) ∈ G))).trans_le ?_
    have h6 : ∑ a, #{G ∈ S | s(i, a) ∈ G ∧ s(j, a) ∈ G} = ∑ p : V × V,
        if p.1 = p.2 then #{G ∈ S | s(i, p.1) ∈ G ∧ s(j, p.1) ∈ G} else 0 := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun a _ => by simp
    rw [h6, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    rw [bipartiteBelow, filter_filter]
    by_cases hp : p.1 = p.2
    · rw [ite_eq_left hp]
      refine le_trans (card_le_card fun G hG => ?_) (Nat.le_add_right _ _)
      obtain ⟨hG, h⟩ := mem_filter.1 hG
      exact mem_filter.2 ⟨hG, h.2.1, hp ▸ h.2.2.1⟩
    · rw [ite_eq_right hp, zero_add]
      refine card_le_card fun G hG => ?_
      obtain ⟨hG, h⟩ := mem_filter.1 hG
      exact mem_filter.2 ⟨hG, h.1, h.2.1, h.2.2.1, h.2.2.2.resolve_left hp⟩
  calc _ ≤ (∑ a, #{G ∈ S | s(i, a) ∈ G ∧ s(j, a) ∈ G} + ∑ p : V × V,
        #{G ∈ S | s(i, j) ∉ G ∧ s(i, p.1) ∈ G ∧ s(j, p.2) ∈ G ∧ s(p.1, p.2) ∈ G}) * numEdges k :=
        Nat.mul_le_mul_right _ h5
    _ ≤ Δ ^ 2 * (Δ * #S) + Δ ^ 2 * (Δ ^ 2 * #S) := by
        rw [add_mul, sum_mul, sum_mul]
        refine Nat.add_le_add ?_ ?_
        · refine (sum_le_sum fun a _ => h1 a).trans ?_
          rw [← mul_sum]
          exact Nat.mul_le_mul_left _ h3
        · refine (sum_le_sum fun p _ => h2 p.1 p.2).trans ?_
          rw [← mul_sum]
          exact Nat.mul_le_mul_left _ h4
    _ = _ := by ring

/-- The switchings compare the number `X` of the simple graphs with the edge `(i,j)` to the number
`Y` of those without it: `2M X` and `k_i k_j Y` differ by the number `B` of the blocked choices and
by at most `2Δ(Δ+1) X`. -/
theorem card_mul_two_mul_numEdges {Δ : ℕ} (hΔ : ∀ i, k i ≤ Δ) {i j : V} (hij : i ≠ j) :
    let X := #{G ∈ vertexSpace .simple k | s(i, j) ∈ G}
    let Y := #{G ∈ vertexSpace .simple k | s(i, j) ∉ G}
    let B := ∑ G ∈ vertexSpace .simple k with s(i, j) ∉ G,
      #{p : V × V | s(i, p.1) ∈ G ∧ s(j, p.2) ∈ G ∧ (p.1 = p.2 ∨ s(p.1, p.2) ∈ G)}
    X * (2 * numEdges k) + B ≤ Y * (k i * k j) + X * (2 * (Δ * (Δ + 1))) ∧
      Y * (k i * k j) ≤ X * (2 * numEdges k) + B := by
  intro X Y B
  have h1 := sum_card_switch (k := k) hij (F := ∅) (notMem_empty _)
  simp only [notMem_empty, false_imp_iff, implies_true, true_and, not_false_eq_true] at h1
  have h2 : X * (2 * numEdges k) ≤ ∑ G ∈ vertexSpace .simple k with s(i, j) ∈ G,
      #{p : V × V | s(p.1, p.2) ∈ G ∧ s(i, p.1) ∉ G ∧ s(j, p.2) ∉ G ∧
        p.1 ≠ i ∧ p.1 ≠ j ∧ p.2 ≠ i ∧ p.2 ≠ j} + X * (2 * (Δ * (Δ + 1))) := by
    rw [← smul_eq_mul, ← smul_eq_mul (b := 2 * (Δ * (Δ + 1))), ← sum_const, ← sum_const,
      ← sum_add_distrib]
    refine sum_le_sum fun G hG => ?_
    obtain ⟨hG, hG'⟩ := mem_filter.1 hG
    obtain ⟨hd, hs⟩ := mem_vertexSpace.1 hG
    rw [← card_eq_numEdges hd]
    simpa using two_mul_card_le hs (fun l => hd l ▸ hΔ l) ∅ hG'
  have h3 : ∑ G ∈ vertexSpace .simple k with s(i, j) ∈ G,
      #{p : V × V | s(p.1, p.2) ∈ G ∧ s(i, p.1) ∉ G ∧ s(j, p.2) ∉ G ∧
        p.1 ≠ i ∧ p.1 ≠ j ∧ p.2 ≠ i ∧ p.2 ≠ j} ≤ X * (2 * numEdges k) := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun G hG => ?_
    obtain ⟨hd, hs⟩ := mem_vertexSpace.1 (mem_filter.1 hG).1
    rw [← card_eq_numEdges hd, ← card_edges hs]
    exact card_le_card fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.1⟩
  have h4 : ∑ G ∈ vertexSpace .simple k with s(i, j) ∉ G,
      #{p : V × V | s(i, p.1) ∈ G ∧ s(j, p.2) ∈ G ∧ p.1 ≠ p.2 ∧ s(p.1, p.2) ∉ G} + B =
      Y * (k i * k j) := by
    rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun G hG => ?_
    obtain ⟨hd, hs⟩ := mem_vertexSpace.1 (mem_filter.1 hG).1
    have h5 := card_filter_add_card_filter_not
      (s := ({p : V × V | s(i, p.1) ∈ G ∧ s(j, p.2) ∈ G} : Finset (V × V)))
      (fun p => p.1 ≠ p.2 ∧ s(p.1, p.2) ∉ G)
    rw [filter_filter, filter_filter] at h5
    rw [← hd i, ← hd j, ← card_neighbor_pairs hs, ← h5]
    congr 2
    · exact filter_congr fun p _ => by rw [and_assoc]
    · exact filter_congr fun p _ => by rw [and_assoc, not_and_or, not_not, not_not]
  omega

end Fosdick2018
