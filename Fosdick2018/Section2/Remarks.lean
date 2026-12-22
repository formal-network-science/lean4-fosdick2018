module

public import Fosdick2018.Section2.Algorithm3
public import Fosdick2018.Graph.Enumerate
public import Fosdick2018.Graph.LoopSwaps
public import Fosdick2018.Section1.StubMatching
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-! # Further claims of Section 2

The effect of single swaps, the chain of Figure 4, the footnotes on swaps that create self-loops and
on graphs with single self-loops, and the diameters of the graphs of graphs. -/

@[expose] public section

open Finset

namespace Fosdick2018

section Swap

/-- A map that sends adjacent vertices to adjacent or equal ones does not increase the distances, so
that its image has at most the diameter of its domain. -/
theorem _root_.SimpleGraph.ediam_le_of_surjective {α β : Type*} {G : SimpleGraph α}
    {H : SimpleGraph β} {f : α → β} (hf : Function.Surjective f)
    (h : ∀ a b, G.Adj a b → f a = f b ∨ H.Adj (f a) (f b)) : H.ediam ≤ G.ediam := by
  have key : ∀ {a b : α} (p : G.Walk a b), H.edist (f a) (f b) ≤ p.length := by
    intro a b p
    induction p with
    | nil => simp
    | @cons a b c hab p ih =>
      rw [SimpleGraph.Walk.length_cons]
      rcases h a b hab with h1 | h1
      · rw [h1]
        exact ih.trans (by exact_mod_cast Nat.le_succ _)
      · refine SimpleGraph.edist_triangle.trans ((add_le_add
          (SimpleGraph.edist_eq_one_iff_adj.2 h1).le ih).trans_eq ?_)
        push_cast
        rw [add_comm]
  rw [SimpleGraph.ediam_eq_iSup_iSup_edist]
  refine iSup_le fun x => iSup_le fun y => ?_
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨b, rfl⟩ := hf y
  refine le_trans ?_ (SimpleGraph.edist_le_ediam (u := a) (v := b))
  exact le_iInf fun p => key p

variable {α : Type*} [DecidableEq α]

/-- **Section 2.1** (`swap_creates_loop`). The swap `(u,x), (u,y) ⇝ (u,u), (x,y)` of two edges that
share the vertex `u` creates a self-loop. -/
theorem swap_creates_loop {G : LoopyMultigraph α} {u x y : α} :
    0 < weight (swap G u x u y) u u := by
  rw [weight, Multiset.count_pos, swap, Multiset.mem_add]
  exact Or.inr (by simp)

/-- **Section 2.1** (`swap_creates_multiedge`). A swap that produces an edge that is there already,
and that it does not remove, creates a multiedge. -/
theorem swap_creates_multiedge {G : LoopyMultigraph α} {u v x y : α}
    (h : s(u, x) ∈ G - {s(u, v), s(x, y)}) : 2 ≤ weight (swap G u v x y) u x := by
  rw [weight, swap, Multiset.count_add]
  have h1 := Multiset.count_pos.2 h
  have h2 : 0 < Multiset.count s(u, x) ({s(u, x), s(v, y)} : Multiset (Sym2 α)) :=
    Multiset.count_pos.2 (by simp)
  omega

/-- A double edge swap leaves all the edges but two. -/
theorem IsSwap.card_le_card_inter {G H : LoopyMultigraph α} (h : IsSwap G H) :
    G.card ≤ (G ∩ H).card + 2 := by
  obtain ⟨u, v, x, y, h, rfl⟩ := h
  have h1 : G - {s(u, v), s(x, y)} ≤ G ∩ swap G u v x y :=
    Multiset.le_inter tsub_le_self (Multiset.le_add_right _ _)
  have h2 := Multiset.card_le_card h1
  rw [Multiset.card_sub h] at h2
  simpa using h2

end Swap

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-! ### Figure 4 -/

/-- The graph `G₁` of Figure 4, with the self-loop `(x,x)` and the edge `(u,v)`, for `x = 0`,
`u = 1`, `v = 2`. -/
def fig4G₁ : LoopyMultigraph (Fin 3) := {s(0, 0), s(1, 2)}

/-- The graph `G₂` of Figure 4, with the edges `(u,x)` and `(v,x)`. -/
def fig4G₂ : LoopyMultigraph (Fin 3) := {s(1, 0), s(2, 0)}

/-- **Figure 4** (`vertex_example_space`). The vertex-labeled loopy multigraphs with the degree
sequence `{2,1,1}` are `G₁` and `G₂`. -/
theorem fig4_space : vertexSpace .loopyMultigraph ![2, 1, 1] = {fig4G₁, fig4G₂} := by
  rw [vertexSpace_loopyMultigraph_eq]
  decide +kernel

theorem fig4G₁_mem : fig4G₁ ∈ vertexSpace .loopyMultigraph ![2, 1, 1] := by
  simp [fig4_space]

theorem fig4G₂_mem : fig4G₂ ∈ vertexSpace .loopyMultigraph ![2, 1, 1] := by
  simp [fig4_space]

theorem fig4_ne : (⟨fig4G₁, fig4G₁_mem⟩ : vertexSpace .loopyMultigraph ![2, 1, 1]) ≠
    ⟨fig4G₂, fig4G₂_mem⟩ := fun h => absurd (Subtype.ext_iff.1 h) (by decide)

theorem forall_fig4 {p : vertexSpace .loopyMultigraph ![2, 1, 1] → Prop} :
    (∀ G, p G) ↔ p ⟨fig4G₁, fig4G₁_mem⟩ ∧ p ⟨fig4G₂, fig4G₂_mem⟩ := by
  refine ⟨fun h => ⟨h _, h _⟩, ?_⟩
  rintro ⟨h1, h2⟩ ⟨G, hG⟩
  have := hG
  rw [fig4_space, mem_insert, mem_singleton] at this
  rcases this with rfl | rfl
  exacts [h1, h2]

theorem sum_fig4 (f : vertexSpace .loopyMultigraph ![2, 1, 1] → ℝ) :
    ∑ G, f G = f ⟨fig4G₁, fig4G₁_mem⟩ + f ⟨fig4G₂, fig4G₂_mem⟩ := by
  rw [← sum_pair fig4_ne]
  refine sum_congr (Eq.symm (eq_univ_iff_forall.2 (forall_fig4.2 ⟨?_, ?_⟩))) fun _ _ => rfl <;> simp

/-- **Figure 4 (a)** (`vertex_example`). The random walk on the graph of vertex-labeled loopy
multigraphs with the degree sequence `{2,1,1}` goes from `G₁` to `G₂` with probability `1`, and from
`G₂` to `G₁` with probability `1/2`. -/
theorem fig4a :
    randomWalk (vertexGraphOfGraphs ![2, 1, 1] (vertexSpace .loopyMultigraph ![2, 1, 1]))
        ⟨fig4G₁, fig4G₁_mem⟩ ⟨fig4G₂, fig4G₂_mem⟩ = 1 ∧
      randomWalk (vertexGraphOfGraphs ![2, 1, 1] (vertexSpace .loopyMultigraph ![2, 1, 1]))
        ⟨fig4G₂, fig4G₂_mem⟩ ⟨fig4G₁, fig4G₁_mem⟩ = 1 / 2 := by
  rw [randomWalk_vertexGraphOfGraphs subset_rfl (by decide), algorithm1]
  have hf : IsSwapFunction fun (_ : LoopyMultigraph (Fin 3)) _ _ _ _ => (1 : ℝ) :=
    ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  constructor
  · rw [swapChain_apply_of_ne hf fig4_ne (u := 0) (v := 0) (x := 1) (y := 2) (by decide)
      (by decide)]
    norm_num [show swapsTo fig4G₁ 0 0 1 2 = 2 by decide, show fig4G₁.card = 2 by decide]
  · rw [swapChain_apply_of_ne hf fig4_ne.symm (u := 0) (v := 1) (x := 0) (y := 2) (by decide)
      (by decide)]
    norm_num [show swapsTo fig4G₂ 0 1 0 2 = 1 by decide, show fig4G₂.card = 2 by decide]

/-- **Section 2.4** (`vertex_example_stationary`). The unique stationary distribution of this random
walk is not uniform: it is `(1/3, 2/3)`. -/
theorem fig4_stationary (π : vertexSpace .loopyMultigraph ![2, 1, 1] → ℝ) (hπ : ∑ G, π G = 1) :
    Matrix.vecMul π (randomWalk
        (vertexGraphOfGraphs ![2, 1, 1] (vertexSpace .loopyMultigraph ![2, 1, 1]))) = π ↔
      π ⟨fig4G₁, fig4G₁_mem⟩ = 1 / 3 ∧ π ⟨fig4G₂, fig4G₂_mem⟩ = 2 / 3 := by
  set P := randomWalk (vertexGraphOfGraphs ![2, 1, 1] (vertexSpace .loopyMultigraph ![2, 1, 1]))
    with hP
  have hrow : P ∈ Matrix.rowStochastic ℝ _ := by
    rw [hP, randomWalk_vertexGraphOfGraphs subset_rfl (by decide)]
    exact swapChain_mem_rowStochastic (fun _ _ _ _ _ _ _ => zero_le_one) fun _ _ _ _ _ _ _ => le_rfl
  have h1 := (Matrix.mem_rowStochastic_iff_sum.1 hrow).2 ⟨fig4G₁, fig4G₁_mem⟩
  have h2 := (Matrix.mem_rowStochastic_iff_sum.1 hrow).2 ⟨fig4G₂, fig4G₂_mem⟩
  rw [sum_fig4] at h1 h2 hπ
  have hP1 : P ⟨fig4G₁, fig4G₁_mem⟩ ⟨fig4G₂, fig4G₂_mem⟩ = 1 := fig4a.1
  have hP2 : P ⟨fig4G₂, fig4G₂_mem⟩ ⟨fig4G₁, fig4G₁_mem⟩ = 1 / 2 := fig4a.2
  rw [hP1] at h1
  rw [hP2] at h2
  rw [funext_iff, forall_fig4]
  simp only [Matrix.vecMul, dotProduct, sum_fig4]
  rw [hP1, hP2, show P ⟨fig4G₁, fig4G₁_mem⟩ ⟨fig4G₁, fig4G₁_mem⟩ = 0 by linarith,
    show P ⟨fig4G₂, fig4G₂_mem⟩ ⟨fig4G₂, fig4G₂_mem⟩ = 1 / 2 by linarith]
  constructor
  · rintro ⟨h3, h4⟩
    constructor <;> linarith
  · rintro ⟨h3, h4⟩
    rw [h3, h4]
    constructor <;> linarith

/-- **Figure 4** (`vertex_example_not_regular`). The graph of vertex-labeled loopy multigraphs with
the degree sequence `{2,1,1}` is not regular. -/
theorem fig4_not_regular :
    ¬ IsRegularDigraph
      (vertexGraphOfGraphs ![2, 1, 1] (vertexSpace .loopyMultigraph ![2, 1, 1])) := by
  rintro ⟨d, hd⟩
  have hd0 : 0 < d := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have h1 := (hd ⟨fig4G₁, fig4G₁_mem⟩).1
    rw [h0, sum_eq_zero_iff] at h1
    have h2 := fig4a.1
    rw [randomWalk, h1 _ (mem_univ _), Nat.cast_zero, zero_div] at h2
    exact zero_ne_one h2
  have hds := mem_doublyStochastic_iff_sum.1 (randomWalk_mem_doublyStochastic hd0 hd)
  have h1 := hds.2.1 ⟨fig4G₂, fig4G₂_mem⟩
  have h2 := hds.2.2 ⟨fig4G₂, fig4G₂_mem⟩
  rw [sum_fig4] at h1 h2
  rw [fig4a.1] at h2
  rw [fig4a.2] at h1
  linarith

/-- **Figure 4 (b)** (`vertex_example_b`). Algorithm 2 rejects the swap from `G₁` to `G₂` with
probability `1/2`: both transitions have probability `1/2`. -/
theorem fig4b :
    algorithm2 (vertexSpace .loopyMultigraph ![2, 1, 1])
        ⟨fig4G₁, fig4G₁_mem⟩ ⟨fig4G₂, fig4G₂_mem⟩ = 1 / 2 ∧
      algorithm2 (vertexSpace .loopyMultigraph ![2, 1, 1])
        ⟨fig4G₂, fig4G₂_mem⟩ ⟨fig4G₁, fig4G₁_mem⟩ = 1 / 2 := by
  classical
  rw [algorithm2_apply_of_ne fig4_ne, algorithm2_apply_of_ne fig4_ne.symm]
  have h : IsSwap fig4G₁ fig4G₂ := ⟨0, 0, 1, 2, by decide, by decide⟩
  rw [ite_eq_left h, ite_eq_left h.symm]
  norm_num [show fig4G₁.card = 2 by decide, show fig4G₂.card = 2 by decide]

/-! ### Swaps that create self-loops -/

omit [Fintype V] in
/-- A swap of a graph without self-loops creates a self-loop when it joins a vertex to itself. -/
theorem exists_loop_swap_iff {G : LoopyMultigraph V} (hG : ∀ e ∈ G, ¬ e.IsDiag) {u v x y : V} :
    (∃ i, 0 < weight (swap G u v x y) i i) ↔ u = x ∨ v = y := by
  simp only [weight, Multiset.count_pos, swap, Multiset.mem_add, Multiset.insert_eq_cons,
    Multiset.mem_cons, Multiset.mem_singleton]
  constructor
  · rintro ⟨i, h | h | h⟩
    · exact absurd (Sym2.mk_isDiag_iff.2 rfl) (hG _ (Multiset.mem_of_le tsub_le_self h))
    · rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [.inl (h1.symm.trans h2), .inl (h2.symm.trans h1)]
    · rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [.inr (h1.symm.trans h2), .inr (h2.symm.trans h1)]
  · rintro (rfl | rfl)
    exacts [⟨u, .inr (.inl rfl)⟩, ⟨v, .inr (.inr rfl)⟩]

/-- The swaps that create no self-loop and those that create one are all the swaps. -/
theorem ncard_swaps_without_loops {E : LoopyMultigraph (Stub k)} (hE : ∀ s, degree E s = 1) :
    {F | IsSwap E F ∧ ∀ i, weight (unlabel F) i i = 0}.ncard +
      {F | IsSwap E F ∧ ∃ i, 0 < weight (unlabel F) i i}.ncard =
      numEdges k * (numEdges k - 1) := by
  have hfin := finite_isSwap E
  rw [← ncard_isSwap hE, ← Set.ncard_union_eq ?_ (hfin.subset fun F hF => (id hF : _ ∧ _).1)
    (hfin.subset fun F hF => (id hF : _ ∧ _).1)]
  · congr 1
    ext F
    simp only [Set.mem_union, Set.mem_ofPred_eq, ← and_or_left]
    refine and_iff_left ?_
    by_cases h : ∀ i, weight (unlabel F) i i = 0
    · exact .inl h
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact .inr ⟨i, Nat.pos_of_ne_zero hi⟩
  · refine Set.disjoint_left.2 fun F hF hF' => ?_
    obtain ⟨i, hi⟩ := (id hF' : _ ∧ _).2
    exact hi.ne' ((id hF : _ ∧ _).2 i)

/-- **Section 2.3, footnote** (`loop_swaps`). In a stub-labeled multigraph without self-loops, the
number of the double edge swaps that create a self-loop is `∑ C(k_i, 2) - ∑ C(w_ij, 2)`, the second
sum over the pairs of vertices joined by an edge. The paper gives `∑ C(k_i, 2)`, which counts
twice a swap that creates two self-loops from two parallel edges. -/
theorem ncard_swaps_creating_loops {E : LoopyMultigraph (Stub k)}
    (hE : E ∈ stubSpace .multigraph k) :
    {F | IsSwap E F ∧ ∃ i, 0 < weight (unlabel F) i i}.ncard +
      ∑ e ∈ (unlabel E).toFinset, ((unlabel E).count e).choose 2 = ∑ i, (k i).choose 2 := by
  classical
  obtain ⟨hE1, hE2⟩ := mem_stubSpace.1 hE
  rw [allows_multigraph] at hE2
  have h4 := four_mul_ncard_isSwap hE1 fun F => ∃ i, 0 < weight (unlabel F) i i
  have h5 : ((swapQuads E).filter fun r =>
      ∃ i, 0 < weight (unlabel (swap E r.1.1 r.1.2 r.2.1 r.2.2)) i i).card =
      ((swapQuads (unlabel E)).filter fun r => r.1.1 = r.2.1 ∨ r.1.2 = r.2.2).card := by
    rw [← map_swapQuads, Multiset.filter_map, Multiset.card_map]
    refine congrArg _ (Multiset.filter_congr fun r hr => ?_)
    rw [unlabel_swap (mem_swapQuads.1 hr)]
    exact exists_loop_swap_iff hE2
  have h6 := card_filter_loop (unlabel E) hE2
  simp only [degree_unlabel_of_forall_eq_one hE1] at h6
  omega

/-- **Section 2.3, footnote** (`loop_swaps_simple`). In a stub-labeled simple graph exactly
`∑ C(k_i, 2)` double edge swaps create self-loops. -/
theorem ncard_swaps_creating_loops_simple {E : LoopyMultigraph (Stub k)}
    (hE : E ∈ stubSpace .simple k) :
    {F | IsSwap E F ∧ ∃ i, 0 < weight (unlabel F) i i}.ncard = ∑ i, (k i).choose 2 := by
  obtain ⟨hE1, hE2⟩ := mem_stubSpace.1 hE
  obtain ⟨hE3, hE4⟩ := allows_simple.1 hE2
  rw [← ncard_swaps_creating_loops (mem_stubSpace.2 ⟨hE1, allows_multigraph.2 hE3⟩),
    sum_eq_zero fun e _ => ?_, add_zero]
  exact Nat.choose_eq_zero_of_lt ((Multiset.nodup_iff_count_le_one.1 hE4 e).trans_lt one_lt_two)

theorem mem_stubSpace_multigraph {E : LoopyMultigraph (Stub k)} (hE : ∀ s, degree E s = 1)
    (h : ∀ e ∈ unlabel E, ¬ e.IsDiag) : E ∈ stubSpace .multigraph k :=
  mem_stubSpace.2 ⟨hE, allows_multigraph.2 h⟩

open Classical in
/-- The out-degrees that remain in the graph of stub-labeled multigraphs when the swaps that create
self-loops are ignored. -/
theorem sum_isSwap_add_ncard_loops (E : stubSpace .multigraph k) :
    (∑ E' : stubSpace .multigraph k,
        if IsSwap (E : LoopyMultigraph (Stub k)) E' then 1 else 0) +
      {F | IsSwap E.1 F ∧ ∃ i, 0 < weight (unlabel F) i i}.ncard =
      numEdges k * (numEdges k - 1) := by
  have hE1 := (mem_stubSpace.1 E.2).1
  rw [← ncard_swaps_without_loops hE1]
  congr 1
  have hs : {F | IsSwap E.1 F ∧ ∀ i, weight (unlabel F) i i = 0} =
      (univ.filter fun E' : stubSpace .multigraph k => IsSwap E.1 E'.1).map
        (Function.Embedding.subtype _) := by
    ext F
    simp only [Set.mem_ofPred_eq, coe_map, Set.mem_image, mem_coe, mem_filter, mem_univ, true_and,
      Function.Embedding.subtype_apply]
    constructor
    · intro h
      refine ⟨⟨F, mem_stubSpace_multigraph (fun s => (h.1.degree_eq s).trans (hE1 s))
        fun e he hd => ?_⟩, h.1, rfl⟩
      induction e with
      | h a b =>
        obtain rfl := Sym2.mk_isDiag_iff.1 hd
        exact (Multiset.count_pos.2 he).ne' (h.2 a)
    · rintro ⟨F', h, rfl⟩
      refine ⟨h, fun i => Multiset.count_eq_zero_of_notMem fun hi => ?_⟩
      exact allows_multigraph.1 (mem_stubSpace.1 F'.2).2 _ hi (Sym2.mk_isDiag_iff.2 rfl)
  rw [hs, Set.ncard_coe_finset, card_map, card_filter]

/-- **Section 2.3, footnote** (`loop_swaps_not_constant`). For multigraphs the number of the swaps
that create self-loops depends on the graph: with the degree sequence `{2,2,1,1}` it is `2` for some
stub-labeled multigraphs and `1` for others. -/
theorem loop_swaps_not_constant :
    ∃ E ∈ stubSpace .multigraph ![2, 2, 1, 1], ∃ F ∈ stubSpace .multigraph ![2, 2, 1, 1],
      {E' | IsSwap E E' ∧ ∃ i, 0 < weight (unlabel E') i i}.ncard = 2 ∧
      {F' | IsSwap F F' ∧ ∃ i, 0 < weight (unlabel F') i i}.ncard = 1 := by
  obtain ⟨E, hE, h1⟩ := exists_unlabel (k := ![2, 2, 1, 1]) (G := {s(0, 1), s(0, 2), s(1, 3)})
    (by decide)
  obtain ⟨F, hF, h2⟩ := exists_unlabel (k := ![2, 2, 1, 1]) (G := {s(0, 1), s(0, 1), s(2, 3)})
    (by decide)
  have hE' := mem_stubSpace_multigraph hE (by rw [h1]; decide)
  have hF' := mem_stubSpace_multigraph hF (by rw [h2]; decide)
  refine ⟨E, hE', F, hF', ?_, ?_⟩
  · have h3 := ncard_swaps_creating_loops hE'
    rw [h1, show ∑ i : Fin 4, ((![2, 2, 1, 1] : Fin 4 → ℕ) i).choose 2 = 2 by decide,
      show ∑ e ∈ ({s(0, 1), s(0, 2), s(1, 3)} : Multiset (Sym2 (Fin 4))).toFinset,
        (({s(0, 1), s(0, 2), s(1, 3)} : Multiset (Sym2 (Fin 4))).count e).choose 2 = 0 by decide]
      at h3
    exact (Nat.add_zero _).symm.trans h3
  · have h3 := ncard_swaps_creating_loops hF'
    rw [h2, show ∑ i : Fin 4, ((![2, 2, 1, 1] : Fin 4 → ℕ) i).choose 2 = 2 by decide,
      show ∑ e ∈ ({s(0, 1), s(0, 1), s(2, 3)} : Multiset (Sym2 (Fin 4))).toFinset,
        (({s(0, 1), s(0, 1), s(2, 3)} : Multiset (Sym2 (Fin 4))).count e).choose 2 = 1 by decide]
      at h3
    exact Nat.add_right_cancel h3

/-- **Section 2.3, footnote** (`ignore_loops_simple`). For simple graphs, regularity is preserved
when the swaps that create self-loops are ignored: the number of the other swaps does not depend on
the graph. -/
theorem ncard_swaps_without_loops_simple {E : LoopyMultigraph (Stub k)}
    (hE : E ∈ stubSpace .simple k) :
    {F | IsSwap E F ∧ ∀ i, weight (unlabel F) i i = 0}.ncard + ∑ i, (k i).choose 2 =
      numEdges k * (numEdges k - 1) := by
  rw [← ncard_swaps_creating_loops_simple hE]
  exact ncard_swaps_without_loops (mem_stubSpace.1 hE).1

open Classical in
/-- **Section 2.3, footnote** (`ignore_loops`). For multigraphs, regularity is not preserved when
the swaps that create self-loops are ignored, with the degree sequence `{2,2,1,1}`. The paper says
that it is, in all spaces of graphs without self-loops. -/
theorem not_isRegularDigraph_ignoring_loops :
    ¬ IsRegularDigraph fun E E' : stubSpace .multigraph ![2, 2, 1, 1] =>
      if IsSwap (E : LoopyMultigraph (Stub ![2, 2, 1, 1])) E' then 1 else 0 := by
  rintro ⟨d, hd⟩
  obtain ⟨E, hE, F, hF, h1, h2⟩ := loop_swaps_not_constant
  have key : ∀ E : stubSpace .multigraph ![2, 2, 1, 1],
      d + {F | IsSwap E.1 F ∧ ∃ i, 0 < weight (unlabel F) i i}.ncard = 6 := by
    intro E
    rw [← (hd E).1]
    exact (sum_isSwap_add_ncard_loops E).trans (by decide)
  have h3 := key ⟨E, hE⟩
  have h4 := key ⟨F, hF⟩
  rw [h1] at h3
  rw [h2] at h4
  omega

/-! ### Graphs with single self-loops or single edges -/

/-- **Section 2.4, footnote** (`single_loops_connected`). The space of the graphs that may have
multiedges and at most one self-loop at each vertex is connected under double edge swaps, for every
degree sequence (Nishimura 2017, arXiv:1704.01951). The proof extends the argument of Lemmas 2.4 and
2.10 to this space: each swap brings one graph closer to the other, and Nishimura's removes pairs of
self-loops instead. -/
theorem swapsWithin_singleLoops (k : V → ℕ) :
    let S := {G ∈ vertexSpace .loopyMultigraph k | ∀ i, weight G i i ≤ 1}
    ∀ G ∈ S, ∀ H ∈ S, SwapsWithin S G H := by
  intro S G hG H hH
  have hS : ∀ {A}, A ∈ S ↔ (∀ i, degree A i = k i) ∧ ∀ i, weight A i i ≤ 1 := fun {A} => by
    rw [mem_filter, mem_vertexSpace]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, allows_loopyMultigraph A⟩, h.2⟩⟩
  obtain ⟨n, hn⟩ : ∃ n, numEdges k - (G ∩ H).card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing G H with
  | _ n ih =>
  obtain ⟨hG1, hG2⟩ := hS.1 hG
  obtain ⟨hH1, hH2⟩ := hS.1 hH
  by_cases hGH : G = H
  · rw [hGH]
  have hd : ∀ i, degree G i = degree H i := fun i => (hG1 i).trans (hH1 i).symm
  obtain ⟨e, he⟩ := exists_mem_sub ((card_eq_numEdges hG1).trans (card_eq_numEdges hH1).symm) hGH
  obtain ⟨u, v, rfl⟩ : ∃ u v, e = s(u, v) := by
    induction e with | h u v => exact ⟨u, v, rfl⟩
  obtain ⟨x, y, hP⟩ := exists_pair_le_sub hd he
  obtain ⟨hux, hvy⟩ := pair_le_iff.1 hP
  replace hvy := Multiset.mem_of_mem_erase hvy
  have hle : ∀ {A B : LoopyMultigraph V}, (∀ i, degree B i = k i) →
      (A ∩ B).card ≤ numEdges k := fun hB =>
    (Multiset.card_le_card Multiset.inter_le_right).trans (card_eq_numEdges hB).le
  -- `H` has a self-loop that `G` does not have only at a vertex where `G` has none.
  have hzero : ∀ i, s(i, i) ∈ H - G → weight G i i = 0 := fun i hi => by
    have h1 := Multiset.count_pos.2 hi
    have h2 := hH2 i
    rw [Multiset.count_sub] at h1
    rw [weight] at h2 ⊢
    omega
  -- A swap stays in the space when it adds no second self-loop to a vertex.
  have hloop : ∀ {A : LoopyMultigraph V} {a b c d : V}, A ∈ S → {s(a, b), s(c, d)} ≤ A →
      (a = c → weight A a a = 0) → (b = d → weight A b b = 0) → ¬ (a = c ∧ b = d ∧ a = b) →
      swap A a b c d ∈ S := by
    intro A a b c d hA hP hac hbd hne
    obtain ⟨hA1, hA2⟩ := hS.1 hA
    refine hS.2 ⟨fun i => (degree_swap hP i).trans (hA1 i), fun i => ?_⟩
    have h1 := weight_swap hP i i
    have h2 := hA2 i
    have h3 : Multiset.count s(i, i) ({s(a, c), s(b, d)} : Multiset (Sym2 V)) =
        (if i = b ∧ i = d then 1 else 0) + if i = a ∧ i = c then 1 else 0 := by
      rw [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
      simp only [Sym2.eq_iff, or_self, and_comm (a := i = c), and_comm (a := i = d)]
    rw [h3] at h1
    by_cases h4 : i = a ∧ i = c
    · by_cases h5 : i = b ∧ i = d
      · exact absurd ⟨h4.1.symm.trans h4.2, h5.1.symm.trans h5.2, h4.1.symm.trans h5.1⟩ hne
      · have := hac (h4.1.symm.trans h4.2)
        rw [← h4.1] at this
        rw [ite_eq_left h4, ite_eq_right h5] at h1
        omega
    · by_cases h5 : i = b ∧ i = d
      · have := hbd (h5.1.symm.trans h5.2)
        rw [← h5.1] at this
        rw [ite_eq_right h4, ite_eq_left h5] at h1
        omega
      · rw [ite_eq_right h4, ite_eq_right h5] at h1
        omega
  by_cases hxy : x = y ∧ weight G x x ≠ 0
  · -- The two edges of `G` share the vertex `x`, which has a self-loop.
    obtain ⟨rfl, hw⟩ := hxy
    have hxu : x ≠ u := by rintro rfl; exact notMem_sub_of_mem hvy (Sym2.eq_swap ▸ he)
    have hxv : x ≠ v := by rintro rfl; exact notMem_sub_of_mem hux he
    have hx2 : 2 ≤ degree (G - H) x := by
      refine le_trans ?_ (degree_mono hP x)
      rw [degree_pair, count_toMultiset_mk, count_toMultiset_mk]; simp only [ite_true]; omega
    rw [degree_sub_eq hd] at hx2
    obtain ⟨z, hz⟩ := exists_mem_of_degree_pos (G := H - G) (i := x) (by omega)
    have hzx : z ≠ x := by rintro rfl; exact hw (hzero _ hz)
    have hzu : z ≠ u := by rintro rfl; exact notMem_sub_of_mem hux (Sym2.eq_swap ▸ hz)
    have hzv : z ≠ v := by rintro rfl; exact notMem_sub_of_mem hvy (Sym2.eq_swap ▸ hz)
    have hQ : {s(u, v), s(x, z)} ≤ H - G := by
      refine pair_le_iff.2 ⟨he, (Multiset.mem_erase_of_ne fun h => ?_).2 hz⟩
      rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
      · exact hxu h
      · exact hxv h
    have hm := hloop hH (hQ.trans tsub_le_self) (fun h => absurd h.symm hxu)
      (fun h => absurd h.symm hzv) fun h => hxu h.1.symm
    have h1 := card_inter_lt hux hQ
    rw [Multiset.inter_comm H, Multiset.inter_comm _ G] at h1
    have h2 := hle (A := G) (hS.1 hm).1
    refine (ih _ (by omega) G hG _ hm rfl).trans ?_
    exact SwapsWithin.symm (.single ⟨⟨u, v, x, z, hQ.trans tsub_le_self, rfl⟩, hm⟩) hH
  · have hm := hloop hG (hP.trans tsub_le_self) (fun h => hzero u (by rw [← h] at he; exact he))
      (fun h => by by_contra h0; exact hxy ⟨h, h0⟩) fun ⟨h1, h2, h3⟩ => by
        subst h1 h2 h3
        exact notMem_sub_of_mem hux he
    have h1 := card_inter_lt he hP
    have h2 := hle (A := swap G u x v y) hH1
    exact .head ⟨⟨u, x, v, y, hP.trans tsub_le_self, rfl⟩, hm⟩ (ih _ (by omega) _ hm H hH rfl)

/-- **Section 2.4, footnote** (`single_edges_disconnected`). The space of the graphs that may have
several self-loops at a vertex but only single edges between distinct vertices is disconnected under
double edge swaps for some degree sequences, such as `{2,2,2}` (Nishimura 2017, arXiv:1704.01951,
who gives a criterion). The proof lists the two graphs of this space, which no swap joins. -/
theorem not_swapsWithin_singleEdges :
    let S := {G ∈ vertexSpace .loopyMultigraph ![2, 2, 2] | ∀ i j, i ≠ j → weight G i j ≤ 1}
    ∃ G ∈ S, ∃ H ∈ S, ¬ SwapsWithin S G H := by
  intro S
  have hS : S = {{s(0, 1), s(1, 2), s(2, 0)}, {s(0, 0), s(1, 1), s(2, 2)}} := by
    simp only [S]
    rw [vertexSpace_loopyMultigraph_eq]
    decide +kernel
  refine ⟨{s(0, 1), s(1, 2), s(2, 0)}, by rw [hS]; simp, {s(0, 0), s(1, 1), s(2, 2)},
    by rw [hS]; simp, fun h => ?_⟩
  have key : ∀ F, SwapsWithin S {s(0, 1), s(1, 2), s(2, 0)} F →
      F = {s(0, 1), s(1, 2), s(2, 0)} := by
    intro F hF
    induction hF with
    | refl => rfl
    | tail _ h ih =>
      subst ih
      have h1 := h.1.card_le_card_inter
      rw [hS, mem_insert, mem_singleton] at h
      rcases h.2 with h2 | h2
      · exact h2
      · rw [h2] at h1
        exact absurd h1 (by decide)
  exact absurd (key _ h) (by decide)

/-! ### Diameters -/

/-- **Section 2.5** (`diameter_le`). The diameter of a graph of vertex-labeled graphs is at most
that of the corresponding graph of stub-labeled graphs. -/
theorem ediam_swapGraph_le {S : Finset (LoopyMultigraph V)}
    (hS : S ⊆ vertexSpace .loopyMultigraph k) :
    (swapGraph S).ediam ≤ (swapGraph (stubLabeled k S)).ediam := by
  refine SimpleGraph.ediam_le_of_surjective
    (f := fun E : stubLabeled k S => ⟨unlabel E.1, (mem_stubLabeled.1 E.2).2⟩) ?_ ?_
  · rintro ⟨G, hG⟩
    obtain ⟨E, hE, h⟩ := exists_unlabel (mem_vertexSpace.1 (hS hG)).1
    exact ⟨⟨E, mem_stubLabeled.2 ⟨hE, h ▸ hG⟩⟩, Subtype.ext h⟩
  · intro E F h
    rw [or_iff_not_imp_left]
    intro hne
    refine SimpleGraph.fromRel_adj _ _ _ |>.2 ⟨hne, ?_⟩
    exact ((SimpleGraph.fromRel_adj _ _ _).1 h).2.imp (fun h => h.unlabel) fun h => h.unlabel

/-- **Section 2.5** (`diameter_eq`). The two diameters can be equal: they are both `1` for the
degree sequence `{2,1,1}`, which has two vertex-labeled and three stub-labeled graphs. The paper
says that the first is always smaller. -/
theorem ediam_swapGraph_eq :
    (swapGraph (vertexSpace .loopyMultigraph ![2, 1, 1])).ediam = 1 ∧
      (swapGraph (stubSpace .loopyMultigraph ![2, 1, 1])).ediam = 1 := by
  constructor
  · have : Nontrivial (vertexSpace .loopyMultigraph ![2, 1, 1]) := ⟨⟨_, _, fig4_ne⟩⟩
    rw [show swapGraph (vertexSpace .loopyMultigraph ![2, 1, 1]) = ⊤ from ?_,
      SimpleGraph.ediam_top]
    have h : IsSwap fig4G₁ fig4G₂ := ⟨0, 0, 1, 2, by decide, by decide⟩
    refine SimpleGraph.ext (funext fun G => funext fun H => propext ?_)
    rw [swapGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
    refine ⟨fun h => h.1, fun hne => ⟨hne, ?_⟩⟩
    revert G H
    rw [forall_fig4, forall_fig4, forall_fig4]
    exact ⟨⟨fun h => absurd rfl h, fun _ => .inl h⟩, fun _ => .inr h, fun h => absurd rfl h⟩
  · have hc : #(stubSpace .loopyMultigraph ![2, 1, 1]) = 3 := by
      rw [card_stubSpace_loopyMultigraph (by decide)]
      decide
    have : Nontrivial (stubSpace .loopyMultigraph ![2, 1, 1]) := by
      rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_coe, hc]
      norm_num
    rw [show swapGraph (stubSpace .loopyMultigraph ![2, 1, 1]) = ⊤ from ?_, SimpleGraph.ediam_top]
    refine SimpleGraph.ext (funext fun E => funext fun F => propext ?_)
    rw [swapGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
    refine ⟨fun h => h.1, fun hne => ⟨hne, .inl ?_⟩⟩
    have hE := (mem_stubSpace.1 E.2).1
    have hfin := finite_isSwap (E : LoopyMultigraph (Stub ![2, 1, 1]))
    have h1 : {F | IsSwap E.1 F} = (stubSpace .loopyMultigraph ![2, 1, 1]).erase E.1 := by
      refine Set.eq_of_subset_of_ncard_le (fun F hF => ?_) ?_ (Finset.finite_toSet _)
      · have hF : IsSwap E.1 F := hF
        refine mem_coe.2 (mem_erase.2 ⟨?_, ?_⟩)
        · rintro rfl
          exact not_isSwap_self hE hF
        · exact mem_stubSpace.2 ⟨fun s => (hF.degree_eq s).trans (hE s), allows_loopyMultigraph _⟩
      · rw [ncard_isSwap hE, Set.ncard_coe_finset, card_erase_of_mem E.2, hc]
        decide
    have h2 : F.1 ∈ {F | IsSwap E.1 F} := by
      rw [h1]
      exact mem_coe.2 (mem_erase.2 ⟨fun h => hne (Subtype.ext h.symm), F.2⟩)
    exact h2

end Fosdick2018
