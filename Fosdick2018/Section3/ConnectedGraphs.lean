module

public import Fosdick2018.Section1.Figure1
public import Fosdick2018.Section2.Algorithm3
public import Fosdick2018.Section3.ConnectedMultigraphs
public import Fosdick2018.Section3.Loopy
public import Fosdick2018.External.Taylor1981.Connected

/-! # Section 3.2: connected graphs -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

omit [DecidableEq V] in
theorem enum_isConnected_ofSimpleGraph {G : SimpleGraph V} :
    IsConnected (ofSimpleGraph G) ↔ G.Connected := by
  have h : ∀ i j, Joined (ofSimpleGraph G) i j ↔ G.Reachable i j := fun i j => by
    rw [SimpleGraph.reachable_iff_reflTransGen, Joined]
    simp only [mem_ofSimpleGraph, SimpleGraph.mem_edgeSet]
  rw [SimpleGraph.connected_iff, IsConnected, and_comm]
  simp only [h]
  rfl

/-- Double edge swaps can rewire any connected simple graph to any other with the same degree
sequence, through connected graphs (Taylor 1981). -/
theorem swapsWithin_connected_simple {G H : LoopyMultigraph V} (hG : G ∈ connectedSpace .simple k)
    (hH : H ∈ connectedSpace .simple k) : SwapsWithin (connectedSpace .simple k) G H := by
  obtain ⟨hG1, hG2⟩ := mem_connectedSpace.1 hG
  obtain ⟨hH1, hH2⟩ := mem_connectedSpace.1 hH
  rw [mem_vertexSpace] at hG1 hH1
  obtain ⟨G, rfl⟩ := exists_ofSimpleGraph hG1.2
  obtain ⟨H, rfl⟩ := exists_ofSimpleGraph hH1.2
  have hpath := External.Taylor1981.connected_switching_connected
    (enum_isConnected_ofSimpleGraph.1 hG2) (enum_isConnected_ofSimpleGraph.1 hH2) fun i => by
      rw [← degree_ofSimpleGraph, ← degree_ofSimpleGraph, hG1.1, hH1.1]
  clear hH hH1 hH2
  induction hpath with
  | refl => exact .refl
  | tail _ h2 ih =>
    have hs := isSwap_ofSimpleGraph h2.1
    refine ih.tail ⟨hs, mem_connectedSpace.2 ⟨mem_vertexSpace.2 ⟨fun i => ?_,
      allows_ofSimpleGraph _⟩, enum_isConnected_ofSimpleGraph.2 h2.2⟩⟩
    rw [hs.degree_eq, SwapsWithin.degree_eq ih, hG1.1]

/-- **Section 3.2** (`connected_connected`). Double edge swaps can rewire any connected graph to any
other with the same degree sequence, through connected graphs of the same kind (Taylor 1981, for
simple graphs, multigraphs and pseudographs). It fails for loopy graphs without multiedges
(`connected_loopy_disconnected`). -/
theorem connectedSpace_connected {κ : Kind}
    (hκ : κ = .loopyMultigraph ∨ κ = .multigraph ∨ κ = .simple) (k : V → ℕ) :
    StronglyConnected (graphOfGraphs (stubLabeled k (connectedSpace κ k))) ∧
      StronglyConnected (vertexGraphOfGraphs k (connectedSpace κ k)) := by
  have h : StronglyConnected (graphOfGraphs (stubLabeled k (connectedSpace κ k))) := by
    refine (stronglyConnected_stubLabeled_iff (connectedSpace_subset κ k)).2 fun G hG H hH => ?_
    rcases hκ with rfl | rfl | rfl
    · exact swapsWithin_connected_multigraph (.inl rfl) hG hH
    · exact swapsWithin_connected_multigraph (.inr rfl) hG hH
    · exact swapsWithin_connected_simple hG hH
  exact ⟨h, stronglyConnected_vertexGraphOfGraphs (connectedSpace_subset κ k) h⟩

/-- The two connected loopy graphs with the degree sequence `{3,3,1,1}`. -/
theorem connectedSpace_loopy_eq : connectedSpace .loopy ![3, 3, 1, 1] =
    {{s(0, 0), s(0, 1), s(1, 2), s(1, 3)}, {s(1, 1), s(0, 1), s(0, 2), s(0, 3)}} := by
  classical
  rw [connectedSpace, filter_congr fun G _ => enum_isConnected_iff, vertexSpace_eq_filter]
  decide +kernel

/-- **Section 3.2** (`connected_loopy_disconnected`). For connected loopy graphs without multiedges
the space is not connected for some degree sequences, whether stub- or vertex-labeled: with the
degrees `{3,3,1,1}` it has two graphs, and no double edge swap transforms one into the other. The
paper says that double edge swaps can rewire "any connected graph" to any other; the theorem that it
cites, like Theorems 2.12 and 2.17, does not include this kind of graphs. -/
theorem connected_loopy_disconnected :
    ¬ StronglyConnected
        (graphOfGraphs (stubLabeled ![3, 3, 1, 1] (connectedSpace .loopy ![3, 3, 1, 1]))) ∧
      ¬ StronglyConnected
        (vertexGraphOfGraphs ![3, 3, 1, 1] (connectedSpace .loopy ![3, 3, 1, 1])) := by
  have h : ¬ StronglyConnected
      (vertexGraphOfGraphs ![3, 3, 1, 1] (connectedSpace .loopy ![3, 3, 1, 1])) := by
    refine not_stronglyConnected_of_isolated
      (G := {s(0, 0), s(0, 1), s(1, 2), s(1, 3)}) (H := {s(1, 1), s(0, 1), s(0, 2), s(0, 3)})
      (by rw [connectedSpace_loopy_eq]; simp) (by rw [connectedSpace_loopy_eq]; simp)
      (by decide) ?_
    rw [connectedSpace_loopy_eq]
    rintro H ⟨u, v, x, y, h, rfl⟩
    revert u v x y
    decide +kernel
  exact ⟨fun h' => h ((stronglyConnected_stubLabeled_iff_vertex (connectedSpace_subset _ _)).1 h'),
    h⟩

/-- **Section 3.2** (`connected_sampler`). When the swaps that would leave the space of connected
graphs are rejected, the algorithms of Section 2 sample uniformly from the connected simple graphs,
multigraphs or loopy multigraphs with a prescribed degree sequence. -/
theorem isUniformSampler_connected {κ : Kind}
    (hκ : κ = .loopyMultigraph ∨ κ = .multigraph ∨ κ = .simple)
    (h : (connectedSpace κ k).Nonempty) :
    IsUniformSampler (algorithm1 (stubLabeled k (connectedSpace κ k))) ∧
      IsUniformSampler (algorithm2 (connectedSpace κ k)) ∧
      IsUniformSampler (algorithm3 (connectedSpace κ k)) := by
  obtain ⟨h1, h2⟩ := connectedSpace_connected hκ k
  have hS := connectedSpace_subset κ k
  refine ⟨isUniformSampler_algorithm1 (stubLabeled_subset _) ?_ h1,
    isUniformSampler_algorithm2 hS h h2, isUniformSampler_algorithm3 hS h h2⟩
  obtain ⟨G, hG⟩ := h
  obtain ⟨E, hE, hEG⟩ := exists_unlabel (mem_vertexSpace.1 (hS hG)).1
  exact ⟨E, mem_stubLabeled.2 ⟨hE, hEG ▸ hG⟩⟩

/-! ### The `k`-Flipper -/

/-- The `ℓ`-Flipper swap: on a path `p_0, p_1, …, p_ℓ` of `ℓ` edges of `G` through distinct
vertices, the endpoints `p_0` and `p_ℓ` are swapped, so that `(p_0,p_1), (p_{ℓ-1},p_ℓ)` become
`(p_0,p_{ℓ-1}), (p_1,p_ℓ)`. -/
def IsFlip (ℓ : ℕ) (G H : LoopyMultigraph V) : Prop :=
  ∃ p : ℕ → V, Set.InjOn p (Set.Iic ℓ) ∧ (∀ i < ℓ, s(p i, p (i + 1)) ∈ G) ∧
    H = swap G (p 0) (p 1) (p (ℓ - 1)) (p ℓ)

section Flip

variable {W : Type*} [DecidableEq W] {ℓ : ℕ} {G H : LoopyMultigraph W}

/-- The path of a flip: the two edges that the flip removes are different edges of the graph, the
two edges that it adds are not self-loops, and the edges between them stay. -/
theorem IsFlip.enum_exists_path (hℓ : 3 ≤ ℓ) (h : IsFlip ℓ G H) :
    ∃ a b c d : W, H = swap G a b c d ∧ a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ b ≠ d ∧
      {s(a, b), s(c, d)} ≤ G ∧ Joined (G - {s(a, b), s(c, d)}) b c := by
  obtain ⟨p, hinj, hp, rfl⟩ := h
  have hne : ∀ {i j}, i ≤ ℓ → j ≤ ℓ → i ≠ j → p i ≠ p j := fun hi hj hij hpp =>
    hij (hinj hi hj hpp)
  have hlast : s(p (ℓ - 1), p ℓ) ∈ G := by
    have := hp (ℓ - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ ℓ)] at this
  refine ⟨p 0, p 1, p (ℓ - 1), p ℓ, rfl, hne (by omega) (by omega) (by omega),
    hne (by omega) (by omega) (by omega), hne (by omega) (by omega) (by omega),
    hne (by omega) (by omega) (by omega), ?_, ?_⟩
  · refine pair_le_iff.2 ⟨hp 0 (by omega), (Multiset.mem_erase_of_ne fun he => ?_).2 hlast⟩
    rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact hne (by omega) (by omega) (by omega) h1
    · exact hne (by omega) (by omega) (by omega) h1
  · have hmid : ∀ i, 1 ≤ i → i < ℓ - 1 →
        s(p i, p (i + 1)) ∈ G - {s(p 0, p 1), s(p (ℓ - 1), p ℓ)} := by
      intro i h1 h2
      rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_eq_zero_of_notMem
        (s := {s(p 0, p 1), s(p (ℓ - 1), p ℓ)}), Nat.sub_zero, Multiset.count_pos]
      · exact hp i (by omega)
      · rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, Sym2.eq_iff,
          Sym2.eq_iff]
        rintro ((⟨h3, -⟩ | ⟨-, h3⟩) | (⟨h3, -⟩ | ⟨h3, -⟩)) <;>
          exact hne (by omega) (by omega) (by omega) h3
    have : ∀ i, 1 ≤ i → i ≤ ℓ - 1 →
        Joined (G - {s(p 0, p 1), s(p (ℓ - 1), p ℓ)}) (p 1) (p i) := by
      intro i h1
      induction i, h1 using Nat.le_induction with
      | base => exact fun _ => .refl
      | succ i h1 ih => exact fun h2 => (ih (by omega)).tail (hmid i h1 (by omega))
    exact this (ℓ - 1) (by omega) le_rfl

/-- A swap `(a,b), (c,d) ⇝ (a,c), (b,d)` keeps the vertices joined that are joined, when `b` and
`c` are joined by the other edges. -/
theorem enum_joined_swap {a b c d : W} (hP : {s(a, b), s(c, d)} ≤ G)
    (hbc : Joined (G - {s(a, b), s(c, d)}) b c) {i j : W} (hij : Joined G i j) :
    Joined (swap G a b c d) i j := by
  have hle : ∀ x y, s(x, y) ∈ G - {s(a, b), s(c, d)} → s(x, y) ∈ swap G a b c d := fun _ _ h =>
    Multiset.mem_add.2 (.inl h)
  have hbc' : Joined (swap G a b c d) b c :=
    joined_of_edges (fun x y h => .single (hle x y h)) hbc
  have hac : Joined (swap G a b c d) a c := .single (Multiset.mem_add.2 (.inr (by simp)))
  have hbd : Joined (swap G a b c d) b d := .single (Multiset.mem_add.2 (.inr (by simp)))
  have hab : Joined (swap G a b c d) a b := hac.trans (joined_symm hbc')
  have hcd : Joined (swap G a b c d) c d := (joined_symm hbc').trans hbd
  refine joined_of_edges (fun x y hxy => ?_) hij
  rw [← Multiset.sub_add_cancel hP, Multiset.mem_add, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton, Sym2.eq_iff, Sym2.eq_iff] at hxy
  rcases hxy with h | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact .single (hle x y h)
  · exact hab
  · exact joined_symm hab
  · exact hcd
  · exact joined_symm hcd

end Flip

omit [Fintype V] in
/-- **Section 3.2** (`flipper_connectivity`). An `ℓ`-Flipper swap, for `ℓ ≥ 3`, results in a graph
that has the same connectivity before and after the swap. -/
theorem IsFlip.joined_iff {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {G H : LoopyMultigraph V} (h : IsFlip ℓ G H)
    (i j : V) : Joined H i j ↔ Joined G i j := by
  obtain ⟨a, b, c, d, rfl, -, -, -, -, hP, hbc⟩ := h.enum_exists_path hℓ
  refine ⟨fun hij => ?_, enum_joined_swap hP hbc⟩
  obtain ⟨h1, h2⟩ := swap_swap hP
  rw [← h2]
  refine enum_joined_swap h1 ?_ hij
  rw [swap, Multiset.add_sub_cancel_right]
  exact joined_symm hbc

omit [Fintype V] in
/-- **Section 3.2** (`flipper_degree`). A flip is a double edge swap, and preserves the degrees. -/
theorem IsFlip.isSwap {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {G H : LoopyMultigraph V} (h : IsFlip ℓ G H) :
    IsSwap G H ∧ ∀ i, degree H i = degree G i := by
  obtain ⟨a, b, c, d, rfl, -, -, -, -, hP, -⟩ := h.enum_exists_path hℓ
  have hs : IsSwap G (swap G a b c d) := ⟨a, b, c, d, hP, rfl⟩
  exact ⟨hs, hs.degree_eq⟩

omit [Fintype V] in
/-- **Section 3.2** (`flipper_no_loops`). A flip is unable to create a self-loop. -/
theorem IsFlip.weight_self {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {G H : LoopyMultigraph V} (h : IsFlip ℓ G H)
    (i : V) : weight H i i = weight G i i := by
  obtain ⟨a, b, c, d, rfl, hab, hcd, hac, hbd, -, -⟩ := h.enum_exists_path hℓ
  have h0 : ∀ {a b c d : V}, a ≠ b → c ≠ d →
      Multiset.count s(i, i) ({s(a, b), s(c, d)} : LoopyMultigraph V) = 0 := by
    intro a b c d hab hcd
    refine Multiset.count_eq_zero_of_notMem ?_
    rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, Sym2.eq_iff,
      Sym2.eq_iff]
    rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩))
    · exact hab (h1.symm.trans h2)
    · exact hab (h2.symm.trans h1)
    · exact hcd (h1.symm.trans h2)
    · exact hcd (h2.symm.trans h1)
  rw [weight, weight, swap, Multiset.count_add, Multiset.count_sub, h0 hab hcd, h0 hac hbd]
  rfl

/-- The bowtie, read as two triangles that share the vertex `0`. -/
def enum_bowtie : LoopyMultigraph (Fin 5) :=
  {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(3, 4)}

/-- **Section 3.2** (`flipper_not_connected`). A chain that uses only 3-Flipper swaps does not
necessarily explore the full space of connected graphs with a degree sequence: two triangles that
share a vertex (a bowtie), with the degree sequence `{4,2,2,2,2}`, cannot be flipped to any other
simple graph. -/
theorem flipper_not_connected :
    ∃ G ∈ connectedSpace .simple ![4, 2, 2, 2, 2],
      ∃ H ∈ connectedSpace .simple ![4, 2, 2, 2, 2], G ≠ H ∧
      ∀ F ∈ vertexSpace .simple ![4, 2, 2, 2, 2], ¬ IsFlip 3 G F := by
  have hmem : ∀ G ∈ ({enum_bowtie, {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 3), s(2, 4)}} :
      Finset (LoopyMultigraph (Fin 5))), G ∈ connectedSpace .simple ![4, 2, 2, 2, 2] := by
    intro G hG
    rw [mem_connectedSpace, mem_vertexSpace, enum_isConnected_iff]
    revert G
    decide +kernel
  refine ⟨enum_bowtie, hmem _ (by simp),
    {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 3), s(2, 4)}, hmem _ (by simp),
    by decide +kernel, ?_⟩
  have key : ∀ a b c d : Fin 5, [a, b, c, d].Nodup → s(a, b) ∈ enum_bowtie →
      s(b, c) ∈ enum_bowtie → s(c, d) ∈ enum_bowtie →
      ¬ Kind.simple.Allows (swap enum_bowtie a b c d) := by decide +kernel
  rintro F hF ⟨p, hinj, hp, rfl⟩
  have hne : ∀ {i j}, i ≤ 3 → j ≤ 3 → i ≠ j → p i ≠ p j := fun hi hj hij hpp =>
    hij (hinj hi hj hpp)
  refine key (p 0) (p 1) (p 2) (p 3) ?_ (hp 0 (by omega)) (hp 1 (by omega)) (hp 2 (by omega))
    (mem_vertexSpace.1 hF).2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨hne (by omega) (by omega) (by omega), hne (by omega) (by omega) (by omega),
    hne (by omega) (by omega) (by omega)⟩, ⟨hne (by omega) (by omega) (by omega),
    hne (by omega) (by omega) (by omega)⟩, hne (by omega) (by omega) (by omega)⟩

/-- The paths of three edges of `G` through four different vertices. -/
def threePaths (G : LoopyMultigraph V) : Finset (V × V × V × V) :=
  {p | [p.1, p.2.1, p.2.2.1, p.2.2.2].Nodup ∧ s(p.1, p.2.1) ∈ G ∧ s(p.2.1, p.2.2.1) ∈ G ∧
    s(p.2.2.1, p.2.2.2) ∈ G}

/-- The transition matrix of the 3-Flipper chain on a space `T`: a path of three edges is selected
uniformly at random, and its endpoints are swapped if the result is in `T`; otherwise the graph is
resampled. -/
noncomputable def flipperChain (T : Finset (LoopyMultigraph V)) : Matrix T T ℝ := fun G G' =>
  #{p ∈ threePaths G.1 | (if swap G.1 p.1 p.2.1 p.2.2.1 p.2.2.2 ∈ T then
    swap G.1 p.1 p.2.1 p.2.2.1 p.2.2.2 else G.1) = G'.1} / #(threePaths G.1)

/-- The connected simple graphs with the degree sequence `{3,2,2,2,1}`: a triangle with a path of
two edges at one of its vertices, or a cycle of four edges with an edge at one of its vertices. -/
def enum_flipperSpace : Finset (LoopyMultigraph (Fin 5)) :=
  {{s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(3, 4)}, {s(0, 1), s(0, 2), s(0, 3), s(1, 3), s(2, 4)},
    {s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(2, 3)}, {s(0, 1), s(0, 2), s(0, 4), s(1, 3), s(2, 3)},
    {s(0, 1), s(0, 3), s(0, 4), s(1, 2), s(2, 3)}, {s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3)}}

theorem enum_connectedSpace_eq : connectedSpace .simple ![3, 2, 2, 2, 1] = enum_flipperSpace := by
  classical
  rw [connectedSpace, filter_congr fun G _ => enum_isConnected_iff, vertexSpace_eq_filter]
  decide +kernel

/-- **Section 3.2** (`flipper_not_uniform`). The number of the paths of three edges depends on the
graph, and the uniform distribution is not a stationary distribution of the chain that selects one
of them uniformly at random, on the connected simple graphs with the degree sequence `{3,2,2,2,1}`.
The paper says that the chain which also uses an occasional bowtie swap has a uniform stationary
distribution; these graphs have five edges, and contain no bowtie, which has six. -/
theorem flipper_not_uniform :
    Matrix.vecMul (fun _ => 1 / (#(connectedSpace .simple ![3, 2, 2, 2, 1]) : ℝ))
        (flipperChain (connectedSpace .simple ![3, 2, 2, 2, 1])) ≠
      fun _ => 1 / (#(connectedSpace .simple ![3, 2, 2, 2, 1]) : ℝ) := by
  rw [enum_connectedSpace_eq]
  intro h
  set S := enum_flipperSpace with hS
  let K : LoopyMultigraph (Fin 5) := {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(3, 4)}
  let f : LoopyMultigraph (Fin 5) → ℚ := fun G =>
    #{p ∈ threePaths G | (if swap G p.1 p.2.1 p.2.2.1 p.2.2.2 ∈ S then
      swap G p.1 p.2.1 p.2.2.1 p.2.2.2 else G) = K} / #(threePaths G)
  have hf : ∑ G ∈ S, f G = 5 / 6 := by decide +kernel
  have hc : #S = 6 := by decide +kernel
  have h1 := congrFun h ⟨K, by decide +kernel⟩
  have h2 : ∑ G : S, flipperChain S G ⟨K, by decide +kernel⟩ = ((∑ G ∈ S, f G : ℚ) : ℝ) := by
    rw [← sum_coe_sort S f, Rat.cast_sum]
    refine sum_congr rfl fun G _ => ?_
    simp only [flipperChain, f]
    push_cast
    rfl
  simp only [Matrix.vecMul, dotProduct] at h1
  rw [← mul_sum, h2, hf, hc] at h1
  norm_num at h1

/-- The transition matrix of a 3-Flipper chain that proposes every path with the same probability in
every graph: four vertices are selected uniformly at random, and the endpoints are swapped if the
vertices are a path of three edges of the graph and the result is in `T`; otherwise the graph is
resampled. -/
noncomputable def flipperChainFixed (T : Finset (LoopyMultigraph V)) : Matrix T T ℝ := fun G G' =>
  #{p : V × V × V × V | (if p ∈ threePaths G.1 ∧ swap G.1 p.1 p.2.1 p.2.2.1 p.2.2.2 ∈ T then
    swap G.1 p.1 p.2.1 p.2.2.1 p.2.2.2 else G.1) = G'.1} / Fintype.card (V × V × V × V)

/-- The flip of a path `(a,b,c,d)` leaves the path `(a,c,b,d)`, whose flip restores the graph. -/
theorem mem_threePaths_swap {G : LoopyMultigraph V} {a b c d : V}
    (h : (a, b, c, d) ∈ threePaths G) :
    (a, c, b, d) ∈ threePaths (swap G a b c d) ∧ swap (swap G a b c d) a c b d = G := by
  obtain ⟨hn, h1, h2, h3⟩ : [a, b, c, d].Nodup ∧ s(a, b) ∈ G ∧ s(b, c) ∈ G ∧ s(c, d) ∈ G := by
    simpa [threePaths] using h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hn
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hn
  have hP : {s(a, b), s(c, d)} ≤ G := by
    refine pair_le_iff.2 ⟨h1, (Multiset.mem_erase_of_ne fun he => ?_).2 h3⟩
    rcases Sym2.eq_iff.1 he with ⟨h, -⟩ | ⟨-, h⟩
    · exact hac h.symm
    · exact had h.symm
  obtain ⟨h4, h5⟩ := swap_swap hP
  obtain ⟨h6, h7⟩ := pair_le_iff.1 h4
  refine ⟨?_, h5⟩
  have h8 : s(c, b) ∈ swap G a b c d := by
    refine Multiset.mem_add.2 (.inl ?_)
    rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_eq_zero_of_notMem
      (s := {s(a, b), s(c, d)}), Nat.sub_zero, Multiset.count_pos, Sym2.eq_swap]
    · exact h2
    · rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, Sym2.eq_iff,
        Sym2.eq_iff]
      rintro ((⟨h, -⟩ | ⟨h, -⟩) | (⟨-, h⟩ | ⟨-, h⟩))
      · exact hac h.symm
      · exact hbc h.symm
      · exact hbd h
      · exact hbc h
  simp only [threePaths, mem_filter_univ, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨⟨hac, hab, had⟩, ⟨Ne.symm hbc, hcd⟩, hbd⟩, h6, h8, Multiset.mem_of_mem_erase h7⟩

/-- **Section 3.2** (`flipper_uniform`). The 3-Flipper chain that draws four vertices uniformly at
random (`flipperChainFixed`), and so proposes every path with the same probability in every graph,
has the uniform distribution as a stationary distribution, on every space of graphs, also when it
occasionally makes a step of another chain with a doubly stochastic matrix `B`, such as one with the
bowtie swap. For `k = 3` this is a correct form of the statement of the paper, whose chain selects a
path uniformly among those of the graph (`flipper_not_uniform`). -/
theorem flipper_uniform [Nonempty V] {T : Finset (LoopyMultigraph V)} {B : Matrix T T ℝ}
    (hB : B ∈ doublyStochastic ℝ T) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Matrix.vecMul (fun _ => 1 / (#T : ℝ)) ((1 - ε) • flipperChainFixed T + ε • B) =
      fun _ => 1 / (#T : ℝ) := by
  have hsymm : ∀ G G' : T, flipperChainFixed T G G' = flipperChainFixed T G' G := by
    have hle : ∀ G G' : T, G ≠ G' →
        #{p : V × V × V × V | (if p ∈ threePaths G.1 ∧ swap G.1 p.1 p.2.1 p.2.2.1 p.2.2.2 ∈ T then
          swap G.1 p.1 p.2.1 p.2.2.1 p.2.2.2 else G.1) = G'.1} ≤
        #{p : V × V × V × V | (if p ∈ threePaths G'.1 ∧ swap G'.1 p.1 p.2.1 p.2.2.1 p.2.2.2 ∈ T
          then swap G'.1 p.1 p.2.1 p.2.2.1 p.2.2.2 else G'.1) = G.1} := by
      intro G G' hne
      refine card_le_card_of_injOn (fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2)) ?_ ?_
      · rintro ⟨a, b, c, d⟩ hp
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
        split_ifs at hp with hc
        · obtain ⟨h2, h3⟩ := mem_threePaths_swap hc.1
          rw [← hp, h3]
          exact ite_eq_left ⟨h2, G.2⟩
        · exact absurd (Subtype.ext hp) hne
      · rintro ⟨a, b, c, d⟩ - ⟨a', b', c', d'⟩ - h
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
    intro G G'
    rcases eq_or_ne G G' with rfl | hne
    · rfl
    · rw [flipperChainFixed, flipperChainFixed, le_antisymm (hle G G' hne) (hle G' G hne.symm)]
  have hrow : ∀ G : T, ∑ G', flipperChainFixed T G G' = 1 := by
    intro G
    simp only [flipperChainFixed]
    rw [← sum_div, div_eq_one_iff_eq (by positivity), ← Nat.cast_sum, Nat.cast_inj]
    let f : V × V × V × V → T := fun p =>
      ⟨if p ∈ threePaths G.1 ∧ swap G.1 p.1 p.2.1 p.2.2.1 p.2.2.2 ∈ T then
        swap G.1 p.1 p.2.1 p.2.2.1 p.2.2.2 else G.1, by
          split_ifs with h
          · exact h.2
          · exact G.2⟩
    rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) fun _ _ => mem_univ _]
    refine sum_congr rfl fun G' _ => congrArg card (filter_congr fun p _ => ?_)
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hF : flipperChainFixed T ∈ doublyStochastic ℝ T :=
    mem_doublyStochastic_iff_sum.2 ⟨fun G G' => by unfold flipperChainFixed; positivity, hrow,
      fun G' => by rw [← hrow G']; exact sum_congr rfl fun G _ => hsymm G G'⟩
  have := vecMul_uniform_of_mem_doublyStochastic
    (convex_doublyStochastic hF hB (sub_nonneg.2 h1) h0 (sub_add_cancel 1 ε))
  rwa [Fintype.card_coe] at this

end Fosdick2018
