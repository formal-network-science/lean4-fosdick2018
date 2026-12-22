module

public import Fosdick2018.Section1.Figure1
public import Fosdick2018.Section2.Algorithm3
public import Fosdick2018.External.Taylor1981.Connected

/-! # Section 3.2: connected graphs -/

@[expose] public section

open Finset

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-- **Section 3.2** (`connected_connected`). Double edge swaps can rewire any connected simple graph
to any other with the same degree sequence, through connected graphs (Taylor 1981). -/
theorem connectedSpace_connected (k : V → ℕ) :
    StronglyConnected (graphOfGraphs (stubLabeled k (connectedSpace k))) ∧
      StronglyConnected (vertexGraphOfGraphs k (connectedSpace k)) := by
  sorry

/-- **Section 3.2** (`connected_sampler`). When the swaps that would leave the space of connected
graphs are rejected, the algorithms of Section 2 sample uniformly from the connected simple graphs
with a prescribed degree sequence. -/
theorem isUniformSampler_connected (h : (connectedSpace k).Nonempty) :
    IsUniformSampler (algorithm1 (stubLabeled k (connectedSpace k))) ∧
      IsUniformSampler (algorithm2 (connectedSpace k)) ∧
      IsUniformSampler (algorithm3 (connectedSpace k)) := by
  sorry

/-! ### The `k`-Flipper -/

/-- The `ℓ`-Flipper swap: on a path `p_0, p_1, …, p_ℓ` of `ℓ` edges of `G` through distinct
vertices, the endpoints `p_0` and `p_ℓ` are swapped, so that `(p_0,p_1), (p_{ℓ-1},p_ℓ)` become
`(p_0,p_{ℓ-1}), (p_1,p_ℓ)`. -/
def IsFlip (ℓ : ℕ) (G H : LoopyMultigraph V) : Prop :=
  ∃ p : ℕ → V, Set.InjOn p (Set.Iic ℓ) ∧ (∀ i < ℓ, s(p i, p (i + 1)) ∈ G) ∧
    H = swap G (p 0) (p 1) (p (ℓ - 1)) (p ℓ)

/-- **Section 3.2** (`flipper_connectivity`). An `ℓ`-Flipper swap, for `ℓ ≥ 3`, results in a graph
that has the same connectivity before and after the swap. -/
theorem IsFlip.joined_iff {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {G H : LoopyMultigraph V} (h : IsFlip ℓ G H)
    (i j : V) : Joined H i j ↔ Joined G i j := by
  sorry

/-- **Section 3.2** (`flipper_degree`). A flip is a double edge swap, and preserves the degrees. -/
theorem IsFlip.isSwap {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {G H : LoopyMultigraph V} (h : IsFlip ℓ G H) :
    IsSwap G H := by
  sorry

/-- **Section 3.2** (`flipper_no_loops`). A flip is unable to create a self-loop. -/
theorem IsFlip.weight_self {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {G H : LoopyMultigraph V} (h : IsFlip ℓ G H)
    (i : V) : weight H i i = weight G i i := by
  sorry

/-- **Section 3.2** (`flipper_not_connected`). A chain that uses only 3-Flipper swaps does not
necessarily explore the full space of connected graphs with a degree sequence: two triangles that
share a vertex (a bowtie), with the degree sequence `{4,2,2,2,2}`, cannot be flipped to any other
simple graph. -/
theorem flipper_not_connected :
    ∃ G ∈ connectedSpace ![4, 2, 2, 2, 2], ∃ H ∈ connectedSpace ![4, 2, 2, 2, 2], G ≠ H ∧
      ∀ F ∈ vertexSpace .simple ![4, 2, 2, 2, 2], ¬ IsFlip 3 G F := by
  sorry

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

/-- **Section 3.2** (`flipper_not_uniform`). The number of the paths of three edges depends on the
graph, and the uniform distribution is not a stationary distribution of the chain that selects one
of them uniformly at random, on the connected simple graphs with the degree sequence `{3,2,2,2,1}`.
The paper says that the chain which also uses an occasional bowtie swap has a uniform stationary
distribution; these graphs have five edges, and contain no bowtie, which has six. -/
theorem flipper_not_uniform :
    Matrix.vecMul (fun _ => 1 / (#(connectedSpace ![3, 2, 2, 2, 1]) : ℝ))
        (flipperChain (connectedSpace ![3, 2, 2, 2, 1])) ≠
      fun _ => 1 / (#(connectedSpace ![3, 2, 2, 2, 1]) : ℝ) := by
  sorry

end Fosdick2018
