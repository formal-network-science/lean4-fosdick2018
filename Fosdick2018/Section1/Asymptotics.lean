module

public import Fosdick2018.Section1.StubMatching
public import Fosdick2018.Section2.Remarks

/-! # Section 1.3: the number of graphs that are not simple, in large graphs -/

@[expose] public section

open Finset Filter Topology

namespace Fosdick2018

variable {V : Type*} [DecidableEq V] [Fintype V] {k : V → ℕ}

/-- The first moments of the numbers of self-loops and of pairs of
parallel edges bound the proportion of the stub-labeled graphs that are not simple
(`nonsimple_bound`). -/
theorem nonsimpleProportion_le (heven : Even (∑ i, k i)) (hM : 2 ≤ numEdges k) :
    nonsimpleProportion k ≤ pairSum k / (2 * (2 * numEdges k - 1)) +
      (pairSum k : ℝ) ^ 2 / (4 * (2 * numEdges k - 1) * (2 * numEdges k - 3)) := by
  sorry

/-- Each stub-labeled simple graph has `∑ C(k_i, 2)` swaps to graphs with a self-loop, and each
graph with a self-loop has at most `2 (M - 1)` swaps to simple graphs (`nonsimple_lower_bound`). -/
theorem card_simple_mul_le (k : V → ℕ) :
    #(stubSpace .simple k) * ∑ i, (k i).choose 2 ≤
      2 * (numEdges k - 1) *
        #{E ∈ stubSpace .loopyMultigraph k | ¬ Kind.simple.Allows (unlabel E)} := by
  sorry

/-- **Section 1.3** (`nonsimple_small`). Along a sequence of degree sequences, the proportion of the
stub-labeled graphs with self-loops or multiedges tends to zero if and only if `∑ k_i (k_i - 1)` is
small compared with `M`. The paper states, after Bollobás 1980, that these graphs are asymptotically
few for degrees that do "not grow too quickly", which is not enough (`nonsimple_not_small`). -/
theorem nonsimple_small_iff {n : ℕ → ℕ} (k : ∀ t, Fin (n t) → ℕ)
    (heven : ∀ t, Even (∑ i, k t i)) :
    Tendsto (fun t => nonsimpleProportion (k t)) atTop (𝓝 0) ↔
      Tendsto (fun t => (pairSum (k t) : ℝ) / numEdges (k t)) atTop (𝓝 0) := by
  sorry

/-- **Section 1.3** (`nonsimple_not_small`). The number of stub-labeled graphs with self-loops or
multiedges is not asymptotically small for bounded degrees: when all the degrees are two, at least
one stub-labeled graph in three is not simple, however large the graph. -/
theorem nonsimple_not_small {n : ℕ} (hn : 0 < n) :
    1 / 3 ≤ nonsimpleProportion fun _ : Fin n => 2 := by
  sorry

end Fosdick2018
