module

public import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # The Havel–Hakimi theorem and algorithm

V. Havel, *A remark on the existence of finite graphs* (Czech), Časopis Pěst. Mat. 80 (1955),
477-480; S. L. Hakimi, *On realizability of a set of integers as degrees of the vertices of a linear
graph. I*, J. Soc. Indust. Appl. Math. 10 (1962), 496-506.

A degree sequence is graphical if and only if the sequence that remains is graphical after a vertex
`v` of degree `k_v` is joined to `k_v` other vertices of the largest degrees. The algorithm repeats
this step until all the remaining degrees are zero. -/

@[expose] public section

open Finset

namespace External.Havel1955

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A degree sequence is graphical when a simple graph has it. -/
def Graphical (k : V → ℕ) : Prop :=
  ∃ G : SimpleGraph V, ∀ i, Nat.card (G.neighborSet i) = k i

/-- `T` consists of `k_v` vertices other than `v` whose degrees are the largest. -/
structure IsLargest (k : V → ℕ) (v : V) (T : Finset V) : Prop where
  notMem : v ∉ T
  card : #T = k v
  largest : ∀ t ∈ T, ∀ s ∉ T, s ≠ v → k s ≤ k t

/-- The degrees that remain after `v` is joined to the vertices of `T`. -/
def reduce (k : V → ℕ) (v : V) (T : Finset V) : V → ℕ :=
  fun i => if i = v then 0 else if i ∈ T then k i - 1 else k i

/-- The edges between `v` and the vertices of `T`. -/
def star (v : V) (T : Finset V) : SimpleGraph V := SimpleGraph.fromRel fun a b => a = v ∧ b ∈ T

/-- A complete run of the Havel–Hakimi algorithm on the degrees `k`, with any choice of the vertex
`v` and of the ties between equal degrees, and the graph that it produces. -/
inductive Run : (V → ℕ) → SimpleGraph V → Prop
  | done {k : V → ℕ} (h : ∀ i, k i = 0) : Run k ⊥
  | step {k : V → ℕ} {v : V} {T : Finset V} {G : SimpleGraph V} (hv : 0 < k v)
      (hT : IsLargest k v T) (hpos : ∀ t ∈ T, 0 < k t) (h : Run (reduce k v T) G) :
      Run k (G ⊔ star v T)

/-- **The Havel–Hakimi theorem.** For any vertex `v` and any choice `T` of `k_v` other vertices of the
largest degrees, the degrees `k` are graphical if and only if the vertices of `T` have positive
degrees and the remaining degrees are graphical. -/
theorem graphical_iff_reduce {k : V → ℕ} {v : V} {T : Finset V} (hT : IsLargest k v T) :
    Graphical k ↔ (∀ t ∈ T, 0 < k t) ∧ Graphical (reduce k v T) := by
  sorry

/-- The graph that the algorithm produces has the degrees `k`. -/
theorem Run.card_neighborSet {k : V → ℕ} {G : SimpleGraph V} (h : Run k G) (i : V) :
    Nat.card (G.neighborSet i) = k i := by
  sorry

/-- The algorithm runs to its end on a graphical degree sequence. -/
theorem Graphical.exists_run {k : V → ℕ} (h : Graphical k) : ∃ G, Run k G := by
  sorry

end External.Havel1955
