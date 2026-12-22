module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Fosdick2018/Challenge.lean`.

This module imports exactly what the Challenge imports: Lean and Mathlib, and nothing from this
project or from any other repository of the collection. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace Fosdick2018

open Filter Finset Topology

/-! ### Graphs and graph spaces (Section 1) -/

/-- A graph on the labeled vertices `V` that may have self-loops and multiedges, given by the
multiset of its edges. The other graphs of the paper are the loopy multigraphs of a certain
`Kind`. -/
abbrev LoopyMultigraph (V : Type*) := Multiset (Sym2 V)

variable {V : Type*} [DecidableEq V]

/-- The entry `w_ij` of the adjacency matrix: the number of edges between `i` and `j`. A self-loop
counts once in `w_ii`. -/
def weight (G : LoopyMultigraph V) (i j : V) : ℕ := G.count s(i, j)

/-- The degree of a vertex: the number of edge ends at it, two for a self-loop. -/
def degree (G : LoopyMultigraph V) (i : V) : ℕ := (G.map fun e => e.toMultiset.count i).sum

/-- The first two choices that specify a graph space: whether its graphs may have self-loops, and
whether they may have multiedges. -/
structure Kind where
  /-- Self-loops are allowed. -/
  loops : Bool
  /-- Multiedges are allowed. -/
  multiedges : Bool

namespace Kind

/-- Simple graphs: no self-loops, no multiedges. -/
def simple : Kind := ⟨false, false⟩

/-- Loopy graphs: self-loops, but no multiedges (and no two self-loops at one vertex). -/
def loopy : Kind := ⟨true, false⟩

/-- Multigraphs: multiedges, but no self-loops. -/
def multigraph : Kind := ⟨false, true⟩

/-- Loopy multigraphs: self-loops and multiedges. -/
def loopyMultigraph : Kind := ⟨true, true⟩

/-- The graph `G` is of the kind `κ`. -/
def Allows (κ : Kind) (G : LoopyMultigraph V) : Prop :=
  (κ.loops = false → ∀ e ∈ G, ¬ e.IsDiag) ∧ (κ.multiedges = false → G.Nodup)

instance (κ : Kind) (G : LoopyMultigraph V) : Decidable (κ.Allows G) :=
  inferInstanceAs (Decidable (_ ∧ _))

end Kind

variable [Fintype V]

/-- The number of edges `M = ½ ∑ k_i` of a graph with degree sequence `k`. -/
def numEdges (k : V → ℕ) : ℕ := (∑ i, k i) / 2

/-- The space of the vertex-labeled graphs of the kind `κ` with degree sequence `k`: the graphs
with `M` edges and the degrees `k_i`. -/
def vertexSpace (κ : Kind) (k : V → ℕ) : Finset (LoopyMultigraph V) :=
  {G ∈ univ.image fun G : Sym (Sym2 V) (numEdges k) => (G : Multiset (Sym2 V)) |
    (∀ i, degree G i = k i) ∧ κ.Allows G}

/-- The stubs, or half-edges, of the degree sequence `k`: the vertex `i` has `k_i` of them. -/
abbrev Stub (k : V → ℕ) := Σ i, Fin (k i)

/-- The vertex-labeled graph that a graph on the stubs becomes upon removal of the stub labels. -/
def unlabel {k : V → ℕ} (E : LoopyMultigraph (Stub k)) : LoopyMultigraph V :=
  E.map (Sym2.map Sigma.fst)

/-- The stub-labeled graphs of a space `S` of graphs with degree sequence `k`: the sets of edges
between stubs in which each stub has degree one, and which become a graph of `S` upon removal of
the stub labels. -/
def stubLabeled (k : V → ℕ) (S : Finset (LoopyMultigraph V)) :
    Finset (LoopyMultigraph (Stub k)) :=
  {E ∈ vertexSpace .loopyMultigraph (fun _ : Stub k => 1) | unlabel E ∈ S}

/-- The space of the stub-labeled graphs of the kind `κ` with degree sequence `k`. -/
def stubSpace (κ : Kind) (k : V → ℕ) : Finset (LoopyMultigraph (Stub k)) :=
  stubLabeled k (vertexSpace κ k)

/-! ### Double edge swaps and graphs of graphs (Section 2) -/

section Swap

variable {α : Type*} [DecidableEq α]

/-- The double edge swap `(u,v), (x,y) ⇝ (u,x), (v,y)`, which replaces one copy of each of the
edges `(u,v)` and `(x,y)` of `G`. It is stub-labeled when `α` is the set of stubs, and
vertex-labeled when it is the set of vertices. -/
def swap (G : LoopyMultigraph α) (u v x y : α) : LoopyMultigraph α :=
  G - {s(u, v), s(x, y)} + {s(u, x), s(v, y)}

/-- A double edge swap transforms `G` into `H`. -/
def IsSwap (G H : LoopyMultigraph α) : Prop :=
  ∃ u v x y, {s(u, v), s(x, y)} ≤ G ∧ H = swap G u v x y

/-- Two graphs of `S` are joined by double edge swaps that stay in `S`. -/
abbrev SwapsWithin (S : Finset (LoopyMultigraph α)) :
    LoopyMultigraph α → LoopyMultigraph α → Prop :=
  Relation.ReflTransGen fun G H => IsSwap G H ∧ H ∈ S

/-- The graph of graphs `𝒢` of a space `T` of stub-labeled graphs, a directed graph with vertex set
`T`, by the number of its edges `E → E'`: one for each graph `F` that a double edge swap makes of
`E`. The edge goes to `F` when `F` is in `T`; when the swap would leave the space, it is a self-loop
at `E`. -/
noncomputable def graphOfGraphs (T : Finset (LoopyMultigraph α)) : Matrix T T ℕ :=
  fun E E' => {F | IsSwap (E : LoopyMultigraph α) F ∧ (if F ∈ T then F else E) = E'}.ncard

end Swap

/-- The graph of vertex-labeled graphs `𝒢^vert` of the space `S`: the weighted directed graph made
of the graph of the stub-labeled graphs of `S` by treating stub-isomorphic graphs as one. -/
noncomputable def vertexGraphOfGraphs (k : V → ℕ) (S : Finset (LoopyMultigraph V)) :
    Matrix S S ℕ :=
  fun G G' => ∑ E : stubLabeled k S, ∑ E' : stubLabeled k S,
    if unlabel E.1 = G ∧ unlabel E'.1 = G' then graphOfGraphs (stubLabeled k S) E E' else 0

section Digraph

variable {S : Type*} [Fintype S]

/-- A weighted directed graph is regular when all the vertices have the same total weight of
outgoing edges and the same total weight of incoming edges, and the two are equal. -/
def IsRegularDigraph (W : Matrix S S ℕ) : Prop :=
  ∃ d, ∀ s, ∑ t, W s t = d ∧ ∑ t, W t s = d

omit [Fintype S] in
/-- A directed graph is strongly connected when every vertex can be reached from any other. -/
def StronglyConnected (W : Matrix S S ℕ) : Prop :=
  ∀ s t, Relation.ReflTransGen (fun a b => 0 < W a b) s t

/-- A directed graph is aperiodic when the greatest common divisor of the lengths of its cycles is
one. There is a closed walk of length `n` at `s` when `(W ^ n) s s` is positive. -/
def Aperiodic [DecidableEq S] {R : Type*} [Semiring R] [LT R] (W : Matrix S S R) : Prop :=
  ∀ d : ℕ, (∀ n, 0 < n → ∀ s, 0 < (W ^ n) s s → d ∣ n) → d = 1

/-- The transition matrix of the random walk on a weighted directed graph. -/
noncomputable def randomWalk (W : Matrix S S ℕ) : Matrix S S ℝ :=
  fun s t => (W s t : ℝ) / ∑ t', (W s t' : ℝ)

/-- The Markov chain with the transition matrix `P` is ergodic, and its samples obey asymptotically
the uniform distribution on `S`: the uniform distribution is its only stationary distribution, and
the limit of the distribution after `n` steps from any initial state. -/
structure IsUniformSampler [DecidableEq S] (P : Matrix S S ℝ) : Prop where
  /-- The rows of `P` are probability distributions. -/
  stochastic : P ∈ Matrix.rowStochastic ℝ S
  /-- The chain is irreducible. -/
  irreducible : P.IsIrreducible
  /-- The chain is aperiodic. -/
  aperiodic : Aperiodic P
  /-- The uniform distribution is the unique stationary distribution. -/
  stationary : ∀ π : S → ℝ, (∀ s, 0 ≤ π s) → ∑ s, π s = 1 →
    (Matrix.vecMul π P = π ↔ ∀ s, π s = 1 / Fintype.card S)
  /-- The distribution after `n` steps tends to the uniform distribution. -/
  tendsto : ∀ s t, Tendsto (fun n => (P ^ n) s t) atTop (𝓝 (1 / Fintype.card S))

end Digraph

/-- The graph of graphs of a space, as an undirected graph without its self-loops. -/
def swapGraph {α : Type*} [DecidableEq α] (T : Finset (LoopyMultigraph α)) : SimpleGraph T :=
  SimpleGraph.fromRel fun G H => IsSwap (G : LoopyMultigraph α) H

/-! ### The sampling algorithms -/

section Algorithms

variable {α : Type*} [DecidableEq α]

/-- The mean of `f` over the equally likely elements of a multiset. -/
noncomputable def mean {ι : Type*} (s : Multiset ι) (f : ι → ℝ) : ℝ :=
  (s.map f).sum / s.card

/-- The two ways `(u,v)` and `(v,u)` to write an edge, which coincide for a self-loop. -/
def orientations (e : Sym2 α) : Multiset (α × α) :=
  Sym2.lift ⟨fun u v => {(u, v), (v, u)}, fun _ _ => Multiset.pair_comm _ _⟩ e

/-- The transition matrix of double edge swap MCMC on the space `T`. From `G`, two distinct edges
are chosen at random, `(u,v)` and then `(x,y)`, each written in one of its two ways at random, which
chooses one of the two possible swaps. If the swap `(u,v), (x,y) ⇝ (u,x), (v,y)` would leave the
space, `G` is resampled; otherwise the swap is made with probability `accept G u v x y`, and `G` is
resampled with the remaining probability. A graph with fewer than two edges is resampled. -/
noncomputable def swapChain (T : Finset (LoopyMultigraph α))
    (accept : LoopyMultigraph α → α → α → α → α → ℝ) : Matrix T T ℝ := fun G G' =>
  let stay : ℝ := if G = G' then 1 else 0
  if G.1.card < 2 then stay else
    mean G.1 fun e₁ => mean (G.1.erase e₁) fun e₂ =>
      mean (orientations e₁) fun p => mean (orientations e₂) fun q =>
        if swap G.1 p.1 p.2 q.1 q.2 ∈ T then
          accept G p.1 p.2 q.1 q.2 * (if swap G.1 p.1 p.2 q.1 q.2 = G' then 1 else 0) +
            (1 - accept G p.1 p.2 q.1 q.2) * stay
        else stay

/-- Algorithm 1, stub-labeled MCMC: every swap within the space is made. -/
noncomputable def algorithm1 (T : Finset (LoopyMultigraph α)) : Matrix T T ℝ :=
  swapChain T fun _ _ _ _ _ => 1

/-- The probability `P` with which Algorithm 2 makes the swap of the edges `(u,v)` and `(x,y)`. -/
noncomputable def accept2 (G : LoopyMultigraph α) (u v x y : α) : ℝ :=
  (if s(u, v) = s(x, y) then 2 / (weight G u v * (weight G u v - 1))
    else 1 / (weight G u v * weight G x y) : ℝ) * if u = v ∨ x = y then 1 / 2 else 1

/-- Algorithm 2, vertex-labeled MCMC. -/
noncomputable def algorithm2 (S : Finset (LoopyMultigraph α)) : Matrix S S ℝ :=
  swapChain S accept2

/-- The probability `P = min(1, SwapsFrom / SwapsTo)` with which the algorithm of the supplementary
materials makes the swap `(u,v), (x,y) ⇝ (u,x), (v,y)`, by the number of distinct vertices among
`u, v, x, y`. It is `0` where the algorithm resamples the current graph. -/
noncomputable def accept3 (G : LoopyMultigraph α) (u v x y : α) : ℝ :=
  let w : α → α → ℝ := fun a b => weight G a b
  if #{u, v, x, y} = 4 then min 1 ((w u x + 1) * (w v y + 1) / (w u v * w x y))
  else if #{u, v, x, y} = 3 then
    if u = v ∨ x = y then min 1 ((w u x + 1) * (w v y + 1) / (2 * w u v * w x y))
    else min 1 (2 * (w u x + 1) * (w v y + 1) / (w u v * w x y))
  else if #{u, v, x, y} = 2 then
    if u = v ∧ x = y then min 1 (1 / 2 * (w u x + 2) * (w u x + 1) / (2 * w u u * w x x))
    else if u = v ∨ x = y then 0
    else min 1 (2 * (w u u + 1) * (w v v + 1) / (1 / 2 * w u v * (w u v - 1)))
  else 0

/-- The algorithm of the supplementary materials (Algorithm SM1), vertex-labeled MCMC that computes
the numbers of forward and of reverse swaps. A rejected swap ends the step, as in Algorithm 2: the
printed algorithm has no "continue" after "resample current graph". -/
noncomputable def algorithm3 (S : Finset (LoopyMultigraph α)) : Matrix S S ℝ :=
  swapChain S accept3

/-- The number of possible double edge swaps with the effect of `(u,v), (x,y) ⇝ (u,x), (v,y)`, when
the stubs are told apart: the number of pairs of edges, times two when one of the edges is a
self-loop. This is the second column of the table of Lemma 2.16, and the labels of Figure 5 when
their misprints are corrected: the figure prints `w_uu w_uu` for `w_uu (w_uu - 1)` on one vertex,
names a vertex `v` for `x` on two vertices, and prints `w_uy` for `w_xv` and for `w_uv` on
three. -/
def swapsTo (G : LoopyMultigraph α) (u v x y : α) : ℕ :=
  (if s(u, v) = s(x, y) then (weight G u v).choose 2 else weight G u v * weight G x y) *
    if u = v ∨ x = y then 2 else 1

end Algorithms

/-! ### Other samplers (Sections 1.3 and 3) -/

/-- The degree sequence `{n, 1, …, 1}` of a star with `n` leaves, whose largest degree grows with
the graph. -/
def starDegrees (n : ℕ) : Option (Fin n) → ℕ := fun i => i.elim n fun _ => 1

/-- The stub-matching process on a set `A` of unpaired stubs, as the probability with which it
produces the set of edges `E`. A pair of stubs is chosen uniformly at random among the unpaired
ones and connected, until fewer than two remain. The first argument bounds the number of steps. -/
noncomputable def matchProb {α : Type*} [DecidableEq α] : ℕ → Finset α → LoopyMultigraph α → ℝ
  | 0, _, E => if E = 0 then 1 else 0
  | n + 1, A, E =>
    if #A < 2 then (if E = 0 then 1 else 0) else
      ∑ e ∈ A.sym2 with ¬ e.IsDiag,
        1 / ((#A).choose 2 : ℝ) * if e ∈ E then matchProb n (A \ e.toFinset) (E.erase e) else 0

/-- The vertices `i` and `j` are joined by a path of `G`. -/
def Joined (G : LoopyMultigraph V) (i j : V) : Prop :=
  Relation.ReflTransGen (fun a b => s(a, b) ∈ G) i j

/-- The graph forms a single connected component. -/
def IsConnected (G : LoopyMultigraph V) : Prop := Nonempty V ∧ ∀ i j, Joined G i j

open Classical in
/-- The space of the connected graphs of the kind `κ` with degree sequence `k`. -/
noncomputable def connectedSpace (κ : Kind) (k : V → ℕ) : Finset (LoopyMultigraph V) :=
  {G ∈ vertexSpace κ k | IsConnected G}

/-- The triangle-loop swap `(u,u), (v,v), (w,w) ⇝ (u,v), (v,w), (w,u)` at three different vertices,
or its reciprocal. `f` gives the vertex of an edge end: it is the identity for vertex-labeled
graphs, and the projection from the stubs to the vertices for stub-labeled ones. -/
def IsTriangleLoopSwap {α : Type*} (f : α → V) (G H : LoopyMultigraph α) : Prop :=
  ∃ (R : LoopyMultigraph α) (u u' v v' w w' : α), f u = f u' ∧ f v = f v' ∧ f w = f w' ∧
    f u ≠ f v ∧ f v ≠ f w ∧ f w ≠ f u ∧
    ((G = R + {s(u, u'), s(v, v'), s(w, w')} ∧ H = R + {s(u', v), s(v', w), s(w', u)}) ∨
      (G = R + {s(u', v), s(v', w), s(w', u)} ∧ H = R + {s(u, u'), s(v, v'), s(w, w')}))

open Classical in
/-- Three edges of `G` are chosen at random. If they are three self-loops, or a triangle, and a
triangle-loop swap of them stays in the space `T`, it is made; otherwise `G` is resampled. Three
self-loops between given stubs become one of `ways` triangles, and each swap, in both directions,
is made with probability `1 / ways`: `ways` is `1` for vertex-labeled graphs and `8` for
stub-labeled ones. -/
noncomputable def triangleLoopChain {α : Type*} [DecidableEq α] (f : α → V) (ways : ℕ)
    (T : Finset (LoopyMultigraph α)) : Matrix T T ℝ := fun G G' =>
  if G = G' then
    1 - #{H : T | IsTriangleLoopSwap f G.1 H.1} / (ways * (G.1.card.choose 3) : ℝ)
  else if IsTriangleLoopSwap f G.1 G'.1 then 1 / (ways * (G.1.card.choose 3) : ℝ) else 0

/-! ### Counts and expectations (Sections 1.3, 4 and 5) -/

/-- `q(G)`: the number of stub-labeled graphs that correspond to the vertex-labeled graph `G`. -/
def numLabelings (k : V → ℕ) (G : LoopyMultigraph V) : ℕ := #(stubLabeled k {G})

/-- `∑ k_i (k_i - 1)`, twice the number of pairs of stubs that belong to one vertex. -/
def pairSum (k : V → ℕ) : ℕ := ∑ i, k i * (k i - 1)

/-- The proportion of the stub-labeled loopy multigraphs that are not simple. -/
noncomputable def nonsimpleProportion (k : V → ℕ) : ℝ :=
  #{E ∈ stubSpace .loopyMultigraph k | ¬ Kind.simple.Allows (unlabel E)} /
    #(stubSpace .loopyMultigraph k)

/-- The mean `μ` of a trait `x` of the vertices across the stubs of the degree sequence `k`. -/
noncomputable def stubMean (k : V → ℕ) (x : V → ℝ) : ℝ := (∑ s : Stub k, x s.1) / ∑ i, (k i : ℝ)

/-- The variance `σ²` of a trait `x` of the vertices across the stubs. -/
noncomputable def stubVariance (k : V → ℕ) (x : V → ℝ) : ℝ :=
  stubMean k fun i => (x i - stubMean k x) ^ 2

/-- The assortativity of a graph for the trait `x`. Degree assortativity is the case `x_i = k_i`:
`r = ((1/M) ∑_{(u,v) ∈ E} x_u x_v - μ²) / σ²`. -/
noncomputable def assortativity (k : V → ℕ) (x : V → ℝ) (G : LoopyMultigraph V) : ℝ :=
  (1 / (numEdges k : ℝ) * (G.map fun e => (e.toMultiset.map x).prod).sum - stubMean k x ^ 2) /
    stubVariance k x

/-- The entry `A_ij` of the adjacency matrix in the modularity: the number of edges between `i` and
`j`, with `A_ii` twice the number of self-loops, so that the row sums are the degrees. The paper
counts a self-loop once in Section 1 (`weight`), and does not say how Section 5.3 counts it. -/
def adjacency (G : LoopyMultigraph V) (i j : V) : ℕ :=
  if i = j then 2 * weight G i i else weight G i j

/-- The mean of `f` over the vertex-labeled graphs of the stub-labeled loopy multigraphs. -/
noncomputable def stubExpectation (k : V → ℕ) (f : LoopyMultigraph V → ℝ) : ℝ :=
  (∑ E ∈ stubSpace .loopyMultigraph k, f (unlabel E)) / #(stubSpace .loopyMultigraph k)

end Fosdick2018
-- END SHARED DEFINITIONS
