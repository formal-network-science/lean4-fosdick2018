module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Sym.Card

/-! # Loopy graphs, double edge swaps and triangle-loop swaps

J. Nishimura, *The connectivity of graphs of graphs with self-loops and a given degree sequence*,
Journal of Complex Networks 6 (2018), 927-947, arXiv:1701.04888.

A loopy graph has at most one self-loop at each vertex and no parallel edges: it is a set of
unordered pairs of vertices. -/

@[expose] public section

open Finset

namespace External.Nishimura2018

variable {V : Type*} [DecidableEq V]

/-- The degree of a vertex in a loopy graph, a self-loop counted twice. -/
def degree (G : Finset (Sym2 V)) (i : V) : ℕ := ∑ e ∈ G, e.toMultiset.count i

/-- The double edge swap `(u,v), (x,y) ⇝ (u,x), (v,y)` of two different edges, which creates no
multiedge. -/
def DoubleSwap (G H : Finset (Sym2 V)) : Prop :=
  ∃ u v x y, s(u, v) ∈ G ∧ s(x, y) ∈ G ∧ s(u, v) ≠ s(x, y) ∧ s(u, x) ∉ G ∧ s(v, y) ∉ G ∧
    s(u, x) ≠ s(v, y) ∧ H = (G \ {s(u, v), s(x, y)}) ∪ {s(u, x), s(v, y)}

/-- The triangle-loop swap `(u,u), (v,v), (w,w) ⇝ (u,v), (v,w), (w,u)`, which creates no multiedge. -/
def LoopsToTriangle (G H : Finset (Sym2 V)) : Prop :=
  ∃ u v w, u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ s(u, u) ∈ G ∧ s(v, v) ∈ G ∧ s(w, w) ∈ G ∧
    s(u, v) ∉ G ∧ s(v, w) ∉ G ∧ s(w, u) ∉ G ∧
    H = (G \ {s(u, u), s(v, v), s(w, w)}) ∪ {s(u, v), s(v, w), s(w, u)}

/-- A triangle-loop swap in either direction. -/
def TriangleLoopSwap (G H : Finset (Sym2 V)) : Prop := LoopsToTriangle G H ∨ LoopsToTriangle H G

end External.Nishimura2018
