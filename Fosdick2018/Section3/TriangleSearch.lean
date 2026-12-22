module

public import Mathlib.Data.Bool.Basic
public import Mathlib.Tactic.Common

/-! # The graphs with the degrees `3, 3, 3, 3, 2, 2, 2, 2` that are close to `K₄ ∪ C₄`

A search over the edges of a graph on eight vertices, row by row of the adjacency matrix, for
`triangles_disconnected`. -/

@[expose] public section

namespace Fosdick2018.TriangleSearch

/-- Both truth values satisfy `f`. -/
def allBool (f : Bool → Bool) : Bool := f false && f true

theorem allBool_iff {f : Bool → Bool} : allBool f = true ↔ ∀ b, f b = true := by
  rw [allBool, Bool.and_eq_true, Bool.forall_bool]

/-- The implication, which does not evaluate `q` when `p` is false. -/
def implies (p q : Bool) : Bool := !p || q

theorem implies_iff {p q : Bool} : implies p q = true ↔ (p = true → q = true) := by
  cases p <;> simp [implies]

/-- The number of the edges that are present among three. -/
def sum3 (a b c : Bool) : ℕ := a.toNat + b.toNat + c.toNat

/-- The number of the edges that are present among four. -/
def sum4 (a b c d : Bool) : ℕ := a.toNat + b.toNat + c.toNat + d.toNat

/-- One when three edges are present, which form a triangle. -/
def tri (a b c : Bool) : ℕ := (a && b && c).toNat

/-- A simple graph on the vertices `0, …, 7` with the degrees `3, 3, 3, 3, 2, 2, 2, 2`, in which one
or two of the pairs of the vertices `0, 1, 2, 3` are not edges, has at most three triangles. The
variable `xij` tells whether `(i,j)` is an edge. -/
theorem triangles_le_three :
    (allBool fun x01 => allBool fun x02 => allBool fun x03 => allBool fun x12 =>
    allBool fun x13 => allBool fun x23 =>
    implies (Nat.ble 4 (sum3 x01 x02 x03 + sum3 x12 x13 x23)) <|
    implies (Nat.ble (sum3 x01 x02 x03 + sum3 x12 x13 x23) 5) <|
    allBool fun x04 => allBool fun x05 => allBool fun x06 => allBool fun x07 =>
    implies (Nat.beq (sum4 x01 x02 x03 x04 + sum3 x05 x06 x07) 3) <|
    allBool fun x14 => allBool fun x15 => allBool fun x16 => allBool fun x17 =>
    implies (Nat.beq (sum4 x01 x12 x13 x14 + sum3 x15 x16 x17) 3) <|
    allBool fun x24 => allBool fun x25 => allBool fun x26 => allBool fun x27 =>
    implies (Nat.beq (sum4 x02 x12 x23 x24 + sum3 x25 x26 x27) 3) <|
    allBool fun x34 => allBool fun x35 => allBool fun x36 => allBool fun x37 =>
    implies (Nat.beq (sum4 x03 x13 x23 x34 + sum3 x35 x36 x37) 3) <|
    allBool fun x45 => allBool fun x46 => allBool fun x47 =>
    implies (Nat.beq (sum4 x04 x14 x24 x34 + sum3 x45 x46 x47) 2) <|
    allBool fun x56 => allBool fun x57 =>
    implies (Nat.beq (sum4 x05 x15 x25 x35 + sum3 x45 x56 x57) 2) <|
    allBool fun x67 =>
    implies (Nat.beq (sum4 x06 x16 x26 x36 + sum3 x46 x56 x67) 2) <|
    implies (Nat.beq (sum4 x07 x17 x27 x37 + sum3 x47 x57 x67) 2) <|
    Nat.ble (tri x01 x02 x12 + tri x01 x03 x13 + tri x01 x04 x14 + tri x01 x05 x15 +
      tri x01 x06 x16 + tri x01 x07 x17 + tri x02 x03 x23 + tri x02 x04 x24 + tri x02 x05 x25 +
      tri x02 x06 x26 + tri x02 x07 x27 + tri x03 x04 x34 + tri x03 x05 x35 + tri x03 x06 x36 +
      tri x03 x07 x37 + tri x04 x05 x45 + tri x04 x06 x46 + tri x04 x07 x47 + tri x05 x06 x56 +
      tri x05 x07 x57 + tri x06 x07 x67 + tri x12 x13 x23 + tri x12 x14 x24 + tri x12 x15 x25 +
      tri x12 x16 x26 + tri x12 x17 x27 + tri x13 x14 x34 + tri x13 x15 x35 + tri x13 x16 x36 +
      tri x13 x17 x37 + tri x14 x15 x45 + tri x14 x16 x46 + tri x14 x17 x47 + tri x15 x16 x56 +
      tri x15 x17 x57 + tri x16 x17 x67 + tri x23 x24 x34 + tri x23 x25 x35 + tri x23 x26 x36 +
      tri x23 x27 x37 + tri x24 x25 x45 + tri x24 x26 x46 + tri x24 x27 x47 + tri x25 x26 x56 +
      tri x25 x27 x57 + tri x26 x27 x67 + tri x34 x35 x45 + tri x34 x36 x46 + tri x34 x37 x47 +
      tri x35 x36 x56 + tri x35 x37 x57 + tri x36 x37 x67 + tri x45 x46 x56 + tri x45 x47 x57 +
      tri x46 x47 x67 + tri x56 x57 x67) 3) = true := by
  decide +kernel

end Fosdick2018.TriangleSearch
