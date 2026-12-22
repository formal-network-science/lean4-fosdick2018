module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Peixoto2012.External.Taylor1981.Basic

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

omit [DecidableEq V] [Fintype V] in
/-- The edges of the star at `v`. -/
theorem tay_star_adj {v : V} {T : Finset V} (hv : v ∉ T) {i j : V} :
    (star v T).Adj i j ↔ (i = v ∧ j ∈ T) ∨ (j = v ∧ i ∈ T) := by
  rw [star, SimpleGraph.fromRel_adj]
  constructor
  · exact fun h => h.2
  · refine fun h => ⟨?_, h⟩
    rintro rfl
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact hv h

/-- The star at `v` adds to a graph with the reduced degrees the edges that are missing. -/
theorem tay_card_neighborSet_sup_star {k : V → ℕ} {v : V} {T : Finset V} {G : SimpleGraph V}
    (hv : v ∉ T) (hcard : #T = k v) (hpos : ∀ t ∈ T, 0 < k t)
    (hG : ∀ i, Nat.card (G.neighborSet i) = reduce k v T i) (i : V) :
    Nat.card ((G ⊔ star v T).neighborSet i) = k i := by
  have hv0 : G.neighborSet v = ∅ := by
    have h := hG v
    rw [reduce, ite_eq_left rfl, Nat.card_coe_set_eq, Set.ncard_eq_zero] at h
    exact h
  have hGv : ∀ j, ¬ G.Adj j v := fun j hj => by
    have : j ∈ G.neighborSet v := hj.symm
    rw [hv0] at this
    exact this
  rw [Nat.card_coe_set_eq]
  by_cases hi : i = v
  · subst hi
    have : (G ⊔ star i T).neighborSet i = (T : Set V) := by
      ext j
      simp only [SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj, tay_star_adj hv, mem_coe]
      have := hGv j
      rw [G.adj_comm] at this
      simp only [this, false_or, true_and]
      exact ⟨fun h => h.elim id fun h => absurd h.2 hv, Or.inl⟩
    rw [this, Set.ncard_coe_finset, hcard]
  · have h := hG i
    rw [reduce, ite_eq_right hi, Nat.card_coe_set_eq] at h
    by_cases hT : i ∈ T
    · have : (G ⊔ star v T).neighborSet i = insert v (G.neighborSet i) := by
        ext j
        simp only [SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj, tay_star_adj hv,
          Set.mem_insert_iff, hi, hT, false_and, false_or, and_true]
        exact or_comm
      rw [ite_eq_left hT] at h
      rw [this, Set.ncard_insert_of_notMem (hGv i), h]
      exact Nat.sub_add_cancel (hpos i hT)
    · have : (G ⊔ star v T).neighborSet i = G.neighborSet i := by
        ext j
        simp [tay_star_adj hv, hi, hT]
      rw [ite_eq_right hT] at h
      rw [this, h]

omit [DecidableEq V] in
/-- One exchange: if a vertex `t` of `T` is not a neighbour of `v`, a switching joins `v` to `t` in
place of a neighbour of `v` outside `T`. -/
theorem tay_exists_switching_inter {k : V → ℕ} {v : V} {T : Finset V} (hT : IsLargest k v T)
    {G : SimpleGraph V} (hG : ∀ i, Nat.card (G.neighborSet i) = k i) {t : V} (ht : t ∈ T)
    (hvt : ¬ G.Adj v t) :
    ∃ G' : SimpleGraph V, (∀ i, Nat.card (G'.neighborSet i) = k i) ∧
      ((T : Set V) ∩ G.neighborSet v).ncard < ((T : Set V) ∩ G'.neighborSet v).ncard := by
  simp only [Nat.card_coe_set_eq] at hG
  -- a neighbour `s` of `v` outside `T`
  obtain ⟨s, hsv, hsT⟩ : ∃ s, G.Adj v s ∧ s ∉ T := by
    by_contra hcon
    push Not at hcon
    have hlt : G.neighborSet v ⊂ (T : Set V) :=
      Set.ssubset_iff_exists.2 ⟨hcon, t, ht, hvt⟩
    have := Set.ncard_lt_ncard hlt
    rw [hG, Set.ncard_coe_finset, hT.card] at this
    exact lt_irrefl _ this
  have hst : s ≠ t := fun h => hsT (h ▸ ht)
  have hle : (G.neighborSet s).ncard ≤ (G.neighborSet t).ncard := by
    rw [hG, hG]
    exact hT.largest t ht s hsT hsv.ne'
  -- a neighbour `w` of `t` that is not a neighbour of `s`
  obtain ⟨w, htw, hws, hsw⟩ : ∃ w, G.Adj t w ∧ w ≠ s ∧ ¬ G.Adj s w := by
    by_contra hcon
    push Not at hcon
    by_cases h : G.Adj t s
    · have hsub : insert v (insert t (G.neighborSet t \ {s})) ⊆ G.neighborSet s := by
        intro w hw
        rcases hw with rfl | rfl | ⟨hw, hws⟩
        · exact hsv.symm
        · exact h.symm
        · exact hcon w hw hws
      have := Set.ncard_le_ncard hsub
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
        Set.ncard_sdiff_singleton_of_mem h] at this
      · have : 0 < (G.neighborSet t).ncard := (Set.ncard_pos).2 ⟨s, h⟩
        omega
      · exact fun h => G.irrefl h.1
      · rintro (h | h)
        · exact hT.notMem (h ▸ ht)
        · exact hvt h.1.symm
    · have hsub : insert v (G.neighborSet t) ⊆ G.neighborSet s := by
        intro w hw
        rcases hw with rfl | hw
        · exact hsv.symm
        · exact hcon w hw fun e => h (e ▸ hw)
      have := Set.ncard_le_ncard hsub
      rw [Set.ncard_insert_of_notMem fun h => hvt (SimpleGraph.Adj.symm h)] at this
      omega
  have hwv : w ≠ v := fun h => hvt (h ▸ htw.symm)
  have hvt' : v ≠ t := fun h => hT.notMem (h ▸ ht)
  obtain ⟨G', hsw⟩ := External.Taylor1981.samp_exists_isSwitching (G := G) hsv htw.symm hvt' hws hvt
    (fun h => hsw h.symm) (by simp [hwv.symm, hvt'])
  have hadj := External.Taylor1981.samp_isSwitching_adj hsw
  refine ⟨G', fun i => ?_, Set.ncard_lt_ncard (Set.ssubset_iff_exists.2 ⟨?_, t, ⟨ht, ?_⟩, ?_⟩)⟩
  · rw [External.Taylor1981.samp_isSwitching_card_neighborSet hsw, Nat.card_coe_set_eq, hG]
  · rintro a ⟨ha, hva⟩
    refine ⟨ha, (hadj v a).2 (Or.inl ⟨hva, ?_, ?_⟩)⟩
    · have : a ≠ s := fun h => hsT (h ▸ ha)
      simp [this, hsv.ne]
    · simp [hwv.symm, hvt']
  · exact (hadj v t).2 (Or.inr (Or.inl rfl))
  · exact fun h => hvt h.2

omit [DecidableEq V] in
/-- A graphical degree sequence has a simple graph in which the neighbours of `v` are the vertices
of `T`: a graph in which `v` has the most neighbours in `T`. -/
theorem Graphical.tay_exists_neighborSet_eq {k : V → ℕ} (h : Graphical k) {v : V} {T : Finset V}
    (hT : IsLargest k v T) :
    ∃ G : SimpleGraph V, (∀ i, Nat.card (G.neighborSet i) = k i) ∧ G.neighborSet v = T := by
  obtain ⟨G₀, hG₀⟩ := h
  have : Nonempty {G : SimpleGraph V // ∀ i, Nat.card (G.neighborSet i) = k i} := ⟨⟨G₀, hG₀⟩⟩
  obtain ⟨⟨G, hG⟩, hmax⟩ := Finite.exists_max
    fun G : {G : SimpleGraph V // ∀ i, Nat.card (G.neighborSet i) = k i} =>
      ((T : Set V) ∩ G.1.neighborSet v).ncard
  refine ⟨G, hG, (Set.eq_of_subset_of_ncard_le (fun t ht => ?_) ?_).symm⟩
  · by_contra hvt
    obtain ⟨G', hG', hlt⟩ := tay_exists_switching_inter hT hG ht hvt
    exact absurd (hmax ⟨G', hG'⟩) (not_le.2 hlt)
  · rw [← Nat.card_coe_set_eq, hG, Set.ncard_coe_finset, hT.card]

omit [Fintype V] in
/-- Among the elements of `S`, some `m` have the largest values of `f`. -/
theorem tay_exists_subset_card_eq_forall_le (f : V → ℕ) (S : Finset V) {m : ℕ} (hm : m ≤ #S) :
    ∃ T ⊆ S, #T = m ∧ ∀ t ∈ T, ∀ s ∈ S, s ∉ T → f s ≤ f t := by
  induction m with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ m ih =>
    obtain ⟨T, hTS, hT, hle⟩ := ih (by omega)
    have hne : (S \ T).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hTS]
      omega
    obtain ⟨x, hx, hmax⟩ := exists_max_image _ f hne
    rw [mem_sdiff] at hx
    refine ⟨insert x T, insert_subset hx.1 hTS, by rw [card_insert_of_notMem hx.2, hT], ?_⟩
    intro t ht s hs hsT
    rw [mem_insert, not_or] at hsT
    rcases mem_insert.1 ht with rfl | ht
    · exact hmax s (mem_sdiff.2 ⟨hs, hsT.2⟩)
    · exact hle t ht s hs hsT.2

/-- In a graphical degree sequence, `k_v` vertices other than `v` have the largest degrees. -/
theorem Graphical.tay_exists_isLargest {k : V → ℕ} (h : Graphical k) (v : V) :
    ∃ T, IsLargest k v T := by
  obtain ⟨G, hG⟩ := h
  have hle : k v ≤ #(univ.erase v) := by
    rw [← hG, Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard fun w hw => ?_
    simpa using (G.ne_of_adj hw).symm
  obtain ⟨T, hTS, hT, hmax⟩ := tay_exists_subset_card_eq_forall_le k _ hle
  exact ⟨T, fun h => by simpa using hTS h, hT, fun t ht s hs hsv =>
    hmax t ht s (mem_erase.2 ⟨hsv, mem_univ _⟩) hs⟩

/-- **The Havel–Hakimi theorem.** For any vertex `v` and any choice `T` of `k_v` other vertices of
the largest degrees, the degrees `k` are graphical if and only if the vertices of `T` have positive
degrees and the remaining degrees are graphical.

Proof: Havel's exchange argument (his Theorems 3 and 4), for an arbitrary vertex `v`, as in D. J.
Kleitman and D. L. Wang, *Algorithms for constructing graphs and digraphs with given valences and
factors*, Discrete Math. 6 (1973), 79-88. Havel takes a vertex of the smallest degree, and Hakimi
(Theorem 5) one of the largest. Among the simple graphs with the degrees `k`, one in which `v`
has the most neighbours in `T` has `T` as the set of the neighbours of `v`, and the removal of
`v` leaves the reduced degrees. Conversely the star at `v` is added to a graph with the reduced
degrees. -/
theorem graphical_iff_reduce {k : V → ℕ} {v : V} {T : Finset V} (hT : IsLargest k v T) :
    Graphical k ↔ (∀ t ∈ T, 0 < k t) ∧ Graphical (reduce k v T) := by
  constructor
  · intro h
    obtain ⟨G, hG, hv⟩ := h.tay_exists_neighborSet_eq hT
    have hadj : ∀ t, G.Adj v t ↔ t ∈ T := fun t => by
      rw [← SimpleGraph.mem_neighborSet, hv, mem_coe]
    refine ⟨fun t ht => ?_, G.deleteIncidenceSet v, fun i => ?_⟩
    · rw [← hG, Nat.card_coe_set_eq, Set.ncard_pos]
      exact ⟨v, ((hadj t).2 ht).symm⟩
    · rw [reduce, Nat.card_coe_set_eq]
      split_ifs with h1 h2
      · rw [Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
        exact fun j hj => (SimpleGraph.deleteIncidenceSet_adj.1 hj).2.1 h1
      · have : (G.deleteIncidenceSet v).neighborSet i = G.neighborSet i \ {v} := by
          ext j
          simp [SimpleGraph.deleteIncidenceSet_adj, h1]
        rw [this, Set.ncard_sdiff_singleton_of_mem ((hadj i).2 h2).symm, ← Nat.card_coe_set_eq, hG]
      · have : (G.deleteIncidenceSet v).neighborSet i = G.neighborSet i := by
          ext j
          simp only [SimpleGraph.mem_neighborSet, SimpleGraph.deleteIncidenceSet_adj, ne_eq, h1,
            not_false_eq_true, true_and, and_iff_left_iff_imp]
          rintro hj rfl
          exact h2 ((hadj i).1 hj.symm)
        rw [this, ← Nat.card_coe_set_eq, hG]
  · rintro ⟨hpos, G, hG⟩
    exact ⟨G ⊔ star v T, tay_card_neighborSet_sup_star hT.notMem hT.card hpos hG⟩

/-- The graph that the algorithm produces has the degrees `k`: in the graph of the reduced sequence
the vertex `v` is isolated, and the star adds its edges to `T`. -/
theorem Run.card_neighborSet {k : V → ℕ} {G : SimpleGraph V} (h : Run k G) (i : V) :
    Nat.card (G.neighborSet i) = k i := by
  induction h generalizing i with
  | done h => simp [h i]
  | step hv hT hpos _ ih => exact tay_card_neighborSet_sup_star hT.notMem hT.card hpos ih i

/-- The algorithm runs to its end on a graphical degree sequence: each step reduces the sum of the
degrees, and the reduced sequence is graphical. -/
theorem Graphical.exists_run {k : V → ℕ} (h : Graphical k) : ∃ G, Run k G := by
  obtain ⟨n, hn⟩ : ∃ n, ∑ i, k i = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
  by_cases h0 : ∀ i, k i = 0
  · exact ⟨⊥, .done h0⟩
  · push Not at h0
    obtain ⟨v, hv⟩ := h0
    obtain ⟨T, hT⟩ := h.tay_exists_isLargest v
    obtain ⟨hpos, hred⟩ := (graphical_iff_reduce hT).1 h
    have hlt : ∑ i, reduce k v T i < n := by
      rw [← hn]
      refine sum_lt_sum (fun i _ => ?_) ⟨v, mem_univ _, ?_⟩
      · rw [reduce]
        split_ifs <;> omega
      · rw [reduce, ite_eq_left rfl]
        exact Nat.pos_of_ne_zero hv
    obtain ⟨G, hG⟩ := ih _ hlt hred rfl
    exact ⟨G ⊔ star v T, .step (Nat.pos_of_ne_zero hv) hT hpos hG⟩

end External.Havel1955
