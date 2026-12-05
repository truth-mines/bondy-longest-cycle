module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.List.Nodup
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false

/-!
# Finite Simple Graph Foundations for Bondy's Longest-Cycle Conjecture

This module develops self-contained finite graph theory on `SimpleGraph V` without external graph
minors or deep prerequisites:
- Neighborhoods, restricted degrees, and cross-edge counts;
- Simple paths, simple cycles, cyclic arcs, arc replacement (detour splicing), longest cycles,
  and locally longest cycles;
- Subgraph connectedness, connected components, vertex connectivity, and longest-path cycle
  closure (Dirac closure);
- Undirected Menger's theorem on finite graphs by ordered-edge-count induction, yielding both
  the Fan-Menger lemma and König/Fan independent-edge matching (`lem:22`);
- Subpath spacing (`lem:21`), maximal strong attachments and cyclic segment counting
  (`lem:23`, `eq:41-counting`), and the Minimal Cut-Component Lemma for end-blocks.
-/

set_option autoImplicit false

@[expose] public section

namespace BondyLongestCycle

open SimpleGraph Finset

section Neighborhoods

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Neighbors of `vert` inside a vertex subset `sub`. -/
def neighborsIn (G : SimpleGraph V) [DecidableRel G.Adj] (sub : Finset V) (vert : V) : Finset V :=
  sub.filter (G.Adj vert)

/-- Degree of `vert` into a vertex subset `sub`. -/
def degIn (G : SimpleGraph V) [DecidableRel G.Adj] (sub : Finset V) (vert : V) : ℕ :=
  (neighborsIn G sub vert).card

/-- Vertices of `target` having at least one neighbor in `srcSet`. -/
def openNeighborhood (G : SimpleGraph V) [DecidableRel G.Adj]
    (srcSet target : Finset V) : Finset V :=
  target.filter (fun w => ∃ u ∈ srcSet, G.Adj u w)

/-- Number of edges between `leftSet` and `rightSet` (counted as ordered pairs `(u, v)` with
`u ∈ leftSet`, `v ∈ rightSet`, `G.Adj u v`; equals the undirected edge count when disjoint). -/
def edgesBetween (G : SimpleGraph V) [DecidableRel G.Adj]
    (leftSet rightSet : Finset V) : ℕ :=
  ∑ u ∈ leftSet, degIn G rightSet u

lemma mem_neighborsIn {G : SimpleGraph V} [DecidableRel G.Adj] {sub : Finset V} {u v : V} :
    v ∈ neighborsIn G sub u ↔ v ∈ sub ∧ G.Adj u v := by
  simp [neighborsIn]

lemma mem_openNeighborhood {G : SimpleGraph V} [DecidableRel G.Adj]
    {srcSet target : Finset V} {w : V} :
    w ∈ openNeighborhood G srcSet target ↔ w ∈ target ∧ ∃ u ∈ srcSet, G.Adj u w := by
  simp [openNeighborhood]

lemma openNeighborhood_subset {G : SimpleGraph V} [DecidableRel G.Adj]
    {srcSet target : Finset V} :
    openNeighborhood G srcSet target ⊆ target :=
  Finset.filter_subset _ _

lemma degIn_univ (G : SimpleGraph V) [DecidableRel G.Adj] (vert : V) :
    degIn G Finset.univ vert = G.degree vert := by
  unfold degIn neighborsIn
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

lemma degIn_le_card (G : SimpleGraph V) [DecidableRel G.Adj] (sub : Finset V) (vert : V) :
    degIn G sub vert ≤ sub.card :=
  Finset.card_filter_le _ _

lemma degIn_le_card_erase (G : SimpleGraph V) [DecidableRel G.Adj] (sub : Finset V) (vert : V) :
    degIn G sub vert ≤ (sub.erase vert).card := by
  apply Finset.card_le_card
  intro w hw
  rw [mem_neighborsIn] at hw
  exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.2).symm, hw.1⟩

lemma degIn_union_of_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    {subA subB : Finset V} (hDisj : Disjoint subA subB) (vert : V) :
    degIn G (subA ∪ subB) vert = degIn G subA vert + degIn G subB vert := by
  unfold degIn neighborsIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hDisj

lemma degIn_sdiff_add (G : SimpleGraph V) [DecidableRel G.Adj]
    {subA subB : Finset V} (hSub : subA ⊆ subB) (vert : V) :
    degIn G (subB \ subA) vert + degIn G subA vert = degIn G subB vert := by
  have hDisj : Disjoint (subB \ subA) subA := Finset.sdiff_disjoint
  rw [← degIn_union_of_disjoint G hDisj, Finset.sdiff_union_of_subset hSub]

lemma degIn_mono (G : SimpleGraph V) [DecidableRel G.Adj]
    {subA subB : Finset V} (hSub : subA ⊆ subB) (vert : V) :
    degIn G subA vert ≤ degIn G subB vert := by
  rw [← degIn_sdiff_add G hSub]
  omega

lemma edgesBetween_comm (G : SimpleGraph V) [DecidableRel G.Adj]
    (leftSet rightSet : Finset V) :
    edgesBetween G leftSet rightSet = edgesBetween G rightSet leftSet := by
  unfold edgesBetween degIn neighborsIn
  have hCardSum : ∀ (s : Finset V) (p : V → Prop) [DecidablePred p],
      (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
    intro s p _
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [hCardSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases hAdj : G.Adj u v
  · simp [hAdj, SimpleGraph.Adj.symm hAdj]
  · have hSymm : ¬ G.Adj v u := fun h => hAdj (SimpleGraph.Adj.symm h)
    simp [hAdj, hSymm]

lemma edgesBetween_eq_sum_openNeighborhood (G : SimpleGraph V) [DecidableRel G.Adj]
    (srcSet target : Finset V) :
    edgesBetween G srcSet target =
      ∑ w ∈ openNeighborhood G srcSet target, degIn G srcSet w := by
  rw [edgesBetween_comm]
  unfold edgesBetween
  symm
  apply Finset.sum_subset openNeighborhood_subset
  intro w hwTarget hwNot
  rw [mem_openNeighborhood] at hwNot
  push Not at hwNot
  unfold degIn neighborsIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u hu
  exact fun hAdj => hwNot hwTarget u hu (SimpleGraph.Adj.symm hAdj)

lemma edgesBetween_union_right (G : SimpleGraph V) [DecidableRel G.Adj]
    (leftSet : Finset V) {rightA rightB : Finset V} (hDisj : Disjoint rightA rightB) :
    edgesBetween G leftSet (rightA ∪ rightB) =
      edgesBetween G leftSet rightA + edgesBetween G leftSet rightB := by
  unfold edgesBetween
  simp_rw [degIn_union_of_disjoint G hDisj]
  exact Finset.sum_add_distrib

lemma edgesBetween_union_left (G : SimpleGraph V) [DecidableRel G.Adj]
    {leftA leftB : Finset V} (hDisj : Disjoint leftA leftB) (rightSet : Finset V) :
    edgesBetween G (leftA ∪ leftB) rightSet =
      edgesBetween G leftA rightSet + edgesBetween G leftB rightSet := by
  rw [edgesBetween_comm, edgesBetween_union_right G rightSet hDisj,
    edgesBetween_comm G rightSet leftA, edgesBetween_comm G rightSet leftB]

lemma edgesBetween_le_card_mul (G : SimpleGraph V) [DecidableRel G.Adj]
    (leftSet rightSet : Finset V) :
    edgesBetween G leftSet rightSet ≤ leftSet.card * rightSet.card := by
  unfold edgesBetween
  calc
    ∑ u ∈ leftSet, degIn G rightSet u ≤ ∑ _u ∈ leftSet, rightSet.card :=
      Finset.sum_le_sum fun u _ => degIn_le_card G rightSet u
    _ = leftSet.card * rightSet.card := by simp

end Neighborhoods

section PathsAndCycles

variable {V : Type*}

/-- A nonempty simple path in `G` represented as a duplicate-free list of adjacent vertices.
Its vertex count is `path.length` and its edge-length is `path.length - 1`. -/
def IsSimplePath (G : SimpleGraph V) (path : List V) : Prop :=
  path ≠ [] ∧ path.Nodup ∧
    ∀ (idx : ℕ) (hIdx : idx + 1 < path.length), G.Adj path[idx] path[idx + 1]

/-- A simple path in `G` from `src` to `dst`. -/
def IsSimplePathBetween (G : SimpleGraph V) (src dst : V) (path : List V) : Prop :=
  IsSimplePath G path ∧ path.head? = some src ∧ path.getLast? = some dst

/-- A simple path in `G` all of whose vertices lie in `sub`. -/
def PathInSubgraph (G : SimpleGraph V) (sub : Finset V) (path : List V) : Prop :=
  IsSimplePath G path ∧ ∀ v ∈ path, v ∈ sub

/-- A simple path from `src` to `dst` (`src ≠ dst`) with at least one internal vertex and all
internal vertices lying inside `comp`. -/
def IsThroughPath (G : SimpleGraph V) (comp : Finset V) (src dst : V) (path : List V) : Prop :=
  IsSimplePathBetween G src dst path ∧ src ≠ dst ∧ 3 ≤ path.length ∧
    ∀ (idx : ℕ) (_ : 0 < idx) (hHi : idx + 1 < path.length), path[idx] ∈ comp

/-- A simple cycle in `G` represented as a duplicate-free list of length at least 3 with cyclic
adjacency. -/
def IsSimpleCycle (G : SimpleGraph V) (cyc : List V) : Prop :=
  3 ≤ cyc.length ∧ cyc.Nodup ∧
    ∀ idx : Fin cyc.length,
      G.Adj cyc[idx.val] (cyc[(idx.val + 1) % cyc.length]'(Nat.mod_lt _ (by have := idx.isLt; omega)))

/-- Clockwise cyclic distance from `posA` to `posB` on a cycle of length `len`. -/
def cycleDist (len posA posB : ℕ) : ℕ :=
  if posA ≤ posB then posB - posA else len - posA + posB

lemma cycleDist_add_symm {len posA posB : ℕ} (hA : posA < len) (hB : posB < len)
    (hNe : posA ≠ posB) :
    cycleDist len posA posB + cycleDist len posB posA = len := by
  unfold cycleDist
  split_ifs <;> omega

lemma cycleDist_pos {len posA posB : ℕ} (hA : posA < len) (_hB : posB < len)
    (hNe : posA ≠ posB) :
    1 ≤ cycleDist len posA posB := by
  unfold cycleDist
  split_ifs <;> omega

lemma isSimplePath_singleton (G : SimpleGraph V) (vert : V) :
    IsSimplePath G [vert] := by
  refine ⟨by simp, List.nodup_singleton vert, ?_⟩
  intro idx hIdx
  simp at hIdx

lemma isSimplePathBetween_singleton (G : SimpleGraph V) (vert : V) :
    IsSimplePathBetween G vert vert [vert] :=
  ⟨isSimplePath_singleton G vert, rfl, rfl⟩

lemma isSimplePath_pair {G : SimpleGraph V} {u v : V} (hAdj : G.Adj u v) :
    IsSimplePath G [u, v] := by
  refine ⟨by simp, ?_, ?_⟩
  · simp [G.ne_of_adj hAdj]
  · intro idx hIdx
    have hEq : idx = 0 := by simp at hIdx; omega
    subst hEq
    simpa using hAdj

lemma isSimplePathBetween_pair {G : SimpleGraph V} {u v : V} (hAdj : G.Adj u v) :
    IsSimplePathBetween G u v [u, v] :=
  ⟨isSimplePath_pair hAdj, rfl, rfl⟩

lemma isSimplePath_length_pos {G : SimpleGraph V} {path : List V} (hPath : IsSimplePath G path) :
    0 < path.length :=
  List.length_pos_of_ne_nil hPath.1

lemma isSimplePath_head_getElem {G : SimpleGraph V} {src dst : V} {path : List V}
    (hPath : IsSimplePathBetween G src dst path) (hPos : 0 < path.length) :
    path[0] = src := by
  have hHead := hPath.2.1
  rw [List.head?_eq_getElem?] at hHead
  rw [List.getElem?_eq_getElem hPos] at hHead
  exact Option.some.inj hHead

lemma isSimplePath_end_getElem {G : SimpleGraph V} {src dst : V} {path : List V}
    (hPath : IsSimplePathBetween G src dst path) (hPos : 0 < path.length) :
    path[path.length - 1] = dst := by
  have hEnd := hPath.2.2
  rw [List.getLast?_eq_getElem?] at hEnd
  have hLt : path.length - 1 < path.length := by omega
  rw [List.getElem?_eq_getElem hLt] at hEnd
  exact Option.some.inj hEnd

lemma isSimplePathBetween_mem_src {G : SimpleGraph V} {src dst : V} {path : List V}
    (hPath : IsSimplePathBetween G src dst path) : src ∈ path := by
  have hPos := isSimplePath_length_pos hPath.1
  rw [← isSimplePath_head_getElem hPath hPos]
  exact List.getElem_mem hPos

lemma isSimplePathBetween_mem_dst {G : SimpleGraph V} {src dst : V} {path : List V}
    (hPath : IsSimplePathBetween G src dst path) : dst ∈ path := by
  have hPos := isSimplePath_length_pos hPath.1
  rw [← isSimplePath_end_getElem hPath hPos]
  exact List.getElem_mem (by omega)

lemma isSimplePathBetween_length_ge_pair {G : SimpleGraph V} {src dst : V} {path : List V}
    (hPath : IsSimplePathBetween G src dst path) (hNe : src ≠ dst) :
    2 ≤ path.length := by
  have hPos := isSimplePath_length_pos hPath.1
  by_contra hLt
  have hEq : path.length = 1 := by omega
  have hA : path[0] = src := isSimplePath_head_getElem hPath hPos
  have hB : path[path.length - 1] = dst := isSimplePath_end_getElem hPath hPos
  simp only [hEq, Nat.sub_self] at hB
  exact hNe (hA.symm.trans hB)

lemma isSimplePath_reverse {G : SimpleGraph V} {path : List V} (hPath : IsSimplePath G path) :
    IsSimplePath G path.reverse := by
  refine ⟨by simp [hPath.1], List.nodup_reverse.mpr hPath.2.1, ?_⟩
  intro idx hIdx
  rw [List.length_reverse] at hIdx
  rw [List.getElem_reverse, List.getElem_reverse]
  have hSub : path.length - 1 - (idx + 1) + 1 = path.length - 1 - idx := by omega
  have hBound : path.length - 1 - (idx + 1) + 1 < path.length := by omega
  have hAdj := hPath.2.2 (path.length - 1 - (idx + 1)) hBound
  have hEqIdx : path[path.length - 1 - (idx + 1) + 1] = path[path.length - 1 - idx] := by
    congr 1
  rw [hEqIdx] at hAdj
  exact SimpleGraph.Adj.symm hAdj

lemma isSimplePathBetween_reverse {G : SimpleGraph V} {src dst : V} {path : List V}
    (hPath : IsSimplePathBetween G src dst path) :
    IsSimplePathBetween G dst src path.reverse := by
  refine ⟨isSimplePath_reverse hPath.1, ?_, ?_⟩
  · rw [List.head?_reverse]
    exact hPath.2.2
  · rw [List.getLast?_reverse]
    exact hPath.2.1

lemma isThroughPath_reverse {G : SimpleGraph V} {comp : Finset V} {src dst : V} {path : List V}
    (hPath : IsThroughPath G comp src dst path) :
    IsThroughPath G comp dst src path.reverse := by
  refine ⟨isSimplePathBetween_reverse hPath.1, hPath.2.1.symm, by simpa using hPath.2.2.1, ?_⟩
  intro idx hLo hHi
  rw [List.length_reverse] at hHi
  rw [List.getElem_reverse]
  exact hPath.2.2.2 (path.length - 1 - idx) (by omega) (by omega)

lemma isSimplePath_cons {G : SimpleGraph V} {vert headVert : V} {tailPath : List V}
    (hTail : IsSimplePath G tailPath) (hHead : tailPath.head? = some headVert)
    (hAdj : G.Adj vert headVert) (hNotMem : vert ∉ tailPath) :
    IsSimplePath G (vert :: tailPath) := by
  refine ⟨by simp, List.nodup_cons.mpr ⟨hNotMem, hTail.2.1⟩, ?_⟩
  intro idx hIdx
  cases idx with
  | zero =>
    have hPos := isSimplePath_length_pos hTail
    have hGet : tailPath[0] = headVert := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hPos] at hHead
      exact Option.some.inj hHead
    simpa [hGet] using hAdj
  | succ subIdx =>
    simpa using hTail.2.2 subIdx (by simpa using hIdx)

lemma isSimplePathBetween_cons {G : SimpleGraph V} {vert headVert dst : V} {tailPath : List V}
    (hTail : IsSimplePathBetween G headVert dst tailPath)
    (hAdj : G.Adj vert headVert) (hNotMem : vert ∉ tailPath) :
    IsSimplePathBetween G vert dst (vert :: tailPath) := by
  refine ⟨isSimplePath_cons hTail.1 hTail.2.1 hAdj hNotMem, rfl, ?_⟩
  cases tailPath with
  | nil => exact absurd rfl hTail.1.1
  | cons hd tl => simpa using hTail.2.2

lemma isSimplePath_take {G : SimpleGraph V} {path : List V} (hPath : IsSimplePath G path)
    {count : ℕ} (hPos : 0 < count) :
    IsSimplePath G (path.take count) := by
  have hLenPos := isSimplePath_length_pos hPath
  refine ⟨?_, hPath.2.1.sublist (List.take_sublist _ _), ?_⟩
  · intro hNil
    have hEq := congrArg List.length hNil
    rw [List.length_take, List.length_nil] at hEq
    omega
  · intro idx hIdx
    rw [List.length_take] at hIdx
    rw [List.getElem_take, List.getElem_take]
    exact hPath.2.2 idx (by omega)

lemma isSimplePath_drop {G : SimpleGraph V} {path : List V} (hPath : IsSimplePath G path)
    {shift : ℕ} (hLt : shift < path.length) :
    IsSimplePath G (path.drop shift) := by
  refine ⟨?_, hPath.2.1.sublist (List.drop_sublist _ _), ?_⟩
  · intro hNil
    have := congrArg List.length hNil
    simp at this
    omega
  · intro idx hIdx
    rw [List.length_drop] at hIdx
    rw [List.getElem_drop, List.getElem_drop]
    have hEq : shift + (idx + 1) = (shift + idx) + 1 := by omega
    simpa [hEq] using hPath.2.2 (shift + idx) (by omega)

/-- Subpath of `path` from index `lo` to index `hi` (inclusive, assuming `lo ≤ hi < path.length`). -/
def subpath (path : List V) (lo hi : ℕ) : List V :=
  (path.drop lo).take (hi - lo + 1)

lemma subpath_length {path : List V} {lo hi : ℕ} (hLe : lo ≤ hi) (hHi : hi < path.length) :
    (subpath path lo hi).length = hi - lo + 1 := by
  unfold subpath
  rw [List.length_take, List.length_drop]
  omega

lemma subpath_getElem {path : List V} {lo hi idx : ℕ}
    (hIdx : idx < (subpath path lo hi).length) :
    (subpath path lo hi)[idx] = path[lo + idx]'(by
      unfold subpath at hIdx
      rw [List.length_take, List.length_drop] at hIdx
      omega) := by
  simp [subpath]

lemma subpath_mem {path : List V} {lo hi : ℕ} {v : V} (hv : v ∈ subpath path lo hi) :
    v ∈ path :=
  List.mem_of_mem_drop (List.mem_of_mem_take hv)

lemma isSimplePathBetween_subpath {G : SimpleGraph V} {path : List V}
    (hPath : IsSimplePath G path) {lo hi : ℕ} (hLe : lo ≤ hi) (hHi : hi < path.length) :
    IsSimplePathBetween G path[lo] path[hi] (subpath path lo hi) := by
  have hSub : IsSimplePath G (subpath path lo hi) :=
    isSimplePath_take (isSimplePath_drop hPath (by omega)) (by omega)
  have hLen := subpath_length hLe hHi
  refine ⟨hSub, ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), subpath_getElem]
    simp
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), subpath_getElem]
    have hEq : lo + ((subpath path lo hi).length - 1) = hi := by omega
    simp [hEq]

/-- Concatenate two simple paths `leftPath` (from `src` to `join`) and `rightPath` (from `join`
to `dst`) whose vertex sets intersect only at `join`. -/
lemma isSimplePathBetween_append_tail {G : SimpleGraph V} {src join dst : V}
    {leftPath rightPath : List V}
    (hLeft : IsSimplePathBetween G src join leftPath)
    (hRight : IsSimplePathBetween G join dst rightPath)
    (hMeet : ∀ v, v ∈ leftPath → v ∈ rightPath → v = join) :
    IsSimplePathBetween G src dst (leftPath ++ rightPath.tail) := by
  have hLPos := isSimplePath_length_pos hLeft.1
  have hRPos := isSimplePath_length_pos hRight.1
  have hRCons : rightPath = join :: rightPath.tail := by
    cases rightPath with
    | nil => exact absurd rfl hRight.1.1
    | cons hd tl =>
      have hEq : hd = join := Option.some.inj hRight.2.1
      subst hEq
      rfl
  have hTailNodup : rightPath.tail.Nodup := by
    have hNd := hRight.1.2.1
    rw [hRCons, List.nodup_cons] at hNd
    exact hNd.2
  have hJoinNotTail : join ∉ rightPath.tail := by
    have hNd := hRight.1.2.1
    rw [hRCons, List.nodup_cons] at hNd
    exact hNd.1
  have hDisj : ∀ v ∈ leftPath, v ∉ rightPath.tail := by
    intro v hvL hvR
    have hvAll : v ∈ rightPath := by rw [hRCons]; exact List.mem_cons_of_mem _ hvR
    have hvEq : v = join := hMeet v hvL hvAll
    exact hJoinNotTail (hvEq ▸ hvR)
  have hNodup : (leftPath ++ rightPath.tail).Nodup :=
    List.nodup_append.mpr ⟨hLeft.1.2.1, hTailNodup,
      fun a ha b hb hEq => hDisj a ha (hEq ▸ hb)⟩
  have hNeNil : leftPath ++ rightPath.tail ≠ [] := by
    simp [hLeft.1.1]
  have hAdj : ∀ (idx : ℕ) (hIdx : idx + 1 < (leftPath ++ rightPath.tail).length),
      G.Adj (leftPath ++ rightPath.tail)[idx] (leftPath ++ rightPath.tail)[idx + 1] := by
    intro idx hIdx
    rw [List.length_append] at hIdx
    by_cases hInL : idx + 1 < leftPath.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hInL]
      exact hLeft.1.2.2 idx hInL
    · by_cases hBridge : idx + 1 = leftPath.length
      · have hLeftEnd : leftPath[idx] = join := by
          have hEq : idx = leftPath.length - 1 := by omega
          subst hEq
          exact isSimplePath_end_getElem hLeft hLPos
        have hRLenGt : 1 < rightPath.length := by
          have : rightPath.length = rightPath.tail.length + 1 := by rw [hRCons]; simp
          omega
        have hRightTailHead : rightPath.tail[0]'(by omega) = rightPath[1]'hRLenGt := by
          rw [List.getElem_tail]
        rw [List.getElem_append_left (by omega),
          List.getElem_append_right (by omega)]
        simp only [hBridge, Nat.sub_self, hLeftEnd, hRightTailHead]
        have hRHead : rightPath[0]'hRPos = join := isSimplePath_head_getElem hRight hRPos
        have hEdgeRev := hRight.1.2.2 0 hRLenGt
        rwa [hRHead] at hEdgeRev
      · have hGe : leftPath.length ≤ idx := by omega
        rw [List.getElem_append_right hGe, List.getElem_append_right (by omega)]
        rw [List.getElem_tail, List.getElem_tail]
        have hEqA : idx + 1 - leftPath.length + 1 = (idx - leftPath.length + 1) + 1 := by omega
        have hBound : (idx - leftPath.length + 1) + 1 < rightPath.length := by
          rw [hRCons] at hIdx ⊢; simp at hIdx ⊢; omega
        simpa [hEqA] using hRight.1.2.2 (idx - leftPath.length + 1) hBound
  refine ⟨⟨hNeNil, hNodup, hAdj⟩, ?_, ?_⟩
  · rw [List.head?_append_of_ne_nil _ hLeft.1.1]
    exact hLeft.2.1
  · cases hTailBranch : rightPath.tail with
    | nil =>
      rw [List.append_nil]
      have hJoinDst : join = dst := by
        have hEnd := hRight.2.2
        rw [hRCons, hTailBranch] at hEnd
        exact Option.some.inj hEnd
      simpa [hJoinDst] using hLeft.2.2
    | cons hd tl =>
      rw [List.getLast?_append_of_ne_nil _ (by simp)]
      have hEnd := hRight.2.2
      rw [hRCons, hTailBranch] at hEnd
      simpa using hEnd

/-- Given a list of adjacent vertices from `src` to `dst` (possibly with repeated vertices),
extract a simple path from `src` to `dst` using only vertices from the original list. -/
lemma exists_simplePath_of_walk {G : SimpleGraph V} {src dst : V} :
    ∀ (walk : List V), walk ≠ [] → walk.head? = some src → walk.getLast? = some dst →
      (∀ (idx : ℕ) (hIdx : idx + 1 < walk.length), G.Adj walk[idx] walk[idx + 1]) →
      ∃ path : List V, IsSimplePathBetween G src dst path ∧ ∀ v ∈ path, v ∈ walk := by
  have hAux : ∀ (len : ℕ) (walk : List V), walk.length = len →
      walk ≠ [] → walk.head? = some src → walk.getLast? = some dst →
      (∀ (idx : ℕ) (hIdx : idx + 1 < walk.length), G.Adj walk[idx] walk[idx + 1]) →
      ∃ path : List V, IsSimplePathBetween G src dst path ∧ ∀ v ∈ path, v ∈ walk := by
    intro len
    induction len using Nat.strong_induction_on with
    | h len ih =>
      intro walk hLen hNe hHead hEnd hAdj
      by_cases hNd : walk.Nodup
      · exact ⟨walk, ⟨⟨hNe, hNd, hAdj⟩, hHead, hEnd⟩, fun _ hv => hv⟩
      · rw [List.nodup_iff_injective_getElem] at hNd
        simp only [Function.Injective, not_forall] at hNd
        rcases hNd with ⟨idxA, idxB, hEqVal, hNeIdx⟩
        have hOrder : idxA.val < idxB.val ∨ idxB.val < idxA.val := by
          have : idxA.val ≠ idxB.val := fun h => hNeIdx (Fin.ext h)
          omega
        obtain ⟨lo, hi, hLoHi, hHiLt, hSame⟩ :
            ∃ lo hi : ℕ, ∃ (hLoHi : lo < hi) (hHiLt : hi < walk.length),
              walk[lo]'(by omega) = walk[hi]'hHiLt := by
          rcases hOrder with hLt | hGt
          · exact ⟨idxA.val, idxB.val, hLt, idxB.isLt, hEqVal⟩
          · exact ⟨idxB.val, idxA.val, hGt, idxA.isLt, hEqVal.symm⟩
        let shortcut := walk.take lo ++ walk.drop hi
        have hShortLen : shortcut.length = lo + (walk.length - hi) := by
          simp [shortcut, List.length_take, List.length_drop]
          omega
        have hShortLt : shortcut.length < len := by omega
        have hShortNe : shortcut ≠ [] := by
          intro hNil
          have hLenNil := congrArg List.length hNil
          rw [hShortLen] at hLenNil
          simp at hLenNil
          omega
        have hShortHead : shortcut.head? = some src := by
          by_cases hLoEmpty : lo = 0
          · subst hLoEmpty
            have hWalkHead : walk[0]'(by omega) = src := by
              rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hHead
              exact Option.some.inj hHead
            simp only [shortcut, List.take_zero, List.nil_append]
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega),
              List.getElem_drop]
            simp [← hSame, hWalkHead]
          · have hTkNe : walk.take lo ≠ [] := by
              intro hNil
              have hLenNil := congrArg List.length hNil
              rw [List.length_take, List.length_nil] at hLenNil
              omega
            rw [List.head?_append_of_ne_nil _ hTkNe, List.head?_eq_getElem?,
              List.getElem?_eq_getElem (by simp [List.length_take]; omega), List.getElem_take]
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hHead
            exact hHead
        have hShortEnd : shortcut.getLast? = some dst := by
          have hDrNe : walk.drop hi ≠ [] := by
            intro hNil
            have hLenNil := congrArg List.length hNil
            rw [List.length_drop, List.length_nil] at hLenNil
            omega
          rw [List.getLast?_append_of_ne_nil _ hDrNe, List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (by simp [List.length_drop]; omega), List.getElem_drop]
          have hEqIdx : hi + ((walk.drop hi).length - 1) = walk.length - 1 := by
            simp [List.length_drop]; omega
          simp only [hEqIdx]
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hEnd
          exact hEnd
        have hShortAdj : ∀ (idx : ℕ) (hIdx : idx + 1 < shortcut.length),
            G.Adj shortcut[idx] shortcut[idx + 1] := by
          intro idx hIdx
          have hTkLen : (walk.take lo).length = lo := by simp [List.length_take]; omega
          by_cases hLtA : idx + 1 < lo
          · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
              List.getElem_take, List.getElem_take]
            exact hAdj idx (by omega)
          · by_cases hBridge : idx + 1 = lo
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
                List.getElem_take, List.getElem_drop]
              have hEmptyShift : idx + 1 - (walk.take lo).length = 0 := by omega
              simp only [hEmptyShift, Nat.add_zero, ← hSame]
              simpa [hBridge] using hAdj idx (by omega)
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                List.getElem_drop, List.getElem_drop]
              have hEdgeWalk := hAdj (hi + (idx - (walk.take lo).length)) (by omega)
              have hEqB : hi + (idx + 1 - (walk.take lo).length) =
                  hi + (idx - (walk.take lo).length) + 1 := by omega
              simpa only [hEqB] using hEdgeWalk
        obtain ⟨path, hPath, hSub⟩ := ih shortcut.length hShortLt shortcut rfl
          hShortNe hShortHead hShortEnd hShortAdj
        refine ⟨path, hPath, fun v hv => ?_⟩
        have hvS := hSub v hv
        rw [List.mem_append] at hvS
        rcases hvS with hvTk | hvDr
        · exact List.mem_of_mem_take hvTk
        · exact List.mem_of_mem_drop hvDr
  intro walk
  exact hAux walk.length walk rfl

/-- Concatenate two simple paths `leftPath` (from `src` to `join`) and `rightPath` (from `join`
to `dst`) in `G` and shortcut repeats to obtain a simple `(src, dst)`-path using a subset of
their vertices. -/
lemma exists_simplePath_trans {G : SimpleGraph V} {src join dst : V}
    {leftPath rightPath : List V}
    (hLeft : IsSimplePathBetween G src join leftPath)
    (hRight : IsSimplePathBetween G join dst rightPath) :
    ∃ path : List V, IsSimplePathBetween G src dst path ∧
      ∀ v ∈ path, v ∈ leftPath ∨ v ∈ rightPath := by
  have hLPos := isSimplePath_length_pos hLeft.1
  have hRPos := isSimplePath_length_pos hRight.1
  have hRCons : rightPath = join :: rightPath.tail := by
    cases rightPath with
    | nil => exact absurd rfl hRight.1.1
    | cons hd tl =>
      have hEq : hd = join := Option.some.inj hRight.2.1
      subst hEq; rfl
  let walk := leftPath ++ rightPath.tail
  have hWalkNe : walk ≠ [] := by simp [walk, hLeft.1.1]
  have hWalkHead : walk.head? = some src := by
    simp only [walk]
    rw [List.head?_append_of_ne_nil _ hLeft.1.1]
    exact hLeft.2.1
  have hWalkEnd : walk.getLast? = some dst := by
    simp only [walk]
    cases hTailBranch : rightPath.tail with
    | nil =>
      rw [List.append_nil]
      have hJoinDst : join = dst := by
        have hEnd := hRight.2.2
        rw [hRCons, hTailBranch] at hEnd
        exact Option.some.inj hEnd
      simpa [hJoinDst] using hLeft.2.2
    | cons hd tl =>
      rw [List.getLast?_append_of_ne_nil _ (by simp)]
      have hEnd := hRight.2.2
      rw [hRCons, hTailBranch] at hEnd
      simpa using hEnd
  have hWalkAdj : ∀ (idx : ℕ) (hIdx : idx + 1 < walk.length), G.Adj walk[idx] walk[idx + 1] := by
    intro idx hIdx
    simp only [walk, List.length_append] at hIdx ⊢
    by_cases hInL : idx + 1 < leftPath.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hInL]
      exact hLeft.1.2.2 idx hInL
    · by_cases hBridge : idx + 1 = leftPath.length
      · have hLeftEnd : leftPath[idx] = join := by
          have hEq : idx = leftPath.length - 1 := by omega
          subst hEq
          exact isSimplePath_end_getElem hLeft hLPos
        have hRLenGt : 1 < rightPath.length := by
          have : rightPath.length = rightPath.tail.length + 1 := by rw [hRCons]; simp
          omega
        have hRightTailHead : rightPath.tail[0]'(by omega) = rightPath[1]'hRLenGt := by
          rw [List.getElem_tail]
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp only [hBridge, Nat.sub_self, hLeftEnd, hRightTailHead]
        have hRHead : rightPath[0]'hRPos = join := isSimplePath_head_getElem hRight hRPos
        have hEdgeRev := hRight.1.2.2 0 hRLenGt
        rwa [hRHead] at hEdgeRev
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        rw [List.getElem_tail, List.getElem_tail]
        have hEqA : idx + 1 - leftPath.length + 1 = (idx - leftPath.length + 1) + 1 := by omega
        have hBound : (idx - leftPath.length + 1) + 1 < rightPath.length := by
          rw [hRCons] at hIdx ⊢; simp at hIdx ⊢; omega
        simpa [hEqA] using hRight.1.2.2 (idx - leftPath.length + 1) hBound
  obtain ⟨path, hPath, hSub⟩ :=
    exists_simplePath_of_walk walk hWalkNe hWalkHead hWalkEnd hWalkAdj
  refine ⟨path, hPath, fun v hv => ?_⟩
  have hvW := hSub v hv
  simp only [walk, List.mem_append] at hvW
  rcases hvW with hvL | hvR
  · exact Or.inl hvL
  · exact Or.inr (by rw [hRCons]; exact List.mem_cons_of_mem _ hvR)

/-- Rotation of a simple cycle is a simple cycle. -/
lemma isSimpleCycle_rotate {G : SimpleGraph V} {cyc : List V} (hCyc : IsSimpleCycle G cyc)
    (shift : ℕ) :
    IsSimpleCycle G (cyc.rotate shift) := by
  have hCycGe := hCyc.1
  have hLenPos : 0 < cyc.length := by omega
  refine ⟨by simpa using hCyc.1, List.nodup_rotate.mpr hCyc.2.1, ?_⟩
  intro idx
  have hLenEq : (cyc.rotate shift).length = cyc.length := List.length_rotate cyc shift
  have hGetA : (cyc.rotate shift)[idx.val] = cyc[(idx.val + shift) % cyc.length]'(
      Nat.mod_lt _ hLenPos) := List.getElem_rotate cyc shift idx.val idx.isLt
  have hGetB : (cyc.rotate shift)[(idx.val + 1) % (cyc.rotate shift).length]'(
      Nat.mod_lt _ (by omega)) =
      cyc[((idx.val + 1) % cyc.length + shift) % cyc.length]'(Nat.mod_lt _ hLenPos) := by
    have hR := List.getElem_rotate cyc shift ((idx.val + 1) % (cyc.rotate shift).length)
      (Nat.mod_lt _ (by omega))
    rw [hR]
    congr 1
    simp [hLenEq]
  rw [hGetA, hGetB]
  have hMod : ((idx.val + 1) % cyc.length + shift) % cyc.length =
      ((idx.val + shift) % cyc.length + 1) % cyc.length := by
    conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    omega
  have hAdj := hCyc.2.2 ⟨(idx.val + shift) % cyc.length, Nat.mod_lt _ hLenPos⟩
  simpa only [hMod] using hAdj

/-- Reversal of a simple cycle is a simple cycle. -/
lemma isSimpleCycle_reverse {G : SimpleGraph V} {cyc : List V} (hCyc : IsSimpleCycle G cyc) :
    IsSimpleCycle G cyc.reverse := by
  have hCycGe := hCyc.1
  have hLenPos : 0 < cyc.length := by omega
  refine ⟨by simpa using hCyc.1, List.nodup_reverse.mpr hCyc.2.1, ?_⟩
  intro idx
  have hLenEq : cyc.reverse.length = cyc.length := List.length_reverse
  have hIdxLt : idx.val < cyc.length := by simpa [hLenEq] using idx.isLt
  rw [List.getElem_reverse, List.getElem_reverse]
  by_cases hWrap : idx.val + 1 < cyc.length
  · have hMod : (idx.val + 1) % cyc.reverse.length = idx.val + 1 := by
      simp [hLenEq, Nat.mod_eq_of_lt hWrap]
    simp only [hMod]
    have hAdj := hCyc.2.2 ⟨cyc.length - 1 - (idx.val + 1), by omega⟩
    have hSucc : (cyc.length - 1 - (idx.val + 1) + 1) % cyc.length = cyc.length - 1 - idx.val := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hEqA : cyc[(cyc.length - 1 - (idx.val + 1) + 1) % cyc.length]'(Nat.mod_lt _ hLenPos) =
        cyc[cyc.length - 1 - idx.val]'(by omega) := by congr 1
    rw [hEqA] at hAdj
    exact SimpleGraph.Adj.symm hAdj
  · have hAtEnd : idx.val = cyc.length - 1 := by omega
    have hMod : (idx.val + 1) % cyc.reverse.length = 0 := by
      simp [hLenEq, hAtEnd, Nat.sub_add_cancel hLenPos, Nat.mod_self]
    have hAdj := hCyc.2.2 ⟨cyc.length - 1, by omega⟩
    have hWrapEnd : (cyc.length - 1 + 1) % cyc.length = 0 := by
      rw [Nat.sub_add_cancel hLenPos, Nat.mod_self]
    have hEqB : cyc[(cyc.length - 1 + 1) % cyc.length]'(Nat.mod_lt _ hLenPos) =
        cyc[0]'(by omega) := by congr 1
    rw [hEqB] at hAdj
    have hEqGoalA : cyc.length - 1 - idx.val = 0 := by omega
    have hEqGoalB : cyc.length - 1 - (idx.val + 1) % cyc.reverse.length = cyc.length - 1 := by
      rw [hMod]; omega
    simp only [hEqGoalA, hEqGoalB]
    exact SimpleGraph.Adj.symm hAdj

/-- A simple cycle viewed as a linear path from `cyc[0]` to `cyc[cyc.length - 1]`. -/
lemma isSimpleCycle_to_path {G : SimpleGraph V} {cyc : List V} (hCyc : IsSimpleCycle G cyc) :
    IsSimplePath G cyc := by
  have hCycGe := hCyc.1
  have hLenPos : 0 < cyc.length := by omega
  refine ⟨List.ne_nil_of_length_pos hLenPos, hCyc.2.1, ?_⟩
  intro idx hIdx
  have hAdj := hCyc.2.2 ⟨idx, by omega⟩
  have hMod : (idx + 1) % cyc.length = idx + 1 := Nat.mod_eq_of_lt hIdx
  simpa [hMod] using hAdj

/-- Closing a simple path of length at least 3 whose endpoints are adjacent produces a cycle. -/
lemma isSimpleCycle_of_path_adj {G : SimpleGraph V} {src dst : V} {path : List V}
    (hPath : IsSimplePathBetween G src dst path) (hLen : 3 ≤ path.length) (hAdj : G.Adj dst src) :
    IsSimpleCycle G path := by
  refine ⟨hLen, hPath.1.2.1, ?_⟩
  intro idx
  by_cases hLt : idx.val + 1 < path.length
  · have hMod : (idx.val + 1) % path.length = idx.val + 1 := Nat.mod_eq_of_lt hLt
    simpa [hMod] using hPath.1.2.2 idx.val hLt
  · have hAtEnd : idx.val = path.length - 1 := by omega
    have hMod : (idx.val + 1) % path.length = 0 := by
      rw [hAtEnd, Nat.sub_add_cancel (by omega), Nat.mod_self]
    simp only [hMod]
    have hStart : path[0]'(by omega) = src := isSimplePath_head_getElem hPath (by omega)
    have hStop : path[idx.val] = dst := by
      simpa [hAtEnd] using isSimplePath_end_getElem hPath (by omega)
    rw [hStart, hStop]
    exact hAdj

/-- Clockwise arc of `cyc` from index `posA` to index `posB` (inclusive). -/
def cycleArc (cyc : List V) (posA posB : ℕ) : List V :=
  (cyc.rotate posA).take (cycleDist cyc.length posA posB + 1)

lemma cycleArc_length {cyc : List V} {posA posB : ℕ}
    (hA : posA < cyc.length) (hB : posB < cyc.length) :
    (cycleArc cyc posA posB).length = cycleDist cyc.length posA posB + 1 := by
  unfold cycleArc cycleDist
  rw [List.length_take, List.length_rotate]
  split_ifs <;> omega

lemma cycleArc_getElem {cyc : List V} {posA posB idx : ℕ}
    (_hA : posA < cyc.length) (_hB : posB < cyc.length)
    (hIdx : idx < (cycleArc cyc posA posB).length) :
    (cycleArc cyc posA posB)[idx] = cyc[(idx + posA) % cyc.length]'(Nat.mod_lt _ (by omega)) := by
  simp [cycleArc, List.getElem_rotate]

lemma cycleArc_mem {cyc : List V} {posA posB : ℕ} {v : V}
    (hv : v ∈ cycleArc cyc posA posB) : v ∈ cyc := by
  unfold cycleArc at hv
  exact (List.mem_rotate).mp (List.mem_of_mem_take hv)

lemma isSimplePathBetween_cycleArc {G : SimpleGraph V} {cyc : List V}
    (hCyc : IsSimpleCycle G cyc) {posA posB : ℕ}
    (hA : posA < cyc.length) (hB : posB < cyc.length) :
    IsSimplePathBetween G cyc[posA] cyc[posB] (cycleArc cyc posA posB) := by
  have hRot : IsSimpleCycle G (cyc.rotate posA) := isSimpleCycle_rotate hCyc posA
  have hPath : IsSimplePath G (cycleArc cyc posA posB) :=
    isSimplePath_take (isSimpleCycle_to_path hRot) (by omega)
  have hLen := cycleArc_length hA hB
  refine ⟨hPath, ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega),
      cycleArc_getElem hA hB]
    simp [Nat.mod_eq_of_lt hA]
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
      cycleArc_getElem hA hB]
    have hMod : ((cycleArc cyc posA posB).length - 1 + posA) % cyc.length = posB := by
      rw [hLen]
      unfold cycleDist
      split_ifs with hLe
      · have hEq : posB - posA + 1 - 1 + posA = posB := by omega
        rw [hEq, Nat.mod_eq_of_lt hB]
      · have hEq : cyc.length - posA + posB + 1 - 1 + posA = cyc.length + posB := by omega
        rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt hB]
    simp [hMod]

/-- Replacing the clockwise arc `cycleArc cyc posA posB` by an externally-disjoint simple path
`detour` from `cyc[posA]` to `cyc[posB]` (with at least one internal vertex, i.e.,
`3 ≤ detour.length`) yields a simple cycle of length
`(detour.length - 1) + cycleDist cyc.length posB posA`. -/
lemma exists_cycle_replace_arc {G : SimpleGraph V} {cyc : List V} (hCyc : IsSimpleCycle G cyc)
    {posA posB : ℕ} (hA : posA < cyc.length) (hB : posB < cyc.length) (hNe : posA ≠ posB)
    {detour : List V} (hDetour : IsSimplePathBetween G cyc[posA] cyc[posB] detour)
    (hDetLen : 3 ≤ detour.length)
    (hDisj : ∀ (idx : ℕ) (_ : 0 < idx) (hHi : idx + 1 < detour.length), detour[idx] ∉ cyc) :
    ∃ cycAlt : List V, IsSimpleCycle G cycAlt ∧
      cycAlt.length = (detour.length - 1) + cycleDist cyc.length posB posA := by
  have hBack := isSimplePathBetween_cycleArc hCyc hB hA
  have hBackLen := cycleArc_length hB hA
  have hDistBA : 1 ≤ cycleDist cyc.length posB posA := cycleDist_pos hB hA hNe.symm
  let backArc := cycleArc cyc posB posA
  have hBackArcLen : backArc.length = cycleDist cyc.length posB posA + 1 := hBackLen
  let combined := detour ++ backArc.tail.dropLast
  have hBackCons : backArc = cyc[posB] :: backArc.tail := by
    cases hEqB : backArc with
    | nil => have := hBack.1.1; simp [backArc] at hEqB; exact absurd hEqB this
    | cons hd tl =>
      have hHd : hd = cyc[posB] := Option.some.inj (by simpa [backArc, hEqB] using hBack.2.1)
      subst hHd; rfl
  have hTailPos : 0 < backArc.tail.length := by
    have : backArc.length = backArc.tail.length + 1 := by rw [hBackCons]; simp
    omega
  have hDropLen : backArc.tail.dropLast.length = cycleDist cyc.length posB posA - 1 := by
    rw [List.length_dropLast]
    have : backArc.length = backArc.tail.length + 1 := by rw [hBackCons]; simp
    omega
  have hCombLen : combined.length = (detour.length - 1) + cycleDist cyc.length posB posA := by
    simp only [combined, List.length_append, hDropLen]
    omega
  have hDetHead : detour[0]'(by omega) = cyc[posA] := isSimplePath_head_getElem hDetour (by omega)
  have hDetEnd : detour[detour.length - 1]'(by omega) = cyc[posB] :=
    isSimplePath_end_getElem hDetour (by omega)
  have hBackGet : ∀ (k : ℕ) (hk : k < backArc.tail.dropLast.length),
      backArc.tail.dropLast[k] = backArc[k + 1]'(by omega) := by
    intro k hk
    rw [List.getElem_dropLast, List.getElem_tail]
  have hBackEnd : backArc[backArc.length - 1]'(by omega) = cyc[posA] :=
    isSimplePath_end_getElem hBack (by omega)
  have hCombNodup : combined.Nodup := by
    refine List.nodup_append.mpr ⟨hDetour.1.2.1, ?_, ?_⟩
    · have hNd : backArc.Nodup := hBack.1.2.1
      rw [hBackCons, List.nodup_cons] at hNd
      exact hNd.2.sublist (List.dropLast_sublist _)
    · intro vA hvDet vB hvDrop hEqAB
      subst hEqAB
      obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hvDrop
      rw [hBackGet k hk] at hvk
      have hvCyc : vA ∈ cyc := hvk ▸ cycleArc_mem (List.getElem_mem _)
      obtain ⟨j, hj, hvj⟩ := List.getElem_of_mem hvDet
      by_cases hjInit : j = 0
      · subst hjInit
        rw [hDetHead] at hvj
        have hEndIdx : k + 1 = backArc.length - 1 := by
          have hEq : backArc[k + 1]'(by omega) = backArc[backArc.length - 1]'(by omega) := by
            rw [hvk, ← hvj, hBackEnd]
          exact (List.Nodup.getElem_inj_iff hBack.1.2.1).mp hEq
        omega
      · by_cases hjEnd : j = detour.length - 1
        · subst hjEnd
          rw [hDetEnd] at hvj
          have hStartIdx : k + 1 = 0 := by
            have hEq : backArc[k + 1]'(by omega) = backArc[0]'(by omega) := by
              rw [hvk, ← hvj, isSimplePath_head_getElem hBack (by omega)]
            exact (List.Nodup.getElem_inj_iff hBack.1.2.1).mp hEq
          omega
        · exact hDisj j (by omega) (by omega) (hvj ▸ hvCyc)
  have hCombPath : IsSimplePathBetween G cyc[posA]
      (if hEmpty : backArc.tail.dropLast.length = 0 then cyc[posB]
       else backArc[backArc.length - 2]'(by omega)) combined := by
    have hAdjAll : ∀ (idx : ℕ) (hIdx : idx + 1 < combined.length),
        G.Adj combined[idx] combined[idx + 1] := by
      intro idx hIdx
      by_cases hInDet : idx + 1 < detour.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hInDet]
        exact hDetour.1.2.2 idx hInDet
      · by_cases hBridge : idx + 1 = detour.length
        · have hDropPos : 0 < backArc.tail.dropLast.length := by
            simp only [combined, List.length_append] at hIdx; omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hLeftEq : detour[idx]'(by omega) = backArc[0]'(by omega) := by
            have hEqIdx : idx = detour.length - 1 := by omega
            simp only [hEqIdx, hDetEnd]
            exact (isSimplePath_head_getElem hBack (by omega)).symm
          have hRightEq : backArc.tail.dropLast[idx + 1 - detour.length]'(by omega) =
              backArc[1]'(by omega) := by
            simp only [hBridge, Nat.sub_self]
            exact hBackGet 0 hDropPos
          rw [hLeftEq, hRightEq]
          exact hBack.1.2.2 0 (by omega)
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
            hBackGet (idx - detour.length) (by omega),
            hBackGet (idx + 1 - detour.length) (by omega)]
          have hEqB : idx + 1 - detour.length + 1 = (idx - detour.length + 1) + 1 := by omega
          simpa [hEqB] using hBack.1.2.2 (idx - detour.length + 1) (by omega)
    refine ⟨⟨by intro hNil; have hLenNil := congrArg List.length hNil; rw [hCombLen] at hLenNil; simp at hLenNil; omega,
      hCombNodup, hAdjAll⟩, ?_, ?_⟩
    · rw [List.head?_append_of_ne_nil _ hDetour.1.1]
      exact hDetour.2.1
    · split_ifs with hEmpty
      · have hNil : backArc.tail.dropLast = [] := List.eq_nil_of_length_eq_zero hEmpty
        simpa [combined, hNil] using hDetour.2.2
      · rw [List.getLast?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by omega)),
          List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
          hBackGet (backArc.tail.dropLast.length - 1) (by omega)]
        congr 2
        omega
  have hCloseAdj : G.Adj
      (if hEmpty : backArc.tail.dropLast.length = 0 then cyc[posB]
       else backArc[backArc.length - 2]'(by omega)) cyc[posA] := by
    split_ifs with hEmpty
    · have hDistEq : cycleDist cyc.length posB posA = 1 := by omega
      have hBackHead : backArc[0]'(by omega) = cyc[posB] :=
        isSimplePath_head_getElem hBack (by omega)
      have hBackSucc : backArc[1]'(by omega) = cyc[posA] := by
        simpa [hBackArcLen, hDistEq] using hBackEnd
      rw [← hBackHead, ← hBackSucc]
      exact hBack.1.2.2 0 (by omega)
    · have hAdj : G.Adj (backArc[backArc.length - 2]'(by omega))
          (backArc[(backArc.length - 2) + 1]'(by omega)) :=
        hBack.1.2.2 (backArc.length - 2) (by omega)
      have hEq : backArc.length - 2 + 1 = backArc.length - 1 := by omega
      simpa [hEq, hBackEnd] using hAdj
  exact ⟨combined, isSimpleCycle_of_path_adj hCombPath (by omega) hCloseAdj, hCombLen⟩

end PathsAndCycles

section ConnectivityAndLongestCycles

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma pathInSubgraph_length_le_card {G : SimpleGraph V} {sub : Finset V} {path : List V}
    (hPath : PathInSubgraph G sub path) : path.length ≤ sub.card := by
  have hSub : path.toFinset ⊆ sub := by
    intro v hv
    exact hPath.2 v (List.mem_toFinset.mp hv)
  calc
    path.length = path.toFinset.card := (List.toFinset_card_of_nodup hPath.1.2.1).symm
    _ ≤ sub.card := Finset.card_le_card hSub

/-- Maximum number of vertices on a simple path contained in `sub` (i.e., `p(H)`). -/
noncomputable def maxPathVertices (G : SimpleGraph V) (sub : Finset V) : ℕ :=
  letI := Classical.decPred (fun len : ℕ => ∃ path, PathInSubgraph G sub path ∧ path.length = len)
  ((Finset.range (sub.card + 1)).filter
    (fun len => ∃ path, PathInSubgraph G sub path ∧ path.length = len)).sup id

lemma path_length_le_maxPathVertices {G : SimpleGraph V} {sub : Finset V} {path : List V}
    (hPath : PathInSubgraph G sub path) :
    path.length ≤ maxPathVertices G sub := by
  classical
  unfold maxPathVertices
  have hMem : path.length ∈ (Finset.range (sub.card + 1)).filter
      (fun len => ∃ p, PathInSubgraph G sub p ∧ p.length = len) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (pathInSubgraph_length_le_card hPath), path, hPath, rfl⟩
  exact Finset.le_sup (f := id) hMem

lemma maxPathVertices_le_card (G : SimpleGraph V) (sub : Finset V) :
    maxPathVertices G sub ≤ sub.card := by
  classical
  unfold maxPathVertices
  apply Finset.sup_le
  intro len hLen
  rw [Finset.mem_filter, Finset.mem_range] at hLen
  exact Nat.lt_succ_iff.mp hLen.1

lemma exists_longest_path_in_subgraph {G : SimpleGraph V} {sub : Finset V} (hNe : sub.Nonempty) :
    ∃ path : List V, PathInSubgraph G sub path ∧ path.length = maxPathVertices G sub := by
  classical
  let lens := (Finset.range (sub.card + 1)).filter
    (fun len => ∃ p, PathInSubgraph G sub p ∧ p.length = len)
  have hLensNe : lens.Nonempty := by
    obtain ⟨v, hv⟩ := hNe
    refine ⟨1, ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by have := Finset.card_pos.mpr ⟨v, hv⟩; omega, [v], ?_, rfl⟩
    exact ⟨isSimplePath_singleton G v, fun w hw => by simpa [List.mem_singleton.mp hw] using hv⟩
  obtain ⟨len, hLenMem, hLenMax⟩ := Finset.exists_mem_eq_sup lens hLensNe id
  rw [Finset.mem_filter] at hLenMem
  obtain ⟨path, hPath, hEq⟩ := hLenMem.2
  refine ⟨path, hPath, ?_⟩
  rw [hEq]
  exact hLenMax.symm

lemma unit_le_maxPathVertices {G : SimpleGraph V} {sub : Finset V} (hNe : sub.Nonempty) :
    1 ≤ maxPathVertices G sub := by
  obtain ⟨v, hv⟩ := hNe
  have hP : PathInSubgraph G sub [v] :=
    ⟨isSimplePath_singleton G v, fun w hw => by simpa [List.mem_singleton.mp hw] using hv⟩
  exact path_length_le_maxPathVertices hP

/-- `sub` is a nonempty connected induced subgraph of `G`. -/
def IsConnectedSubgraph (G : SimpleGraph V) (sub : Finset V) : Prop :=
  sub.Nonempty ∧ ∀ u ∈ sub, ∀ v ∈ sub,
    ∃ path : List V, PathInSubgraph G sub path ∧ path.head? = some u ∧ path.getLast? = some v

/-- `comp` is a connected component of the induced subgraph `G[ambient]`. -/
def IsComponentOf (G : SimpleGraph V) (ambient comp : Finset V) : Prop :=
  comp ⊆ ambient ∧ IsConnectedSubgraph G comp ∧
    ∀ u ∈ comp, ∀ v ∈ ambient, G.Adj u v → v ∈ comp

/-- Connected component of `anchor` inside `G[ambient]`. -/
noncomputable def componentOf (G : SimpleGraph V) (ambient : Finset V) (anchor : V) : Finset V :=
  letI := Classical.decPred (fun w : V =>
    ∃ path : List V, PathInSubgraph G ambient path ∧
      path.head? = some anchor ∧ path.getLast? = some w)
  ambient.filter (fun w =>
    ∃ path : List V, PathInSubgraph G ambient path ∧
      path.head? = some anchor ∧ path.getLast? = some w)

lemma mem_componentOf_self {G : SimpleGraph V} {ambient : Finset V} {anchor : V}
    (hMem : anchor ∈ ambient) : anchor ∈ componentOf G ambient anchor := by
  classical
  unfold componentOf
  rw [Finset.mem_filter]
  exact ⟨hMem, [anchor],
    ⟨isSimplePath_singleton G anchor, fun w hw => by simpa [List.mem_singleton.mp hw] using hMem⟩,
    rfl, rfl⟩

lemma isComponentOf_componentOf {G : SimpleGraph V} {ambient : Finset V} {anchor : V}
    (hMem : anchor ∈ ambient) :
    IsComponentOf G ambient (componentOf G ambient anchor) := by
  classical
  have hSub : componentOf G ambient anchor ⊆ ambient := Finset.filter_subset _ _
  have hClosed : ∀ u ∈ componentOf G ambient anchor, ∀ v ∈ ambient, G.Adj u v →
      v ∈ componentOf G ambient anchor := by
    intro u hu v hv hAdj
    unfold componentOf at hu ⊢
    rw [Finset.mem_filter] at hu ⊢
    obtain ⟨huAmb, pA, hpA, hHeadA, hEndA⟩ := hu
    obtain ⟨path, hPath, hVerts⟩ := exists_simplePath_trans ⟨hpA.1, hHeadA, hEndA⟩
      (isSimplePathBetween_pair hAdj)
    refine ⟨hv, path, ⟨hPath.1, fun w hw => ?_⟩, hPath.2.1, hPath.2.2⟩
    rcases hVerts w hw with hwA | hwB
    · exact hpA.2 w hwA
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwB
      rcases hwB with rfl | rfl
      · exact huAmb
      · exact hv
  have hConn : IsConnectedSubgraph G (componentOf G ambient anchor) := by
    refine ⟨⟨anchor, mem_componentOf_self hMem⟩, ?_⟩
    intro u hu v hv
    have huCopy := hu
    have hvCopy := hv
    unfold componentOf at hu hv
    rw [Finset.mem_filter] at hu hv
    obtain ⟨_, pU, hpU, hHeadU, hEndU⟩ := hu
    obtain ⟨_, pV, hpV, hHeadV, hEndV⟩ := hv
    obtain ⟨path, hPath, hVerts⟩ :=
      exists_simplePath_trans (isSimplePathBetween_reverse ⟨hpU.1, hHeadU, hEndU⟩)
        ⟨hpV.1, hHeadV, hEndV⟩
    have hInComp : ∀ w ∈ path, w ∈ componentOf G ambient anchor := by
      intro w hw
      obtain ⟨idx, hIdx, hEq⟩ := List.getElem_of_mem hw
      have hSubP := isSimplePathBetween_subpath hPath.1 (Nat.zero_le idx) hIdx
      have hHeadP : path[0]'(by omega) = u := isSimplePath_head_getElem hPath (by omega)
      rw [hHeadP, hEq] at hSubP
      -- Induct along `subpath path 0 idx` using `hClosed`
      have hWalkIn : ∀ (k : ℕ) (hk : k < path.length), path[k] ∈ componentOf G ambient anchor := by
        intro k
        induction k with
        | zero =>
          intro hk
          simpa [isSimplePath_head_getElem hPath hk] using huCopy
        | succ m ih =>
          intro hm
          have hPriorMem := ih (by omega)
          have hEdgeAdj := hPath.1.2.2 m hm
          have hAmb : path[m + 1] ∈ ambient := by
            rcases hVerts path[m + 1] (List.getElem_mem hm) with hwU | hwV
            · exact hpU.2 _ (List.mem_reverse.mp hwU)
            · exact hpV.2 _ hwV
          exact hClosed _ hPriorMem _ hAmb hEdgeAdj
      rw [← hEq]
      exact hWalkIn idx hIdx
    exact ⟨path, ⟨hPath.1, hInComp⟩, hPath.2.1, hPath.2.2⟩
  exact ⟨hSub, hConn, hClosed⟩

lemma componentOf_eq_of_isComponentOf {G : SimpleGraph V} {ambient comp : Finset V}
    (hComp : IsComponentOf G ambient comp) {anchor : V} (hAnchor : anchor ∈ comp) :
    componentOf G ambient anchor = comp := by
  classical
  ext w
  constructor
  · intro hw
    unfold componentOf at hw
    rw [Finset.mem_filter] at hw
    obtain ⟨_, path, hPath, hHead, hEnd⟩ := hw
    have hWalk : ∀ (k : ℕ) (hk : k < path.length), path[k] ∈ comp := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hStart : path[0] = anchor := isSimplePath_head_getElem ⟨hPath.1, hHead, hEnd⟩ hk
        rwa [hStart]
      | succ m ih =>
        intro hm
        exact hComp.2.2 _ (ih (by omega)) _ (hPath.2 _ (List.getElem_mem hm)) (hPath.1.2.2 m hm)
    have hPos := isSimplePath_length_pos hPath.1
    have hStop : path[path.length - 1] = w := isSimplePath_end_getElem ⟨hPath.1, hHead, hEnd⟩ hPos
    rw [← hStop]
    exact hWalk (path.length - 1) (by omega)
  · intro hw
    unfold componentOf
    rw [Finset.mem_filter]
    obtain ⟨path, hPath, hHead, hEnd⟩ := hComp.2.1.2 anchor hAnchor w hw
    exact ⟨hComp.1 hw, path, ⟨hPath.1, fun v hv => hComp.1 (hPath.2 v hv)⟩, hHead, hEnd⟩

lemma isComponentOf_disjoint_or_eq {G : SimpleGraph V} {ambient compA compB : Finset V}
    (hA : IsComponentOf G ambient compA) (hB : IsComponentOf G ambient compB) :
    Disjoint compA compB ∨ compA = compB := by
  by_cases hDisj : Disjoint compA compB
  · exact Or.inl hDisj
  · right
    rw [Finset.not_disjoint_iff] at hDisj
    obtain ⟨v, hvA, hvB⟩ := hDisj
    rw [← componentOf_eq_of_isComponentOf hA hvA, ← componentOf_eq_of_isComponentOf hB hvB]

lemma isConnectedSubgraph_union_of_nonempty_inter {G : SimpleGraph V} {subA subB : Finset V}
    (hA : IsConnectedSubgraph G subA) (hB : IsConnectedSubgraph G subB)
    {bridge : V} (hBrA : bridge ∈ subA) (hBrB : bridge ∈ subB) :
    IsConnectedSubgraph G (subA ∪ subB) := by
  refine ⟨⟨bridge, Finset.mem_union_left _ hBrA⟩, ?_⟩
  intro u hu v hv
  have hReach : ∀ w ∈ subA ∪ subB,
      ∃ path, PathInSubgraph G (subA ∪ subB) path ∧
        path.head? = some bridge ∧ path.getLast? = some w := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwA | hwB
    · obtain ⟨p, hp, hH, hE⟩ := hA.2 bridge hBrA w hwA
      exact ⟨p, ⟨hp.1, fun z hz => Finset.mem_union_left _ (hp.2 z hz)⟩, hH, hE⟩
    · obtain ⟨p, hp, hH, hE⟩ := hB.2 bridge hBrB w hwB
      exact ⟨p, ⟨hp.1, fun z hz => Finset.mem_union_right _ (hp.2 z hz)⟩, hH, hE⟩
  obtain ⟨pU, hpU, hHU, hEU⟩ := hReach u hu
  obtain ⟨pV, hpV, hHV, hEV⟩ := hReach v hv
  obtain ⟨path, hPath, hSub⟩ :=
    exists_simplePath_trans (isSimplePathBetween_reverse ⟨hpU.1, hHU, hEU⟩) ⟨hpV.1, hHV, hEV⟩
  refine ⟨path, ⟨hPath.1, fun z hz => ?_⟩, hPath.2.1, hPath.2.2⟩
  rcases hSub z hz with hzU | hzV
  · exact hpU.2 z (List.mem_reverse.mp hzU)
  · exact hpV.2 z hzV

/-- A simple cycle `cyc` is a longest cycle of `G`. -/
def IsLongestCycle (G : SimpleGraph V) (cyc : List V) : Prop :=
  IsSimpleCycle G cyc ∧ ∀ other : List V, IsSimpleCycle G other → other.length ≤ cyc.length

/-- A simple cycle `cyc` is locally longest with respect to a component `comp` of `G - V(cyc)`. -/
def IsLocallyLongestCycle (G : SimpleGraph V) (cyc : List V) (comp : Finset V) : Prop :=
  IsSimpleCycle G cyc ∧ IsComponentOf G (Finset.univ \ cyc.toFinset) comp ∧
    ∀ (posA posB : Fin cyc.length) (path : List V),
      IsThroughPath G comp cyc[posA.val] cyc[posB.val] path →
        path.length - 1 ≤ cycleDist cyc.length posA.val posB.val

/-- Every longest cycle of `G` is locally longest with respect to every component of
`G - V(cyc)`. -/
lemma isLocallyLongestCycle_of_isLongestCycle {G : SimpleGraph V} {cyc : List V}
    {comp : Finset V} (hLong : IsLongestCycle G cyc)
    (hComp : IsComponentOf G (Finset.univ \ cyc.toFinset) comp) :
    IsLocallyLongestCycle G cyc comp := by
  refine ⟨hLong.1, hComp, ?_⟩
  intro posA posB path hThrough
  have hNe : posA.val ≠ posB.val := by
    intro hEq
    exact hThrough.2.1 (by simp [hEq])
  have hDisj : ∀ (idx : ℕ) (_ : 0 < idx) (hHi : idx + 1 < path.length), path[idx] ∉ cyc := by
    intro idx hLo hHi hMem
    have hInComp : path[idx] ∈ comp := hThrough.2.2.2 idx hLo hHi
    have hNotCyc := (Finset.mem_sdiff.mp (hComp.1 hInComp)).2
    exact hNotCyc (List.mem_toFinset.mpr hMem)
  obtain ⟨cycAlt, hCycAlt, hAltLen⟩ :=
    exists_cycle_replace_arc hLong.1 posA.isLt posB.isLt hNe hThrough.1 hThrough.2.2.1 hDisj
  have hLe : cycAlt.length ≤ cyc.length := hLong.2 cycAlt hCycAlt
  have hSum := cycleDist_add_symm posA.isLt posB.isLt hNe
  omega

/-- Vertex `conn`-connectivity of `G`: `conn < |V|` and removing any fewer than `conn` vertices
leaves a connected induced subgraph. -/
def IsVertexConnected (G : SimpleGraph V) (conn : ℕ) : Prop :=
  conn < Fintype.card V ∧ ∀ cut : Finset V, cut.card < conn →
    IsConnectedSubgraph G (Finset.univ \ cut)

/-- Vertex `conn`-connectivity of an induced subgraph `G[sub]`. -/
def IsVertexConnectedSubgraph (G : SimpleGraph V) (sub : Finset V) (conn : ℕ) : Prop :=
  conn < sub.card ∧ ∀ cut : Finset V, cut.card < conn →
    IsConnectedSubgraph G (sub \ cut)

/-- A fan of `width` simple paths from `src` to `target` hitting `target` only at their ends
and pairwise intersecting only at `src`. -/
def HasFanTo (G : SimpleGraph V) (src : V) (target : Finset V) (width : ℕ) : Prop :=
  ∃ paths : Fin width → List V,
    (∀ idx, IsSimplePath G (paths idx) ∧ 2 ≤ (paths idx).length ∧
      (paths idx).head? = some src ∧
      (∃ dst ∈ target, (paths idx).getLast? = some dst) ∧
      ∀ v ∈ (paths idx).dropLast, v ∉ target) ∧
    (∀ idxA idxB, idxA ≠ idxB → ∀ v, v ∈ paths idxA → v ∈ paths idxB → v = src)

/-- A `width`-triple system `(G, cyc, comp)`: `cyc` is locally longest w.r.t. component `comp` of
`G - V(cyc)` and every vertex of `comp` has a `width`-fan to `V(cyc)`. -/
def IsTripleSystem (G : SimpleGraph V) (cyc : List V) (comp : Finset V) (width : ℕ) : Prop :=
  IsLocallyLongestCycle G cyc comp ∧ ∀ v ∈ comp, HasFanTo G v cyc.toFinset width

lemma min_deg_ge_of_isVertexConnected {G : SimpleGraph V} [DecidableRel G.Adj] {conn : ℕ}
    (hConn : IsVertexConnected G conn) (vert : V) :
    conn ≤ G.degree vert := by
  by_contra hLt
  push Not at hLt
  let cut := G.neighborFinset vert
  have hCutCard : cut.card < conn := by rwa [G.card_neighborFinset_eq_degree]
  have hInsCard : (insert vert cut).card ≤ conn := by
    have := Finset.card_insert_le vert cut
    omega
  have hOtherEx : ∃ other : V, other ∉ insert vert cut := by
    by_contra hAll
    push Not at hAll
    have hUniv : insert vert cut = Finset.univ := by
      ext w; simp [hAll w]
    have hCardLe : Fintype.card V ≤ conn := by
      simpa [hUniv] using hInsCard
    have := hConn.1
    omega
  obtain ⟨other, hOther⟩ := hOtherEx
  rw [Finset.mem_insert, not_or] at hOther
  have hSubConn := hConn.2 cut hCutCard
  have hVertMem : vert ∈ Finset.univ \ cut := by
    simp [cut, SimpleGraph.mem_neighborFinset]
  have hOtherMem : other ∈ Finset.univ \ cut := by
    simp [hOther.2]
  obtain ⟨path, hPath, hHead, hEnd⟩ := hSubConn.2 vert hVertMem other hOtherMem
  have hLen : 2 ≤ path.length :=
    isSimplePathBetween_length_ge_pair ⟨hPath.1, hHead, hEnd⟩ (Ne.symm hOther.1)
  have hStart : path[0]'(by omega) = vert :=
    isSimplePath_head_getElem ⟨hPath.1, hHead, hEnd⟩ (by omega)
  have hAdj := hPath.1.2.2 0 (by omega)
  rw [hStart] at hAdj
  have hInCut : path[1]'(by omega) ∈ cut := (SimpleGraph.mem_neighborFinset G vert _).mpr hAdj
  have hNotCut : path[1]'(by omega) ∉ cut :=
    (Finset.mem_sdiff.mp (hPath.2 _ (List.getElem_mem (by omega)))).2
  exact hNotCut hInCut

/-- Miracle 1 (in any biconnected graph, every pair of distinct vertices is joined by a simple
path of edge-length at least 2, i.e., vertex-count at least 3). -/
lemma exists_detour_path_of_biconnected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : IsVertexConnected G 2) {u v : V} (hNe : u ≠ v) :
    ∃ path : List V, IsSimplePathBetween G u v path ∧ 3 ≤ path.length := by
  have hDeg : 2 ≤ G.degree u := min_deg_ge_of_isVertexConnected hConn u
  rw [← G.card_neighborFinset_eq_degree] at hDeg
  have hEx : ∃ w ∈ G.neighborFinset u, w ≠ v := by
    by_contra hNone
    push Not at hNone
    have hSub : G.neighborFinset u ⊆ {v} := fun w hw => Finset.mem_singleton.mpr (hNone w hw)
    have hLe := Finset.card_le_card hSub
    rw [Finset.card_singleton] at hLe
    omega
  obtain ⟨w, hwAdj, hwNeV⟩ := hEx
  rw [SimpleGraph.mem_neighborFinset] at hwAdj
  have hSubConn := hConn.2 {u} (by simp)
  have hwMem : w ∈ Finset.univ \ {u} := by simp [(G.ne_of_adj hwAdj).symm]
  have hvMem : v ∈ Finset.univ \ {u} := by simp [hNe.symm]
  obtain ⟨tailPath, hTail, hHead, hEnd⟩ := hSubConn.2 w hwMem v hvMem
  have huNotMem : u ∉ tailPath := fun hu => by
    have := (Finset.mem_sdiff.mp (hTail.2 u hu)).2
    simp at this
  have hTailLen : 2 ≤ tailPath.length :=
    isSimplePathBetween_length_ge_pair ⟨hTail.1, hHead, hEnd⟩ hwNeV
  refine ⟨u :: tailPath, isSimplePathBetween_cons ⟨hTail.1, hHead, hEnd⟩ hwAdj huNotMem, ?_⟩
  simp
  omega

/-- Subgraph version of Miracle 1: in any biconnected induced subgraph `G[sub]`, every pair of
distinct vertices of `sub` is joined by a simple path in `sub` of vertex-count at least 3. -/
lemma exists_detour_path_in_biconnected_subgraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {sub : Finset V} (hConn : IsVertexConnectedSubgraph G sub 2)
    {u v : V} (hu : u ∈ sub) (hv : v ∈ sub) (hNe : u ≠ v) :
    ∃ path : List V, PathInSubgraph G sub path ∧
      path.head? = some u ∧ path.getLast? = some v ∧ 3 ≤ path.length := by
  have hDeg : 2 ≤ degIn G sub u := by
    by_contra hLt
    push Not at hLt
    let cut := neighborsIn G sub u
    have hCutCard : cut.card < 2 := hLt
    have hInsCard : (insert u cut).card ≤ 2 := by
      have := Finset.card_insert_le u cut
      omega
    have hOtherEx : ∃ other ∈ sub, other ∉ insert u cut := by
      by_contra hAll
      push Not at hAll
      have hSubCard := Finset.card_le_card hAll
      have := hConn.1
      omega
    obtain ⟨other, hOtherSub, hOtherNot⟩ := hOtherEx
    rw [Finset.mem_insert, not_or] at hOtherNot
    have hSubConn := hConn.2 cut hCutCard
    have huMem : u ∈ sub \ cut := by
      rw [Finset.mem_sdiff]; exact ⟨hu, fun h => G.loopless.irrefl u (mem_neighborsIn.mp h).2⟩
    have hOtherMem : other ∈ sub \ cut := Finset.mem_sdiff.mpr ⟨hOtherSub, hOtherNot.2⟩
    obtain ⟨p, hp, hH, hE⟩ := hSubConn.2 u huMem other hOtherMem
    have hLen : 2 ≤ p.length :=
      isSimplePathBetween_length_ge_pair ⟨hp.1, hH, hE⟩ (Ne.symm hOtherNot.1)
    have hStart : p[0]'(by omega) = u := isSimplePath_head_getElem ⟨hp.1, hH, hE⟩ (by omega)
    have hAdj := hp.1.2.2 0 (by omega)
    rw [hStart] at hAdj
    have hSuccLt : 1 < p.length := by omega
    have hMemB := Finset.mem_sdiff.mp (hp.2 _ (List.getElem_mem hSuccLt))
    exact hMemB.2 (mem_neighborsIn.mpr ⟨hMemB.1, hAdj⟩)
  have hEx : ∃ w ∈ neighborsIn G sub u, w ≠ v := by
    by_contra hNone
    push Not at hNone
    have hSubN : neighborsIn G sub u ⊆ {v} := fun w hw => Finset.mem_singleton.mpr (hNone w hw)
    have := Finset.card_le_card hSubN
    unfold degIn at hDeg
    simp at this
    omega
  obtain ⟨w, hwIn, hwNeV⟩ := hEx
  rw [mem_neighborsIn] at hwIn
  have hSubConn := hConn.2 {u} (by simp)
  have hwMem : w ∈ sub \ {u} := Finset.mem_sdiff.mpr ⟨hwIn.1, by simp [(G.ne_of_adj hwIn.2).symm]⟩
  have hvMem : v ∈ sub \ {u} := Finset.mem_sdiff.mpr ⟨hv, by simp [hNe.symm]⟩
  obtain ⟨tailPath, hTail, hHead, hEnd⟩ := hSubConn.2 w hwMem v hvMem
  have huNotMem : u ∉ tailPath := fun huMem => by
    have := (Finset.mem_sdiff.mp (hTail.2 u huMem)).2
    simp at this
  have hTailLen : 2 ≤ tailPath.length :=
    isSimplePathBetween_length_ge_pair ⟨hTail.1, hHead, hEnd⟩ hwNeV
  have hCons := isSimplePathBetween_cons ⟨hTail.1, hHead, hEnd⟩ hwIn.2 huNotMem
  refine ⟨u :: tailPath, ⟨hCons.1, ?_⟩, hCons.2.1, hCons.2.2, by simp; omega⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hzTail
  · exact hu
  · exact (Finset.mem_sdiff.mp (hTail.2 z hzTail)).1

/-- Dirac / longest-path cycle closure: if every vertex has degree at least `degBound ≥ 2` in a
nonempty finite graph, there exists a simple cycle of length at least `degBound + 1`. -/
lemma exists_cycle_ge_minDeg_add_unit {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V]
    {degBound : ℕ} (hDegLe : 2 ≤ degBound) (hMinDeg : ∀ v : V, degBound ≤ G.degree v) :
    ∃ cyc : List V, IsSimpleCycle G cyc ∧ degBound + 1 ≤ cyc.length := by
  obtain ⟨path, hPath, hMaxLen⟩ :=
    exists_longest_path_in_subgraph (G := G) (sub := Finset.univ) Finset.univ_nonempty
  have hPos := isSimplePath_length_pos hPath.1
  let headVert := path[0]
  have hAllNbrs : ∀ w : V, G.Adj headVert w → w ∈ path := by
    intro w hAdj
    by_contra hNotMem
    have hHeadEq : path.head? = some headVert := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hPos]
    have hLonger : PathInSubgraph G Finset.univ (w :: path) :=
      ⟨isSimplePath_cons hPath.1 hHeadEq (SimpleGraph.Adj.symm hAdj) hNotMem, fun _ _ => Finset.mem_univ _⟩
    have hLe := path_length_le_maxPathVertices hLonger
    simp [hMaxLen] at hLe
  let idxSet : Finset (Fin path.length) := Finset.univ.filter (fun i => G.Adj headVert path[i.val])
  have hCardEq : idxSet.card = G.degree headVert := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i _ => path[i.val]) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact (SimpleGraph.mem_neighborFinset G headVert _).mpr hi.2
    · intro iA _ iB _ hEq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hPath.1.2.1).mp hEq)
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨idx, hIdx, hEq⟩ := List.getElem_of_mem (hAllNbrs w hw)
      refine ⟨⟨idx, hIdx⟩, ?_, hEq⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa [hEq] using hw⟩
  have hIdxNe : idxSet.Nonempty := by
    apply Finset.card_pos.mp
    have := hMinDeg headVert
    omega
  let farIdx := idxSet.max' hIdxNe
  have hFarMem : farIdx ∈ idxSet := Finset.max'_mem idxSet hIdxNe
  have hFarAdj : G.Adj headVert path[farIdx.val] := (Finset.mem_filter.mp hFarMem).2
  have hSubRange : idxSet.image Fin.val ⊆ Finset.Icc 1 farIdx.val := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_Icc]
    refine ⟨?_, Finset.le_max' idxSet i hi⟩
    by_contra hNotPos
    have hIsOrigin : i.val = 0 := by omega
    have hAdjSelf := (Finset.mem_filter.mp hi).2
    simp only [hIsOrigin] at hAdjSelf
    exact G.loopless.irrefl headVert hAdjSelf
  have hFarGe : degBound ≤ farIdx.val := by
    have hImgCard : (idxSet.image Fin.val).card = idxSet.card :=
      Finset.card_image_of_injective _ Fin.val_injective
    have hIccCard := Finset.card_le_card hSubRange
    rw [Nat.card_Icc, hImgCard, hCardEq] at hIccCard
    have := hMinDeg headVert
    omega
  let cyc := subpath path 0 farIdx.val
  have hCycPath := isSimplePathBetween_subpath hPath.1 (Nat.zero_le _) farIdx.isLt
  have hCycLen : cyc.length = farIdx.val + 1 := subpath_length (Nat.zero_le _) farIdx.isLt
  refine ⟨cyc, isSimpleCycle_of_path_adj hCycPath (by omega) (SimpleGraph.Adj.symm hFarAdj), by omega⟩

lemma exists_longestCycle_of_minDeg_ge_pair {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V]
    {degBound : ℕ} (hDegLe : 2 ≤ degBound) (hMinDeg : ∀ v : V, degBound ≤ G.degree v) :
    ∃ cyc : List V, IsLongestCycle G cyc ∧ degBound + 1 ≤ cyc.length := by
  classical
  obtain ⟨seed, hSeedCyc, hSeedLen⟩ := exists_cycle_ge_minDeg_add_unit hDegLe hMinDeg
  let lens := (Finset.range (Fintype.card V + 1)).filter
    (fun len => ∃ c : List V, IsSimpleCycle G c ∧ c.length = len)
  have hCycLeCard : ∀ c : List V, IsSimpleCycle G c → c.length ≤ Fintype.card V := by
    intro c hc
    calc
      c.length = c.toFinset.card := (List.toFinset_card_of_nodup hc.2.1).symm
      _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card V := Finset.card_univ
  have hSeedMem : seed.length ∈ lens := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hCycLeCard seed hSeedCyc), seed, hSeedCyc, rfl⟩
  let maxLen := lens.max' ⟨seed.length, hSeedMem⟩
  have hMaxMem : maxLen ∈ lens := Finset.max'_mem lens ⟨seed.length, hSeedMem⟩
  rw [Finset.mem_filter] at hMaxMem
  obtain ⟨cyc, hCyc, hCycEq⟩ := hMaxMem.2
  refine ⟨cyc, ⟨hCyc, ?_⟩, ?_⟩
  · intro other hOther
    have hOMem : other.length ∈ lens := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hCycLeCard other hOther), other, hOther, rfl⟩
    rw [hCycEq]
    exact Finset.le_max' lens other.length hOMem
  · have hLe : seed.length ≤ maxLen := Finset.le_max' lens seed.length hSeedMem
    omega

end ConnectivityAndLongestCycles

section MengerAndMatching

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of ordered adjacent pairs in `G` (equals `2 * |E(G)|`). Used as induction measure for
Menger's theorem to avoid `Sym2` boilerplate. -/
def adjPairCount (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter (fun pair : V × V => G.Adj pair.1 pair.2)).card

/-- A vertex set `sep` separates `srcSet` from `dstSet` in `G`. -/
def IsSeparator (G : SimpleGraph V) (srcSet dstSet sep : Finset V) : Prop :=
  ∀ path : List V, IsSimplePath G path →
    (∃ a ∈ srcSet, path.head? = some a) →
    (∃ b ∈ dstSet, path.getLast? = some b) →
    ∃ w ∈ path, w ∈ sep

/-- Edge contraction `G / uv` staying on the same vertex type `V`: vertex `v` becomes isolated
and all edges incident to `v` (other than `uv`) are redirected to `u`. -/
def contractEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj a b :=
    a ≠ b ∧ a ≠ v ∧ b ≠ v ∧
      ((a ≠ u ∧ b ≠ u ∧ G.Adj a b) ∨
       (a = u ∧ b ≠ u ∧ (G.Adj u b ∨ G.Adj v b)) ∨
       (b = u ∧ a ≠ u ∧ (G.Adj u a ∨ G.Adj v a)))
  symm := ⟨fun _ _ ⟨hNe, haV, hbV, hDisj⟩ => by
    refine ⟨hNe.symm, hbV, haV, ?_⟩
    rcases hDisj with ⟨haU, hbU, hAdj⟩ | ⟨rfl, hbU, hAdj⟩ | ⟨rfl, haU, hAdj⟩
    · exact Or.inl ⟨hbU, haU, SimpleGraph.Adj.symm hAdj⟩
    · exact Or.inr (Or.inr ⟨rfl, hbU, hAdj⟩)
    · exact Or.inr (Or.inl ⟨rfl, haU, hAdj⟩)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma adjPairCount_contractEdge_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (hAdj : G.Adj u v) [DecidableRel (contractEdge G u v).Adj] :
    adjPairCount (contractEdge G u v) < adjPairCount G := by
  classical
  let sA := Finset.univ.filter (fun pair : V × V => (contractEdge G u v).Adj pair.1 pair.2)
  let sB := Finset.univ.filter (fun pair : V × V => G.Adj pair.1 pair.2)
  let mapPair : V × V → V × V := fun pair =>
    if pair.1 = u then (if G.Adj u pair.2 then (u, pair.2) else (v, pair.2))
    else if pair.2 = u then (if G.Adj pair.1 u then (pair.1, u) else (pair.1, v))
    else pair
  have hMaps : ∀ pair ∈ sA, mapPair pair ∈ sB.erase (u, v) := by
    intro ⟨a, b⟩ hMem
    rw [Finset.mem_filter] at hMem
    obtain ⟨hNe, haV, hbV, hDisj⟩ := hMem.2
    rw [Finset.mem_erase, Finset.mem_filter]
    rcases hDisj with ⟨haU, hbU, hAB⟩ | ⟨rfl, hbU, hOr⟩ | ⟨rfl, haU, hOr⟩
    · refine ⟨?_, Finset.mem_univ _, ?_⟩
      · simp [mapPair, haU, hbU]
      · simpa [mapPair, haU, hbU] using hAB
    · simp only [mapPair, ite_true]
      split_ifs with hUB
      · exact ⟨by simp [hbV], Finset.mem_univ _, hUB⟩
      · rcases hOr with hUB' | hVB
        · exact absurd hUB' hUB
        · exact ⟨by simp [(G.ne_of_adj hAdj).symm], Finset.mem_univ _, hVB⟩
    · simp only [mapPair, haU, ite_false, ite_true]
      split_ifs with hAU
      · exact ⟨by simp [haU], Finset.mem_univ _, hAU⟩
      · rcases hOr with hUA | hVA
        · exact absurd (SimpleGraph.Adj.symm hUA) hAU
        · exact ⟨by simp [haU], Finset.mem_univ _, SimpleGraph.Adj.symm hVA⟩
  have hInj : Set.InjOn mapPair sA := by
    intro ⟨aA, bA⟩ hA ⟨aB, bB⟩ hB hEq
    change (aA, bA) ∈ sA at hA
    change (aB, bB) ∈ sA at hB
    rw [Finset.mem_filter] at hA hB
    obtain ⟨hNeA, haVA, hbVA, hDisjA⟩ := hA.2
    obtain ⟨hNeB, haVB, hbVB, hDisjB⟩ := hB.2
    have hUVNe : u ≠ v := G.ne_of_adj hAdj
    rcases hDisjA with ⟨haUA, hbUA, _⟩ | ⟨rfl, hbUA, _⟩ | ⟨rfl, haUA, _⟩ <;>
    rcases hDisjB with ⟨haUB, hbUB, _⟩ | ⟨rfl, hbUB, _⟩ | ⟨rfl, haUB, _⟩
    · simpa [mapPair, haUA, hbUA, haUB, hbUB] using hEq
    · simp only [mapPair, haUA, hbUA, ite_false, ite_true] at hEq
      split_ifs at hEq <;> cases hEq <;> contradiction
    · simp only [mapPair, haUA, hbUA, haUB, ite_false, ite_true] at hEq
      split_ifs at hEq <;> cases hEq <;> contradiction
    · simp only [mapPair, haUB, hbUB, ite_false, ite_true] at hEq
      split_ifs at hEq <;> cases hEq <;> contradiction
    · simp only [mapPair, ite_true] at hEq
      split_ifs at hEq <;> cases hEq <;> rfl
    · simp only [mapPair, haUB, ite_false, ite_true] at hEq
      split_ifs at hEq <;> cases hEq <;> contradiction
    · simp only [mapPair, haUA, haUB, hbUB, ite_false, ite_true] at hEq
      split_ifs at hEq <;> cases hEq <;> contradiction
    · simp only [mapPair, haUA, ite_false, ite_true] at hEq
      split_ifs at hEq <;> cases hEq <;> contradiction
    · simp only [mapPair, haUA, haUB, ite_false, ite_true] at hEq
      split_ifs at hEq <;> cases hEq <;> rfl
  have hLe : sA.card ≤ (sB.erase (u, v)).card := Finset.card_le_card_of_injOn mapPair hMaps hInj
  have hUVMem : (u, v) ∈ sB := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hAdj⟩
  have hLt : (sB.erase (u, v)).card < sB.card := Finset.card_erase_lt_of_mem hUVMem
  have hSAEq : adjPairCount (contractEdge G u v) = sA.card := by
    unfold adjPairCount; congr 1
  have hSBEq : adjPairCount G = sB.card := by
    unfold adjPairCount; congr 1
  omega

/-- Project a subset `setV` under contracting `v` onto `u` (so `v` is removed, and `u` is
included iff `u ∈ setV ∨ v ∈ setV`). -/
def contractSet (u v : V) (setV : Finset V) : Finset V :=
  if v ∈ setV then insert u (setV.erase v) else setV.erase v

lemma mem_contractSet {u v w : V} {setV : Finset V} (hUV : u ≠ v) :
    w ∈ contractSet u v setV ↔ (w ≠ v ∧ (w ∈ setV ∨ (w = u ∧ v ∈ setV))) := by
  unfold contractSet
  split_ifs with hv
  · simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨hwV, hwS⟩)
      · exact ⟨hUV, Or.inr ⟨rfl, hv⟩⟩
      · exact ⟨hwV, Or.inl hwS⟩
    · rintro ⟨hwV, hwS | ⟨rfl, _⟩⟩
      · exact Or.inr ⟨hwV, hwS⟩
      · exact Or.inl rfl
  · simp only [Finset.mem_erase]
    constructor
    · rintro ⟨hwV, hwS⟩
      exact ⟨hwV, Or.inl hwS⟩
    · rintro ⟨hwV, hwS | ⟨_, hv'⟩⟩
      · exact ⟨hwV, hwS⟩
      · exact absurd hv' hv

/-- Helper: `v` never appears on a simple path in `contractEdge G u v` starting in
`contractSet u v srcSet`. -/
lemma not_mem_contractEdge_right {G : SimpleGraph V} {u v : V} (hUV : u ≠ v)
    {srcSet : Finset V} {path : List V}
    (hPath : IsSimplePath (contractEdge G u v) path)
    (hSrc : ∃ a ∈ contractSet u v srcSet, path.head? = some a) :
    v ∉ path := by
  intro hvMem
  obtain ⟨idx, hIdx, hvEq⟩ := List.getElem_of_mem hvMem
  by_cases hLenEq : path.length = 1
  · have hIdxEmpty : idx = 0 := by omega
    subst hIdxEmpty
    obtain ⟨a, haIn, haHead⟩ := hSrc
    have hHead : path[0] = a := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hIdx] at haHead
      exact Option.some.inj haHead
    have haV : a = v := hHead.symm.trans hvEq
    exact ((mem_contractSet hUV).mp (haV ▸ haIn)).1 rfl
  · by_cases hHasSucc : idx + 1 < path.length
    · have hEdge := hPath.2.2 idx hHasSucc
      rw [hvEq] at hEdge
      exact hEdge.2.1 rfl
    · have hIdxPos : 0 < idx := by omega
      have hEdge := hPath.2.2 (idx - 1) (by omega)
      have hEqVert : path[idx - 1 + 1]'(by omega) = v := by
        have hEqIdx : idx - 1 + 1 = idx := by omega
        simpa [hEqIdx] using hvEq
      rw [hEqVert] at hEdge
      exact hEdge.2.2.1 rfl

/-- Lift a single simple path in `contractEdge G u v` (between `contractSet u v srcSet` and
`contractSet u v dstSet`) to a simple path in `G` between `srcSet` and `dstSet` whose vertices
all lie in `(path.toFinset.erase u) ∪ {u, v}`. -/
lemma lift_path_of_contractEdge {G : SimpleGraph V} {u v : V} (hAdj : G.Adj u v)
    {srcSet dstSet : Finset V} {path : List V}
    (hPath : IsSimplePath (contractEdge G u v) path)
    (hSrc : ∃ a ∈ contractSet u v srcSet, path.head? = some a)
    (hDst : ∃ b ∈ contractSet u v dstSet, path.getLast? = some b) :
    ∃ lifted : List V, IsSimplePath G lifted ∧
      (∃ a ∈ srcSet, lifted.head? = some a) ∧
      (∃ b ∈ dstSet, lifted.getLast? = some b) ∧
      ∀ w ∈ lifted, w ∈ path ∨ (u ∈ path ∧ (w = u ∨ w = v)) := by
  have hUV : u ≠ v := G.ne_of_adj hAdj
  have hNoV : v ∉ path := not_mem_contractEdge_right hUV hPath hSrc
  by_cases huMem : u ∉ path
  · refine ⟨path, ⟨hPath.1, hPath.2.1, ?_⟩, ?_, ?_, fun w hw => Or.inl hw⟩
    · intro idx hIdx
      have hLinkAdj := hPath.2.2 idx hIdx
      have hAU : path[idx] ≠ u := fun h => huMem (h ▸ List.getElem_mem (by omega))
      have hBU : path[idx + 1] ≠ u := fun h => huMem (h ▸ List.getElem_mem hIdx)
      rcases hLinkAdj.2.2.2 with ⟨_, _, hG⟩ | ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩
      · exact hG
      · exact absurd hEq hAU
      · exact absurd hEq hBU
    · obtain ⟨a, haIn, haHead⟩ := hSrc
      have haMem : a ∈ path := by
        have hPos := isSimplePath_length_pos hPath
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hPos] at haHead
        exact Option.some.inj haHead ▸ List.getElem_mem hPos
      have haNeU : a ≠ u := fun h => huMem (h ▸ haMem)
      rcases ((mem_contractSet hUV).mp haIn).2 with haS | ⟨hEq, _⟩
      · exact ⟨a, haS, haHead⟩
      · exact absurd hEq haNeU
    · obtain ⟨b, hbIn, hbEnd⟩ := hDst
      have hbMem : b ∈ path := by
        have hPos := isSimplePath_length_pos hPath
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hbEnd
        exact Option.some.inj hbEnd ▸ List.getElem_mem (by omega)
      have hbNeU : b ≠ u := fun h => huMem (h ▸ hbMem)
      rcases ((mem_contractSet hUV).mp hbIn).2 with hbS | ⟨hEq, _⟩
      · exact ⟨b, hbS, hbEnd⟩
      · exact absurd hEq hbNeU
  · push Not at huMem
    obtain ⟨uIdx, huLt, huEq⟩ := List.getElem_of_mem huMem
    let pref := path.take uIdx
    let suff := path.drop (uIdx + 1)
    have hPrefNoUV : ∀ w ∈ pref, w ≠ u ∧ w ≠ v := by
      intro w hw
      refine ⟨?_, fun h => hNoV (h ▸ List.mem_of_mem_take hw)⟩
      obtain ⟨j, hj, hwj⟩ := List.getElem_of_mem hw
      rw [List.length_take] at hj
      rw [List.getElem_take] at hwj
      intro hEq
      have hIdxEq := (List.Nodup.getElem_inj_iff hPath.2.1).mp (hwj.trans (hEq.trans huEq.symm))
      omega
    have hSuffNoUV : ∀ w ∈ suff, w ≠ u ∧ w ≠ v := by
      intro w hw
      refine ⟨?_, fun h => hNoV (h ▸ List.mem_of_mem_drop hw)⟩
      obtain ⟨j, hj, hwj⟩ := List.getElem_of_mem hw
      rw [List.length_drop] at hj
      rw [List.getElem_drop] at hwj
      intro hEq
      have hIdxEq := (List.Nodup.getElem_inj_iff hPath.2.1).mp (hwj.trans (hEq.trans huEq.symm))
      omega
    have hPrefDisjSuff : ∀ w ∈ pref, w ∉ suff := by
      intro w hwP hwS
      obtain ⟨j, hj, hwj⟩ := List.getElem_of_mem hwP
      obtain ⟨k, hk, hwk⟩ := List.getElem_of_mem hwS
      rw [List.length_take] at hj
      rw [List.length_drop] at hk
      rw [List.getElem_take] at hwj
      rw [List.getElem_drop] at hwk
      have hIdxEq := (List.Nodup.getElem_inj_iff hPath.2.1).mp (hwj.trans hwk.symm)
      omega
    -- Choose `entry ∈ {u, v}` attaching to `pref` (or `srcSet` if `pref = []`)
    obtain ⟨entry, hEntryUV, hEntryOk⟩ :
        ∃ entry : V, (entry = u ∨ entry = v) ∧
          (if hP : pref = [] then entry ∈ srcSet
           else G.Adj (pref.getLast hP) entry) := by
      by_cases hP : pref = []
      · have huIdxEmpty : uIdx = 0 := by
          have hLen := congrArg List.length hP
          rw [List.length_take, List.length_nil] at hLen
          omega
        obtain ⟨a, haIn, haHead⟩ := hSrc
        have haEqU : a = u := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at haHead
          have hHeadP : path[0]'(by omega) = a := Option.some.inj haHead
          have hPStartU : path[0]'(by omega) = u := by simpa [huIdxEmpty] using huEq
          exact hHeadP.symm.trans hPStartU
        rcases ((mem_contractSet hUV).mp (haEqU ▸ haIn)).2 with huS | ⟨_, hvS⟩
        · exact ⟨u, Or.inl rfl, by simp [hP, huS]⟩
        · exact ⟨v, Or.inr rfl, by simp [hP, hvS]⟩
      · have huIdxPos : 0 < uIdx := by
          by_contra hNotPos
          have hEqEmpty : uIdx = 0 := by omega
          exact hP (by simp [pref, hEqEmpty])
        have hEdge := hPath.2.2 (uIdx - 1) (by omega)
        have hEqVert : path[uIdx - 1 + 1]'(by omega) = u := by
          have hSuccEq : uIdx - 1 + 1 = uIdx := by omega
          simpa [hSuccEq] using huEq
        have hPrefEnd : pref.getLast hP = path[uIdx - 1]'(by omega) := by
          rw [List.getLast_eq_getElem]
          simp only [pref, List.getElem_take, List.length_take]
          congr 1
          omega
        rw [hEqVert] at hEdge
        have hPredNeU : path[uIdx - 1]'(by omega) ≠ u :=
          (hPrefNoUV _ (hPrefEnd ▸ List.getLast_mem hP)).1
        rcases hEdge.2.2.2 with ⟨_, hU, _⟩ | ⟨hEq, _, _⟩ | ⟨_, _, hAdjOr⟩
        · exact absurd rfl hU
        · exact absurd hEq hPredNeU
        · rcases hAdjOr with hUP | hVP
          · exact ⟨u, Or.inl rfl, by simp [hP, hPrefEnd, SimpleGraph.Adj.symm hUP]⟩
          · exact ⟨v, Or.inr rfl, by simp [hP, hPrefEnd, SimpleGraph.Adj.symm hVP]⟩
    -- Choose `exit ∈ {u, v}` attaching to `suff` (or `dstSet` if `suff = []`)
    obtain ⟨exit, hExitUV, hExitOk⟩ :
        ∃ exit : V, (exit = u ∨ exit = v) ∧
          (if hS : suff = [] then exit ∈ dstSet
           else G.Adj exit (suff.head hS)) := by
      by_cases hS : suff = []
      · have huAtEnd : uIdx = path.length - 1 := by
          have := congrArg List.length hS
          simp [suff, List.length_drop] at this
          omega
        obtain ⟨b, hbIn, hbEnd⟩ := hDst
        have hbEqU : b = u := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hbEnd
          simpa [← huAtEnd, huEq] using (Option.some.inj hbEnd).symm
        rcases ((mem_contractSet hUV).mp (hbEqU ▸ hbIn)).2 with huD | ⟨_, hvD⟩
        · exact ⟨u, Or.inl rfl, by simp [hS, huD]⟩
        · exact ⟨v, Or.inr rfl, by simp [hS, hvD]⟩
      · have huNotEnd : uIdx + 1 < path.length := by
          by_contra hGe
          have : suff = [] := by
            apply List.eq_nil_of_length_eq_zero
            simp [suff, List.length_drop]; omega
          exact hS this
        have hLinkAdj := hPath.2.2 uIdx huNotEnd
        have hSuffHead : suff.head hS = path[uIdx + 1]'huNotEnd := by
          rw [List.head_eq_getElem]
          simp [suff, List.getElem_drop]
        rw [huEq] at hLinkAdj
        have hSuccNeU : path[uIdx + 1]'huNotEnd ≠ u :=
          (hSuffNoUV _ (hSuffHead ▸ List.head_mem hS)).1
        rcases hLinkAdj.2.2.2 with ⟨hU, _, _⟩ | ⟨_, _, hAdjOr⟩ | ⟨hEq, _, _⟩
        · exact absurd rfl hU
        · rcases hAdjOr with hUS | hVS
          · exact ⟨u, Or.inl rfl, by simp [hS, hSuffHead, hUS]⟩
          · exact ⟨v, Or.inr rfl, by simp [hS, hSuffHead, hVS]⟩
        · exact absurd hEq hSuccNeU
    let bridge : List V := if entry = exit then [entry] else [entry, exit]
    have hBridgePath : IsSimplePathBetween G entry exit bridge := by
      unfold bridge
      split_ifs with hEq
      · subst hEq; exact isSimplePathBetween_singleton G entry
      · have hAdjEE : G.Adj entry exit := by
          rcases hEntryUV with rfl | rfl <;> rcases hExitUV with rfl | rfl
          · exact absurd rfl hEq
          · exact hAdj
          · exact SimpleGraph.Adj.symm hAdj
          · exact absurd rfl hEq
        exact isSimplePathBetween_pair hAdjEE
    have hBridgeUV : ∀ w ∈ bridge, w = u ∨ w = v := by
      intro w hw
      unfold bridge at hw
      split_ifs at hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      · rwa [hw]
      · rcases hw with rfl | rfl <;> assumption
    let lifted := pref ++ bridge ++ suff
    have hPrefPath : ∀ hP : pref ≠ [], IsSimplePath G pref := by
      intro hP
      have hPos : 0 < uIdx := by
        by_contra hLe; apply hP; simp [pref]; omega
      have hBase := isSimplePath_take hPath hPos
      refine ⟨hBase.1, hBase.2.1, fun idx hIdx => ?_⟩
      have hEdge := hBase.2.2 idx hIdx
      have hIdxLt : idx < pref.length := by omega
      have hAU : pref[idx]'hIdxLt ≠ u := (hPrefNoUV _ (List.getElem_mem hIdxLt)).1
      have hBU : pref[idx + 1]'hIdx ≠ u := (hPrefNoUV _ (List.getElem_mem hIdx)).1
      rcases hEdge.2.2.2 with ⟨_, _, hG⟩ | ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩
      · exact hG
      · exact absurd hEq hAU
      · exact absurd hEq hBU
    have hSuffPath : ∀ hS : suff ≠ [], IsSimplePath G suff := by
      intro hS
      have hLt : uIdx + 1 < path.length := by
        by_contra hGe; apply hS; apply List.eq_nil_of_length_eq_zero
        simp [suff, List.length_drop]; omega
      have hBase := isSimplePath_drop hPath hLt
      refine ⟨hBase.1, hBase.2.1, fun idx hIdx => ?_⟩
      have hEdge := hBase.2.2 idx hIdx
      have hIdxLt : idx < suff.length := by omega
      have hAU : suff[idx]'hIdxLt ≠ u := (hSuffNoUV _ (List.getElem_mem hIdxLt)).1
      have hBU : suff[idx + 1]'hIdx ≠ u := (hSuffNoUV _ (List.getElem_mem hIdx)).1
      rcases hEdge.2.2.2 with ⟨_, _, hG⟩ | ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩
      · exact hG
      · exact absurd hEq hAU
      · exact absurd hEq hBU
    have hLiftNodup : lifted.Nodup := by
      have hPB : (pref ++ bridge).Nodup := by
        refine List.nodup_append.mpr ⟨hPath.2.1.sublist (List.take_sublist _ _),
          hBridgePath.1.2.1, fun wA hwP wB hwB hEq => ?_⟩
        subst hEq
        rcases hBridgeUV wA hwB with hEqU | hEqV
        · exact (hPrefNoUV wA hwP).1 hEqU
        · exact (hPrefNoUV wA hwP).2 hEqV
      refine List.nodup_append.mpr ⟨hPB, hPath.2.1.sublist (List.drop_sublist _ _),
        fun wA hwPB wB hwS hEq => ?_⟩
      subst hEq
      rcases List.mem_append.mp hwPB with hwP | hwB
      · exact hPrefDisjSuff wA hwP hwS
      · rcases hBridgeUV wA hwB with hEqU | hEqV
        · exact (hSuffNoUV wA hwS).1 hEqU
        · exact (hSuffNoUV wA hwS).2 hEqV
    have hLiftNe : lifted ≠ [] := by
      simp [lifted, hBridgePath.1.1]
    have hLiftAdj : ∀ (idx : ℕ) (hIdx : idx + 1 < lifted.length),
        G.Adj lifted[idx] lifted[idx + 1] := by
      intro idx hIdx
      have hBPos := isSimplePath_length_pos hBridgePath.1
      have hPBAdj : ∀ (j : ℕ) (hj : j + 1 < (pref ++ bridge).length),
          G.Adj (pref ++ bridge)[j] (pref ++ bridge)[j + 1] := by
        intro j hj
        rw [List.length_append] at hj
        by_cases hInP : j + 1 < pref.length
        · have hPNe : pref ≠ [] := List.ne_nil_of_length_pos (by omega)
          rw [List.getElem_append_left (by omega), List.getElem_append_left hInP]
          exact (hPrefPath hPNe).2.2 j hInP
        · by_cases hBr : j + 1 = pref.length
          · have hPNe : pref ≠ [] := List.ne_nil_of_length_pos (by omega)
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp only [hBr, Nat.sub_self, isSimplePath_head_getElem hBridgePath hBPos]
            have hEndEq : pref[j]'(by omega) = pref.getLast hPNe := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            rw [hEndEq]
            simpa [hPNe] using hEntryOk
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hEqB : j + 1 - pref.length = (j - pref.length) + 1 := by omega
            simpa [hEqB] using hBridgePath.1.2.2 (j - pref.length) (by omega)
      simp only [lifted, List.length_append] at hIdx ⊢
      by_cases hInPB : idx + 1 < (pref ++ bridge).length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hInPB]
        exact hPBAdj idx hInPB
      · by_cases hBrS : idx + 1 = (pref ++ bridge).length
        · have hSNe : suff ≠ [] := List.ne_nil_of_length_pos (by
            simp only [List.length_append] at hBrS hIdx; omega)
          have hPBLenLe : (pref ++ bridge).length ≤ idx + 1 := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right hPBLenLe]
          simp only [hBrS, Nat.sub_self]
          have hPBEnd : (pref ++ bridge)[idx]'(by omega) = exit := by
            rw [List.getElem_append_right (by simp only [List.length_append] at hBrS; omega)]
            have hEqE : idx - pref.length = bridge.length - 1 := by
              simp only [List.length_append] at hBrS; omega
            simp only [hEqE]
            exact isSimplePath_end_getElem hBridgePath hBPos
          have hSHead : suff[0]'(List.length_pos_of_ne_nil hSNe) = suff.head hSNe :=
            (List.head_eq_getElem hSNe).symm
          rw [hPBEnd, hSHead]
          simpa [hSNe] using hExitOk
        · have hSNe : suff ≠ [] := List.ne_nil_of_length_pos (by
            simp only [List.length_append] at hInPB hBrS hIdx; omega)
          have hPBLenLe : (pref ++ bridge).length ≤ idx := by omega
          have hOffLt : (idx - (pref ++ bridge).length) + 1 < suff.length := by
            simp only [List.length_append] at hInPB hBrS hIdx ⊢; omega
          rw [List.getElem_append_right hPBLenLe, List.getElem_append_right (by omega)]
          have hEdgeS := (hSuffPath hSNe).2.2 (idx - (pref ++ bridge).length) hOffLt
          have hIdxEq : idx + 1 - (pref.length + bridge.length) =
              idx - (pref ++ bridge).length + 1 := by
            simp only [List.length_append] at hPBLenLe ⊢; omega
          have hIdxEqL : idx - (pref.length + bridge.length) =
              idx - (pref ++ bridge).length := by simp [List.length_append]
          simpa [hIdxEq, hIdxEqL] using hEdgeS
    refine ⟨lifted, ⟨hLiftNe, hLiftNodup, hLiftAdj⟩, ?_, ?_, ?_⟩
    · by_cases hP : pref = []
      · refine ⟨entry, by simpa [hP] using hEntryOk, ?_⟩
        simp only [lifted, hP, List.nil_append]
        rw [List.head?_append_of_ne_nil _ hBridgePath.1.1]
        exact hBridgePath.2.1
      · obtain ⟨a, haIn, haHead⟩ := hSrc
        have haPref : pref.head? = some a := by
          have hPos : 0 < pref.length := List.length_pos_of_ne_nil hP
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hPos, List.getElem_take]
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by
            simp only [pref, List.length_take] at hPos; omega)] at haHead
          exact haHead
        have haNeU : a ≠ u := (hPrefNoUV a (List.mem_of_head? haPref)).1
        have haSrc : a ∈ srcSet := by
          rcases ((mem_contractSet hUV).mp haIn).2 with haS | ⟨hEq, _⟩
          · exact haS
          · exact absurd hEq haNeU
        refine ⟨a, haSrc, ?_⟩
        simp only [lifted, List.append_assoc]
        rw [List.head?_append_of_ne_nil _ hP]
        exact haPref
    · by_cases hS : suff = []
      · refine ⟨exit, by simpa [hS] using hExitOk, ?_⟩
        simp only [lifted, hS, List.append_nil]
        rw [List.getLast?_append_of_ne_nil _ hBridgePath.1.1]
        exact hBridgePath.2.2
      · obtain ⟨b, hbIn, hbEnd⟩ := hDst
        have hbSuff : suff.getLast? = some b := by
          have hPos : 0 < suff.length := List.length_pos_of_ne_nil hS
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_drop]
          have hEq : uIdx + 1 + (suff.length - 1) = path.length - 1 := by
            simp only [suff, List.length_drop] at hPos ⊢; omega
          simp only [hEq]
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hbEnd
          exact hbEnd
        have hbNeU : b ≠ u := (hSuffNoUV b (List.mem_of_getLast? hbSuff)).1
        have hbDst : b ∈ dstSet := by
          rcases ((mem_contractSet hUV).mp hbIn).2 with hbD | ⟨hEq, _⟩
          · exact hbD
          · exact absurd hEq hbNeU
        refine ⟨b, hbDst, ?_⟩
        simp only [lifted]
        rw [List.getLast?_append_of_ne_nil _ hS]
        exact hbSuff
    · intro w hw
      simp only [lifted, List.mem_append] at hw
      rcases hw with (hwP | hwB) | hwS
      · exact Or.inl (List.mem_of_mem_take hwP)
      · exact Or.inr ⟨huMem, hBridgeUV w hwB⟩
      · exact Or.inl (List.mem_of_mem_drop hwS)

/-- Project a simple path in `G` (between `srcSet` and `dstSet`) into a simple path in
`contractEdge G u v` (between `contractSet u v srcSet` and `contractSet u v dstSet`),
mapping vertices via `v ↦ u`. -/
lemma project_path_to_contractEdge {G : SimpleGraph V} {u v : V} (hAdj : G.Adj u v)
    {srcSet dstSet : Finset V} {path : List V}
    (hPath : IsSimplePath G path)
    (hSrc : ∃ a ∈ srcSet, path.head? = some a)
    (hDst : ∃ b ∈ dstSet, path.getLast? = some b) :
    ∃ proj : List V, IsSimplePath (contractEdge G u v) proj ∧
      (∃ a ∈ contractSet u v srcSet, proj.head? = some a) ∧
      (∃ b ∈ contractSet u v dstSet, proj.getLast? = some b) ∧
      ∀ w ∈ proj, w ∈ path ∨ (w = u ∧ v ∈ path) := by
  have hUV : u ≠ v := G.ne_of_adj hAdj
  let projV : V → V := fun x => if x = v then u else x
  -- Dedup consecutive duplicates of `path.map projV`
  let raw : List V := (path.map projV).dedup
  -- Actually even simpler: remove consecutive `u, u` via `List.destutter (· ≠ ·)`!
  -- Or contract any consecutive `u, u` by noticing `u` and `v` can appear at most once in `path`!
  let mapped := path.map projV
  -- Build a walk in `contractEdge G u v` by removing any consecutive duplicate `(u, u)`:
  have hWalkBuild : ∀ (lst : List V) (hLst : lst ≠ []),
      (∀ (idx : ℕ) (hIdx : idx + 1 < lst.length), G.Adj lst[idx] lst[idx + 1]) →
      ∃ walk : List V, walk ≠ [] ∧
        walk.head? = some (projV (lst.head hLst)) ∧
        walk.getLast? = some (projV (lst.getLast hLst)) ∧
        (∀ (idx : ℕ) (hIdx : idx + 1 < walk.length),
          (contractEdge G u v).Adj walk[idx] walk[idx + 1]) ∧
        (∀ w ∈ walk, ∃ x ∈ lst, projV x = w) := by
    intro lst
    induction lst with
    | nil => intro h; exact absurd rfl h
    | cons hd tl ih =>
      intro _ hAdjLst
      cases tl with
      | nil =>
        refine ⟨[projV hd], by simp, rfl, rfl, ?_, fun w hw => ?_⟩
        · intro idx hIdx; simp at hIdx
        · exact ⟨hd, List.mem_cons_self, (List.mem_singleton.mp hw).symm⟩
      | cons succV rest =>
        have hTailAdj : ∀ (idx : ℕ) (hIdx : idx + 1 < (succV :: rest).length),
            G.Adj (succV :: rest)[idx] (succV :: rest)[idx + 1] := by
          intro idx hIdx
          have hAdjS := hAdjLst (idx + 1) (by simpa using hIdx)
          simpa only [List.getElem_cons_succ] using hAdjS
        obtain ⟨walk, hWNe, hWHead, hWEnd, hWAdj, hWSub⟩ := ih (by simp) hTailAdj
        have hEdge : G.Adj hd succV := by simpa using hAdjLst 0 (by simp)
        by_cases hSame : projV hd = projV succV
        · refine ⟨walk, hWNe, ?_, hWEnd, hWAdj, fun w hw => ?_⟩
          · simpa [hSame] using hWHead
          · obtain ⟨x, hx, rfl⟩ := hWSub w hw
            exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩
        · have hCAdj : (contractEdge G u v).Adj (projV hd) (projV succV) := by
            refine ⟨hSame, ?_, ?_, ?_⟩
            · simp only [projV]; split_ifs <;> assumption
            · simp only [projV]; split_ifs <;> assumption
            · by_cases hHdU : projV hd = u
              · refine Or.inr (Or.inl ⟨hHdU, fun h => hSame (hHdU.trans h.symm), ?_⟩)
                have hSuccNotV : succV ≠ v := by
                  intro hEq; apply hSame; simp [projV, hEq, hHdU]
                have hProjSucc : projV succV = succV := by simp [projV, hSuccNotV]
                rw [hProjSucc]
                by_cases hHdV : hd = v
                · exact Or.inr (hHdV ▸ hEdge)
                · have hEqU : hd = u := by simpa [projV, hHdV] using hHdU
                  exact Or.inl (hEqU ▸ hEdge)
              · by_cases hSuccU : projV succV = u
                · refine Or.inr (Or.inr ⟨hSuccU, hHdU, ?_⟩)
                  have hHdNotV : hd ≠ v := by
                    intro hEq; apply hHdU; simp [projV, hEq]
                  have hProjHd : projV hd = hd := by simp [projV, hHdNotV]
                  rw [hProjHd]
                  by_cases hSuccV : succV = v
                  · exact Or.inr (SimpleGraph.Adj.symm (hSuccV ▸ hEdge))
                  · have hEqU : succV = u := by simpa [projV, hSuccV] using hSuccU
                    exact Or.inl (SimpleGraph.Adj.symm (hEqU ▸ hEdge))
                · refine Or.inl ⟨hHdU, hSuccU, ?_⟩
                  have hHdNotV : hd ≠ v := fun h => hHdU (by simp [projV, h])
                  have hSuccNotV : succV ≠ v := fun h => hSuccU (by simp [projV, h])
                  simpa [projV, hHdNotV, hSuccNotV] using hEdge
          refine ⟨projV hd :: walk, by simp, rfl, ?_, ?_, fun w hw => ?_⟩
          · cases walk with
            | nil => exact absurd rfl hWNe
            | cons wh wt => simpa using hWEnd
          · intro idx hIdx
            cases idx with
            | zero =>
              have hPos := List.length_pos_of_ne_nil hWNe
              have hGet : walk[0]'hPos = projV succV := by
                rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hPos] at hWHead
                exact Option.some.inj hWHead
              simpa [hGet] using hCAdj
            | succ k => simpa using hWAdj k (by simpa using hIdx)
          · rcases List.mem_cons.mp hw with rfl | hwW
            · exact ⟨hd, List.mem_cons_self, rfl⟩
            · obtain ⟨x, hx, rfl⟩ := hWSub w hwW
              exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩
  obtain ⟨walk, hWNe, hWHead, hWEnd, hWAdj, hWSub⟩ := hWalkBuild path hPath.1 hPath.2.2
  obtain ⟨a, haSrc, haHead⟩ := hSrc
  obtain ⟨b, hbDst, hbEnd⟩ := hDst
  have hHeadEq : path.head hPath.1 = a := by
    rw [List.head?_eq_some_head hPath.1] at haHead
    exact Option.some.inj haHead
  have hEndEq : path.getLast hPath.1 = b := by
    rw [List.getLast?_eq_some_getLast hPath.1] at hbEnd
    exact Option.some.inj hbEnd
  rw [hHeadEq] at hWHead
  rw [hEndEq] at hWEnd
  obtain ⟨proj, hProj, hProjSub⟩ :=
    exists_simplePath_of_walk walk hWNe hWHead hWEnd hWAdj
  refine ⟨proj, hProj.1, ?_, ?_, ?_⟩
  · refine ⟨projV a, ?_, hProj.2.1⟩
    rw [mem_contractSet hUV]
    by_cases haV : a = v
    · subst haV; simp [projV, hUV, haSrc]
    · simp [projV, haV, haSrc]
  · refine ⟨projV b, ?_, hProj.2.2⟩
    rw [mem_contractSet hUV]
    by_cases hbV : b = v
    · subst hbV; simp [projV, hUV, hbDst]
    · simp [projV, hbV, hbDst]
  · intro w hw
    obtain ⟨x, hxPath, rfl⟩ := hWSub w (hProjSub w hw)
    by_cases hxV : x = v
    · subst hxV; exact Or.inr ⟨by simp [projV], hxPath⟩
    · exact Or.inl (by simpa [projV, hxV] using hxPath)

/-- Subgraph keeping only edges of `G` with at least one endpoint in `sideSet` and both endpoints
in `sideSet ∪ cutSet`. -/
def sideGraph (G : SimpleGraph V) (sideSet cutSet : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ((a ∈ sideSet ∧ b ∈ sideSet ∪ cutSet) ∨ (b ∈ sideSet ∧ a ∈ sideSet ∪ cutSet))
  symm := ⟨fun _ _ ⟨hAdj, hOr⟩ => ⟨SimpleGraph.Adj.symm hAdj, hOr.symm⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

lemma adjPairCount_sideGraph_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {sideSet cutSet : Finset V} (hDisj : Disjoint sideSet cutSet)
    {u v : V} (hAdj : G.Adj u v) (huCut : u ∈ cutSet) (hvCut : v ∈ cutSet)
    [DecidableRel (sideGraph G sideSet cutSet).Adj] :
    adjPairCount (sideGraph G sideSet cutSet) < adjPairCount G := by
  unfold adjPairCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨(u, v), by simp [hAdj], ?_⟩
    intro hIn
    rw [Finset.mem_filter] at hIn
    rcases hIn.2.2 with ⟨hUS, _⟩ | ⟨hVS, _⟩
    · exact Finset.disjoint_left.mp hDisj hUS huCut
    · exact Finset.disjoint_left.mp hDisj hVS hvCut
  · intro pair hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2.1⟩

/-- Undirected Menger's Theorem on finite simple graphs (by strong induction on `adjPairCount G`). -/
theorem menger_vertex_disjoint_paths :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (srcSet dstSet : Finset V) (width : ℕ),
      (∀ sep : Finset V, IsSeparator G srcSet dstSet sep → width ≤ sep.card) →
      ∃ paths : Fin width → List V,
        (∀ idx, IsSimplePath G (paths idx) ∧
          (∃ a ∈ srcSet, (paths idx).head? = some a) ∧
          (∃ b ∈ dstSet, (paths idx).getLast? = some b)) ∧
        (∀ idxA idxB, idxA ≠ idxB → ∀ v, v ∈ paths idxA → v ∉ paths idxB) := by
  have hMain : ∀ (count : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj], adjPairCount G = count →
      ∀ (srcSet dstSet : Finset V) (width : ℕ),
        (∀ sep : Finset V, IsSeparator G srcSet dstSet sep → width ≤ sep.card) →
        ∃ paths : Fin width → List V,
          (∀ idx, IsSimplePath G (paths idx) ∧
            (∃ a ∈ srcSet, (paths idx).head? = some a) ∧
            (∃ b ∈ dstSet, (paths idx).getLast? = some b)) ∧
          (∀ idxA idxB, idxA ≠ idxB → ∀ v, v ∈ paths idxA → v ∉ paths idxB) := by
    intro count
    induction count using Nat.strong_induction_on with
    | h count ih =>
      intro G _ hCnt srcSet dstSet width hMinSep
      classical
      by_cases hHasEdge : ∃ u v : V, G.Adj u v
      · obtain ⟨u, v, hAdjUV⟩ := hHasEdge
        let Gc := contractEdge G u v
        let srcC := contractSet u v srcSet
        let dstC := contractSet u v dstSet
        have hUV : u ≠ v := G.ne_of_adj hAdjUV
        have hCntLt : adjPairCount Gc < count := by
          rw [← hCnt]; exact adjPairCount_contractEdge_lt hAdjUV
        by_cases hSepGc : ∀ sepC : Finset V, IsSeparator Gc srcC dstC sepC → width ≤ sepC.card
        · -- Lift `width` vertex-disjoint paths from `Gc = G / uv` to `G`
          obtain ⟨pathsC, hPathsC, hDisjC⟩ := ih (adjPairCount Gc) hCntLt Gc rfl srcC dstC width hSepGc
          have hLiftEx : ∀ idx : Fin width, ∃ lifted : List V,
              IsSimplePath G lifted ∧
              (∃ a ∈ srcSet, lifted.head? = some a) ∧
              (∃ b ∈ dstSet, lifted.getLast? = some b) ∧
              (∀ w ∈ lifted, w ∈ pathsC idx ∨ (u ∈ pathsC idx ∧ (w = u ∨ w = v))) :=
            fun idx => lift_path_of_contractEdge hAdjUV (hPathsC idx).1 (hPathsC idx).2.1 (hPathsC idx).2.2
          choose pathsG hPathsG using hLiftEx
          refine ⟨pathsG, fun idx => ⟨(hPathsG idx).1, (hPathsG idx).2.1, (hPathsG idx).2.2.1⟩, ?_⟩
          intro idxA idxB hNe w hwA hwB
          have hNoV : ∀ idx : Fin width, v ∉ pathsC idx :=
            fun idx => not_mem_contractEdge_right hUV (hPathsC idx).1 (hPathsC idx).2.1
          rcases (hPathsG idxA).2.2.2 w hwA with hwCA | ⟨huA, hWA⟩ <;>
          rcases (hPathsG idxB).2.2.2 w hwB with hwCB | ⟨huB, hWB⟩
          · exact hDisjC idxA idxB hNe w hwCA hwCB
          · rcases hWB with hEqU | hEqV
            · exact hDisjC idxA idxB hNe u (hEqU ▸ hwCA) huB
            · exact hNoV idxA (hEqV ▸ hwCA)
          · rcases hWA with hEqU | hEqV
            · exact hDisjC idxA idxB hNe u huA (hEqU ▸ hwCB)
            · exact hNoV idxB (hEqV ▸ hwCB)
          · rcases hWA with hAU | hAV <;> rcases hWB with hBU | hBV
            · exact hDisjC idxA idxB hNe u huA huB
            · exact hUV (hAU.symm.trans hBV)
            · exact hUV (hBU.symm.trans hAV)
            · exact hDisjC idxA idxB hNe u huA huB
        · -- `Gc` has a small separator `sepC` of size `< width`; expand to a `width`-separator `cutZ`
          push Not at hSepGc
          obtain ⟨sepC, hSepIs, hSepLt⟩ := hSepGc
          let cutZ := insert u (insert v sepC)
          have huInSepC : u ∈ sepC := by
            by_contra huNot
            have hSepG : IsSeparator G srcSet dstSet (sepC.erase v) := by
              intro p hp hS hD
              obtain ⟨proj, hProj, hPS, hPD, hPSub⟩ := project_path_to_contractEdge hAdjUV hp hS hD
              obtain ⟨w, hwProj, hwSep⟩ := hSepIs proj hProj hPS hPD
              have hwNeU : w ≠ u := fun h => huNot (h ▸ hwSep)
              have hwNeV : w ≠ v := fun hEq =>
                not_mem_contractEdge_right hUV hProj hPS (hEq ▸ hwProj)
              rcases hPSub w hwProj with hwP | ⟨hWU, _⟩
              · exact ⟨w, hwP, Finset.mem_erase.mpr ⟨hwNeV, hwSep⟩⟩
              · exact absurd hWU hwNeU
            have hGe := hMinSep (sepC.erase v) hSepG
            have hLe := Finset.card_erase_le (s := sepC) (a := v)
            omega
          have hCutSep : IsSeparator G srcSet dstSet cutZ := by
            intro p hp hS hD
            obtain ⟨proj, hProj, hPS, hPD, hPSub⟩ := project_path_to_contractEdge hAdjUV hp hS hD
            obtain ⟨w, hwProj, hwSep⟩ := hSepIs proj hProj hPS hPD
            rcases hPSub w hwProj with hwP | ⟨rfl, hvP⟩
            · exact ⟨w, hwP, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwSep)⟩
            · exact ⟨v, hvP, Finset.mem_insert_of_mem (Finset.mem_insert_self v sepC)⟩
          have hCutCardGe : width ≤ cutZ.card := hMinSep cutZ hCutSep
          have hCutCardLe : cutZ.card ≤ sepC.card + 1 := by
            have hEq : cutZ = insert v sepC := by
              ext x
              simp only [cutZ, Finset.mem_insert]
              constructor
              · rintro (rfl | rfl | hx)
                · exact Or.inr huInSepC
                · exact Or.inl rfl
                · exact Or.inr hx
              · rintro (rfl | hx)
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr hx)
            rw [hEq]
            exact Finset.card_insert_le v sepC
          have hCutCard : cutZ.card = width := by omega
          -- Split `V \ cutZ` into `sideSrc` (reachable from `srcSet \ cutZ` in `G - cutZ`)
          -- and `sideDst` (reachable from `dstSet \ cutZ` in `G - cutZ`)
          let rest := Finset.univ \ cutZ
          let sideSrc := rest.filter (fun w => ∃ a ∈ srcSet \ cutZ, ∃ p : List V,
            PathInSubgraph G rest p ∧ p.head? = some a ∧ p.getLast? = some w)
          let sideDst := rest.filter (fun w => ∃ b ∈ dstSet \ cutZ, ∃ p : List V,
            PathInSubgraph G rest p ∧ p.head? = some b ∧ p.getLast? = some w)
          have hSideSrcDisjCut : Disjoint sideSrc cutZ :=
            Finset.disjoint_of_subset_left (Finset.filter_subset _ _) Finset.sdiff_disjoint
          have hSideDstDisjCut : Disjoint sideDst cutZ :=
            Finset.disjoint_of_subset_left (Finset.filter_subset _ _) Finset.sdiff_disjoint
          have hSidesDisj : Disjoint sideSrc sideDst := by
            rw [Finset.disjoint_left]
            intro w hwS hwD
            rw [Finset.mem_filter] at hwS hwD
            obtain ⟨_, a, haS, pA, hpA, hHA, hEA⟩ := hwS
            obtain ⟨_, b, hbD, pB, hpB, hHB, hEB⟩ := hwD
            obtain ⟨p, hp, hSub⟩ :=
              exists_simplePath_trans ⟨hpA.1, hHA, hEA⟩ (isSimplePathBetween_reverse ⟨hpB.1, hHB, hEB⟩)
            obtain ⟨z, hzP, hzCut⟩ :=
              hCutSep p hp.1 ⟨a, (Finset.mem_sdiff.mp haS).1, hp.2.1⟩
                ⟨b, (Finset.mem_sdiff.mp hbD).1, hp.2.2⟩
            rcases hSub z hzP with hzA | hzB
            · exact (Finset.mem_sdiff.mp (hpA.2 z hzA)).2 hzCut
            · exact (Finset.mem_sdiff.mp (hpB.2 z (List.mem_reverse.mp hzB))).2 hzCut
          let gSrc := sideGraph G sideSrc cutZ
          let gDst := sideGraph G sideDst cutZ
          have huCut : u ∈ cutZ := Finset.mem_insert_self u _
          have hvCut : v ∈ cutZ := Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
          have hCntSrc : adjPairCount gSrc < count := by
            rw [← hCnt]; exact adjPairCount_sideGraph_lt hSideSrcDisjCut hAdjUV huCut hvCut
          have hCntDst : adjPairCount gDst < count := by
            rw [← hCnt]; exact adjPairCount_sideGraph_lt hSideDstDisjCut hAdjUV huCut hvCut
          have hSepSrc : ∀ sep : Finset V, IsSeparator gSrc srcSet cutZ sep → width ≤ sep.card := by
            intro sep hSep
            apply hMinSep sep
            intro p hp hS hD
            obtain ⟨z, hzP, hzCut⟩ := hCutSep p hp hS hD
            -- Take the minimal index `hitIdx` where `p[hitIdx] ∈ cutZ`
            have hHitEx : ∃ k : ℕ, ∃ hk : k < p.length, p[k]'hk ∈ cutZ := by
              obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hzP
              exact ⟨k, hk, hEq ▸ hzCut⟩
            let hitIdx := Nat.find hHitEx
            have hHitSpec : ∃ hk : hitIdx < p.length, p[hitIdx]'hk ∈ cutZ := Nat.find_spec hHitEx
            obtain ⟨hHitLt, hHitCut⟩ := hHitSpec
            have hBeforeNotCut : ∀ (j : ℕ) (hj : j < hitIdx), p[j]'(by omega) ∉ cutZ := by
              intro j hj hIn
              exact Nat.find_min hHitEx hj ⟨by omega, hIn⟩
            let pref := subpath p 0 hitIdx
            have hPrefP := isSimplePathBetween_subpath hp (Nat.zero_le _) hHitLt
            have hPrefLen : pref.length = hitIdx + 1 := by
              simpa [pref] using subpath_length (Nat.zero_le hitIdx) hHitLt
            obtain ⟨a, haSrc, haHead⟩ := hS
            have hPStart : p[0]'(by omega) = a := by
              rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at haHead
              exact Option.some.inj haHead
            have hPrefInGSrc : IsSimplePath gSrc pref := by
              refine ⟨hPrefP.1.1, hPrefP.1.2.1, ?_⟩
              intro j hj
              have hLinkAdj := hPrefP.1.2.2 j hj
              have hjLt : j < hitIdx := by omega
              have hGetA : pref[j]'(by omega) = p[j]'(by omega) := by
                simpa [pref] using subpath_getElem (path := p) (lo := 0) (hi := hitIdx) (idx := j)
                  (by simpa [pref] using (show j < pref.length by omega))
              have hGetB : pref[j + 1]'hj = p[j + 1]'(by omega) := by
                simpa [pref] using subpath_getElem (path := p) (lo := 0) (hi := hitIdx) (idx := j + 1)
                  (by simpa [pref] using hj)
              rw [hGetA, hGetB] at hLinkAdj ⊢
              have hAInSide : p[j]'(by omega) ∈ sideSrc := by
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hBeforeNotCut j hjLt⟩,
                  a, Finset.mem_sdiff.mpr ⟨haSrc, by rw [← hPStart]; exact hBeforeNotCut 0 (by omega)⟩,
                  subpath p 0 j, ?_, ?_, ?_⟩
                · refine ⟨(isSimplePathBetween_subpath hp (Nat.zero_le j) (by omega)).1, fun x hx => ?_⟩
                  obtain ⟨m, hm, hxm⟩ := List.getElem_of_mem hx
                  rw [subpath_getElem hm] at hxm
                  have hmLen : (subpath p 0 j).length = j + 1 := by
                    simpa using subpath_length (Nat.zero_le j) (by omega)
                  rw [← hxm]
                  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hBeforeNotCut (0 + m) (by omega)⟩
                · simpa [hPStart] using (isSimplePathBetween_subpath hp (Nat.zero_le j) (by omega)).2.1
                · exact (isSimplePathBetween_subpath hp (Nat.zero_le j) (by omega)).2.2
              have hBInUnion : p[j + 1]'(by omega) ∈ sideSrc ∪ cutZ := by
                by_cases hEqHit : j + 1 = hitIdx
                · exact Finset.mem_union_right _ (by simpa [hEqHit] using hHitCut)
                · apply Finset.mem_union_left
                  rw [Finset.mem_filter]
                  refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hBeforeNotCut (j + 1) (by omega)⟩,
                    a, Finset.mem_sdiff.mpr ⟨haSrc, by rw [← hPStart]; exact hBeforeNotCut 0 (by omega)⟩,
                    subpath p 0 (j + 1), ?_, ?_, ?_⟩
                  · refine ⟨(isSimplePathBetween_subpath hp (Nat.zero_le (j + 1)) (by omega)).1,
                      fun x hx => ?_⟩
                    obtain ⟨m, hm, hxm⟩ := List.getElem_of_mem hx
                    rw [subpath_getElem hm] at hxm
                    have hmLen : (subpath p 0 (j + 1)).length = (j + 1) + 1 := by
                      simpa using subpath_length (Nat.zero_le (j + 1)) (by omega)
                    rw [← hxm]
                    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hBeforeNotCut (0 + m) (by omega)⟩
                  · simpa [hPStart] using
                      (isSimplePathBetween_subpath hp (Nat.zero_le (j + 1)) (by omega)).2.1
                  · exact (isSimplePathBetween_subpath hp (Nat.zero_le (j + 1)) (by omega)).2.2
              exact ⟨hLinkAdj, Or.inl ⟨hAInSide, hBInUnion⟩⟩
            obtain ⟨w, hwPref, hwSep⟩ :=
              hSep pref hPrefInGSrc ⟨a, haSrc, by simpa [hPStart] using hPrefP.2.1⟩
                ⟨p[hitIdx]'hHitLt, hHitCut, hPrefP.2.2⟩
            exact ⟨w, subpath_mem hwPref, hwSep⟩
          have hSepDst : ∀ sep : Finset V, IsSeparator gDst dstSet cutZ sep → width ≤ sep.card := by
            intro sep hSep
            apply hMinSep sep
            intro p hp hS hD
            obtain ⟨a, haSrc, haHead⟩ := hS
            obtain ⟨b, hbDst, hbEnd⟩ := hD
            let revPath := p.reverse
            have hRevLen : revPath.length = p.length := List.length_reverse
            have hpRev : IsSimplePathBetween G b a revPath :=
              isSimplePathBetween_reverse ⟨hp, haHead, hbEnd⟩
            obtain ⟨z, hzP, hzCut⟩ := hCutSep p hp ⟨a, haSrc, haHead⟩ ⟨b, hbDst, hbEnd⟩
            have hzRev : z ∈ revPath := List.mem_reverse.mpr hzP
            have hHitEx : ∃ k : ℕ, ∃ hk : k < revPath.length, revPath[k]'hk ∈ cutZ := by
              obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hzRev
              exact ⟨k, hk, hEq ▸ hzCut⟩
            let hitIdx := Nat.find hHitEx
            obtain ⟨hHitLt, hHitCut⟩ := Nat.find_spec hHitEx
            have hBeforeNotCut : ∀ (j : ℕ) (hj : j < hitIdx), revPath[j]'(by omega) ∉ cutZ := by
              intro j hj hIn
              exact Nat.find_min hHitEx hj ⟨by omega, hIn⟩
            let pref := subpath revPath 0 hitIdx
            have hPrefP := isSimplePathBetween_subpath hpRev.1 (Nat.zero_le _) hHitLt
            have hPrefLen : pref.length = hitIdx + 1 := by
              simpa [pref] using subpath_length (Nat.zero_le hitIdx) hHitLt
            have hPRStart : revPath[0]'(by omega) = b := isSimplePath_head_getElem hpRev (by omega)
            have hPrefInGDst : IsSimplePath gDst pref := by
              refine ⟨hPrefP.1.1, hPrefP.1.2.1, ?_⟩
              intro j hj
              have hLinkAdj := hPrefP.1.2.2 j hj
              have hjLt : j < hitIdx := by omega
              have hGetA : pref[j]'(by omega) = revPath[j]'(by omega) := by
                simpa [pref] using subpath_getElem (path := revPath) (lo := 0) (hi := hitIdx) (idx := j)
                  (by simpa [pref] using (show j < pref.length by omega))
              have hGetB : pref[j + 1]'hj = revPath[j + 1]'(by omega) := by
                simpa [pref] using subpath_getElem (path := revPath) (lo := 0) (hi := hitIdx) (idx := j + 1)
                  (by simpa [pref] using hj)
              rw [hGetA, hGetB] at hLinkAdj ⊢
              have hAInSide : revPath[j]'(by omega) ∈ sideDst := by
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hBeforeNotCut j hjLt⟩,
                  b, Finset.mem_sdiff.mpr ⟨hbDst, by rw [← hPRStart]; exact hBeforeNotCut 0 (by omega)⟩,
                  subpath revPath 0 j, ?_, ?_, ?_⟩
                · refine ⟨(isSimplePathBetween_subpath hpRev.1 (Nat.zero_le j) (by omega)).1,
                    fun x hx => ?_⟩
                  obtain ⟨m, hm, hxm⟩ := List.getElem_of_mem hx
                  rw [subpath_getElem hm] at hxm
                  have hmLen : (subpath revPath 0 j).length = j + 1 := by
                    simpa using subpath_length (Nat.zero_le j) (by omega)
                  rw [← hxm]
                  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hBeforeNotCut (0 + m) (by omega)⟩
                · have hSubH := (isSimplePathBetween_subpath hpRev.1 (Nat.zero_le j) (by omega)).2.1
                  rwa [hPRStart] at hSubH
                · exact (isSimplePathBetween_subpath hpRev.1 (Nat.zero_le j) (by omega)).2.2
              have hBInUnion : revPath[j + 1]'(by omega) ∈ sideDst ∪ cutZ := by
                by_cases hEqHit : j + 1 = hitIdx
                · exact Finset.mem_union_right _ (by simpa [hEqHit] using hHitCut)
                · apply Finset.mem_union_left
                  rw [Finset.mem_filter]
                  refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hBeforeNotCut (j + 1) (by omega)⟩,
                    b, Finset.mem_sdiff.mpr ⟨hbDst, by rw [← hPRStart]; exact hBeforeNotCut 0 (by omega)⟩,
                    subpath revPath 0 (j + 1), ?_, ?_, ?_⟩
                  · refine ⟨(isSimplePathBetween_subpath hpRev.1 (Nat.zero_le (j + 1)) (by omega)).1,
                      fun x hx => ?_⟩
                    obtain ⟨m, hm, hxm⟩ := List.getElem_of_mem hx
                    rw [subpath_getElem hm] at hxm
                    have hmLen : (subpath revPath 0 (j + 1)).length = (j + 1) + 1 := by
                      simpa using subpath_length (Nat.zero_le (j + 1)) (by omega)
                    rw [← hxm]
                    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hBeforeNotCut (0 + m) (by omega)⟩
                  · have hSubH := (isSimplePathBetween_subpath hpRev.1 (Nat.zero_le (j + 1)) (by omega)).2.1
                    rwa [hPRStart] at hSubH
                  · exact (isSimplePathBetween_subpath hpRev.1 (Nat.zero_le (j + 1)) (by omega)).2.2
              exact ⟨hLinkAdj, Or.inl ⟨hAInSide, hBInUnion⟩⟩
            have hPrefHead : pref.head? = some b := by
              have hH := hPrefP.2.1
              rwa [hPRStart] at hH
            obtain ⟨w, hwPref, hwSep⟩ :=
              hSep pref hPrefInGDst ⟨b, hbDst, hPrefHead⟩
                ⟨revPath[hitIdx]'hHitLt, hHitCut, hPrefP.2.2⟩
            exact ⟨w, List.mem_reverse.mp (subpath_mem hwPref), hwSep⟩
          obtain ⟨pathsSrc, hPSrc, hDisjSrc⟩ :=
            ih (adjPairCount gSrc) hCntSrc gSrc rfl srcSet cutZ width hSepSrc
          obtain ⟨pathsDst, hPDst, hDisjDst⟩ :=
            ih (adjPairCount gDst) hCntDst gDst rfl dstSet cutZ width hSepDst
          -- Trim each `pathsSrc idx` and `pathsDst idx` to its initial hit of `cutZ`
          have hTrim : ∀ (H : SimpleGraph V) (side : Finset V) (endSet : Finset V)
              (hSideDisj : Disjoint side cutZ) (p : List V),
              IsSimplePath (sideGraph G side cutZ) p →
              (∃ a ∈ endSet, p.head? = some a) →
              (∃ z ∈ cutZ, p.getLast? = some z) →
              ∃ q : List V, IsSimplePath G q ∧
                (∃ a ∈ endSet, q.head? = some a) ∧
                (∃ z ∈ cutZ, q.getLast? = some z) ∧
                (∀ w ∈ q, w ∈ p) ∧
                (∀ (k : ℕ) (hk : k + 1 < q.length), q[k]'(by omega) ∈ side) := by
            intro _ side endSet hSDisj p hp hE hZ
            obtain ⟨z, hzCut, hzEnd⟩ := hZ
            have hzMem : z ∈ p := by
              have hPos := isSimplePath_length_pos hp
              rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hzEnd
              exact Option.some.inj hzEnd ▸ List.getElem_mem (by omega)
            have hHitEx : ∃ k : ℕ, ∃ hk : k < p.length, p[k]'hk ∈ cutZ := by
              obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hzMem
              exact ⟨k, hk, hEq ▸ hzCut⟩
            let hit := Nat.find hHitEx
            obtain ⟨hHitLt, hHitCut⟩ := Nat.find_spec hHitEx
            let q := subpath p 0 hit
            have hQ := isSimplePathBetween_subpath hp (Nat.zero_le _) hHitLt
            have hQLen : q.length = hit + 1 := by
              simpa [q] using subpath_length (Nat.zero_le hit) hHitLt
            have hQG : IsSimplePath G q :=
              ⟨hQ.1.1, hQ.1.2.1, fun j hj => (hQ.1.2.2 j hj).1⟩
            refine ⟨q, hQG, ?_, ⟨p[hit]'hHitLt, hHitCut, hQ.2.2⟩, fun w hw => subpath_mem hw, ?_⟩
            · obtain ⟨a, haE, haH⟩ := hE
              have hPStart : p[0]'(by omega) = a := by
                rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at haH
                exact Option.some.inj haH
              exact ⟨a, haE, by simpa [hPStart] using hQ.2.1⟩
            · intro k hk
              have hkLt : k < hit := by omega
              have hNotCut : p[k]'(by omega) ∉ cutZ := fun hIn =>
                Nat.find_min hHitEx hkLt ⟨by omega, hIn⟩
              have hLinkAdj := hp.2.2 k (by omega)
              have hGetQ : q[k]'(by omega) = p[k]'(by omega) := by
                simpa [q] using subpath_getElem (path := p) (lo := 0) (hi := hit) (idx := k)
                  (by simpa [q] using (show k < q.length by omega))
              rw [hGetQ]
              rcases hLinkAdj.2 with ⟨hInSide, _⟩ | ⟨_, hInUnion⟩
              · exact hInSide
              · rcases Finset.mem_union.mp hInUnion with hInSide | hInCut
                · exact hInSide
                · exact absurd hInCut hNotCut
          have hTrimSrc : ∀ idx : Fin width, ∃ q : List V, IsSimplePath G q ∧
              (∃ a ∈ srcSet, q.head? = some a) ∧
              (∃ z ∈ cutZ, q.getLast? = some z) ∧
              (∀ w ∈ q, w ∈ pathsSrc idx) ∧
              (∀ (k : ℕ) (hk : k + 1 < q.length), q[k]'(by omega) ∈ sideSrc) :=
            fun idx => hTrim gSrc sideSrc srcSet hSideSrcDisjCut (pathsSrc idx)
              (hPSrc idx).1 (hPSrc idx).2.1 (hPSrc idx).2.2
          have hTrimDst : ∀ idx : Fin width, ∃ q : List V, IsSimplePath G q ∧
              (∃ b ∈ dstSet, q.head? = some b) ∧
              (∃ z ∈ cutZ, q.getLast? = some z) ∧
              (∀ w ∈ q, w ∈ pathsDst idx) ∧
              (∀ (k : ℕ) (hk : k + 1 < q.length), q[k]'(by omega) ∈ sideDst) :=
            fun idx => hTrim gDst sideDst dstSet hSideDstDisjCut (pathsDst idx)
              (hPDst idx).1 (hPDst idx).2.1 (hPDst idx).2.2
          choose qSrc hQSrc using hTrimSrc
          choose qDst hQDst using hTrimDst
          -- Endpoints of `qSrc` and `qDst` in `cutZ` are injective maps `Fin width → cutZ`,
          -- hence bijections since `cutZ.card = width`!
          let endSrc : Fin width → V := fun idx => (hQSrc idx).2.2.1.choose
          let endDst : Fin width → V := fun idx => (hQDst idx).2.2.1.choose
          have hEndSrcMem : ∀ idx, endSrc idx ∈ cutZ := fun idx => (hQSrc idx).2.2.1.choose_spec.1
          have hEndSrcEq : ∀ idx, (qSrc idx).getLast? = some (endSrc idx) :=
            fun idx => (hQSrc idx).2.2.1.choose_spec.2
          have hEndDstMem : ∀ idx, endDst idx ∈ cutZ := fun idx => (hQDst idx).2.2.1.choose_spec.1
          have hEndDstEq : ∀ idx, (qDst idx).getLast? = some (endDst idx) :=
            fun idx => (hQDst idx).2.2.1.choose_spec.2
          have hEndDstInj : Function.Injective endDst := by
            intro iA iB hEq
            by_contra hNe
            have hMemA : endDst iA ∈ pathsDst iA :=
              (hQDst iA).2.2.2.1 _ (List.mem_of_getLast? (hEndDstEq iA))
            have hMemB : endDst iA ∈ pathsDst iB :=
              (hQDst iB).2.2.2.1 _ (List.mem_of_getLast? (hEq ▸ hEndDstEq iB))
            exact hDisjDst iA iB hNe _ hMemA hMemB
          have hEndDstSurj : ∀ z ∈ cutZ, ∃ j : Fin width, endDst j = z := by
            have hImgEq : Finset.univ.image endDst = cutZ := by
              apply Finset.eq_of_subset_of_card_le
              · intro z hz
                obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
                exact hEndDstMem j
              · rw [Finset.card_image_of_injective _ hEndDstInj, Finset.card_fin, hCutCard]
            intro z hz
            rw [← hImgEq] at hz
            obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hz
            exact ⟨j, hEq⟩
          choose matchIdx hMatchEq using fun idx => hEndDstSurj (endSrc idx) (hEndSrcMem idx)
          have hEndSrcInj : Function.Injective endSrc := by
            intro iA iB hEq
            by_contra hNe
            have hMemA : endSrc iA ∈ pathsSrc iA :=
              (hQSrc iA).2.2.2.1 _ (List.mem_of_getLast? (hEndSrcEq iA))
            have hMemB : endSrc iA ∈ pathsSrc iB :=
              (hQSrc iB).2.2.2.1 _ (List.mem_of_getLast? (hEq ▸ hEndSrcEq iB))
            exact hDisjSrc iA iB hNe _ hMemA hMemB
          have hMatchInj : Function.Injective matchIdx := by
            intro iA iB hEq
            apply hEndSrcInj
            rw [← hMatchEq iA, ← hMatchEq iB, hEq]
          -- Glue `qSrc idx` and `(qDst (matchIdx idx)).reverse` at `endSrc idx`!
          let glued : Fin width → List V := fun idx =>
            qSrc idx ++ (qDst (matchIdx idx)).reverse.tail
          have hMeetGlue : ∀ idx v, v ∈ qSrc idx → v ∈ (qDst (matchIdx idx)).reverse →
              v = endSrc idx := by
            intro idx v hvS hvD
            have hvD' : v ∈ qDst (matchIdx idx) := List.mem_reverse.mp hvD
            obtain ⟨kS, hkS, hvEqS⟩ := List.getElem_of_mem hvS
            by_cases hAtEndS : kS + 1 < (qSrc idx).length
            · have hvSideS : v ∈ sideSrc := hvEqS ▸ (hQSrc idx).2.2.2.2 kS hAtEndS
              obtain ⟨kD, hkD, hvEqD⟩ := List.getElem_of_mem hvD'
              by_cases hAtEndD : kD + 1 < (qDst (matchIdx idx)).length
              · have hvSideD : v ∈ sideDst := hvEqD ▸ (hQDst (matchIdx idx)).2.2.2.2 kD hAtEndD
                exact absurd hvSideD (Finset.disjoint_left.mp hSidesDisj hvSideS)
              · have hEndD : (qDst (matchIdx idx))[kD]'hkD = endSrc idx := by
                  have hPos := isSimplePath_length_pos (hQDst (matchIdx idx)).1
                  have hEqK : kD = (qDst (matchIdx idx)).length - 1 := by omega
                  have hTipEnd := hEndDstEq (matchIdx idx)
                  rw [hMatchEq idx, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
                    at hTipEnd
                  simpa [hEqK] using Option.some.inj hTipEnd
                have hvCut : v ∈ cutZ := hvEqD ▸ hEndD ▸ hEndSrcMem idx
                exact absurd hvCut (Finset.disjoint_left.mp hSideSrcDisjCut hvSideS)
            · have hPos := isSimplePath_length_pos (hQSrc idx).1
              have hEqK : kS = (qSrc idx).length - 1 := by omega
              have hTipEnd := hEndSrcEq idx
              rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hTipEnd
              simpa [← hvEqS, hEqK] using Option.some.inj hTipEnd
          have hGluePath : ∀ idx, IsSimplePath G (glued idx) ∧
              (∃ a ∈ srcSet, (glued idx).head? = some a) ∧
              (∃ b ∈ dstSet, (glued idx).getLast? = some b) := by
            intro idx
            obtain ⟨a, haSrc, haHead⟩ := (hQSrc idx).2.1
            obtain ⟨b, hbDst, hbHead⟩ := (hQDst (matchIdx idx)).2.1
            have hL : IsSimplePathBetween G a (endSrc idx) (qSrc idx) :=
              ⟨(hQSrc idx).1, haHead, hEndSrcEq idx⟩
            have hR : IsSimplePathBetween G (endSrc idx) b (qDst (matchIdx idx)).reverse :=
              isSimplePathBetween_reverse ⟨(hQDst (matchIdx idx)).1, hbHead,
                by rw [hEndDstEq, hMatchEq]⟩
            have hApp := isSimplePathBetween_append_tail hL hR (hMeetGlue idx)
            exact ⟨hApp.1, ⟨a, haSrc, hApp.2.1⟩, ⟨b, hbDst, hApp.2.2⟩⟩
          refine ⟨glued, hGluePath, ?_⟩
          intro idxA idxB hNe w hwA hwB
          have hInParts : ∀ idx x, x ∈ glued idx → x ∈ qSrc idx ∨ x ∈ qDst (matchIdx idx) := by
            intro idx x hx
            rcases List.mem_append.mp hx with hxS | hxD
            · exact Or.inl hxS
            · exact Or.inr (List.mem_reverse.mp (List.mem_of_mem_tail hxD))
          rcases hInParts idxA w hwA with hwSA | hwDA <;>
          rcases hInParts idxB w hwB with hwSB | hwDB
          · exact hDisjSrc idxA idxB hNe w ((hQSrc idxA).2.2.2.1 w hwSA) ((hQSrc idxB).2.2.2.1 w hwSB)
          · -- `w ∈ qSrc idxA` and `w ∈ qDst (matchIdx idxB)`: must be in `cutZ`, hence both endpoints
            obtain ⟨kS, hkS, hEqS⟩ := List.getElem_of_mem hwSA
            obtain ⟨kD, hkD, hEqD⟩ := List.getElem_of_mem hwDB
            by_cases hLtS : kS + 1 < (qSrc idxA).length
            · have hWSideS := hEqS ▸ (hQSrc idxA).2.2.2.2 kS hLtS
              by_cases hLtD : kD + 1 < (qDst (matchIdx idxB)).length
              · exact Finset.disjoint_left.mp hSidesDisj hWSideS
                  (hEqD ▸ (hQDst (matchIdx idxB)).2.2.2.2 kD hLtD)
              · have hWEndD : w = endSrc idxB := by
                  have hEqK : kD = (qDst (matchIdx idxB)).length - 1 := by omega
                  have hTipEnd := hEndDstEq (matchIdx idxB)
                  rw [hMatchEq idxB, List.getLast?_eq_getElem?,
                    List.getElem?_eq_getElem (by omega)] at hTipEnd
                  simpa [← hEqD, hEqK] using Option.some.inj hTipEnd
                exact Finset.disjoint_left.mp hSideSrcDisjCut hWSideS (hWEndD ▸ hEndSrcMem idxB)
            · have hWEndS : w = endSrc idxA := by
                have hEqK : kS = (qSrc idxA).length - 1 := by omega
                have hTipEnd := hEndSrcEq idxA
                rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hTipEnd
                simpa [← hEqS, hEqK] using Option.some.inj hTipEnd
              by_cases hLtD : kD + 1 < (qDst (matchIdx idxB)).length
              · exact Finset.disjoint_left.mp hSideDstDisjCut
                  (hEqD ▸ (hQDst (matchIdx idxB)).2.2.2.2 kD hLtD) (hWEndS ▸ hEndSrcMem idxA)
              · have hWEndD : w = endSrc idxB := by
                  have hEqK : kD = (qDst (matchIdx idxB)).length - 1 := by omega
                  have hTipEnd := hEndDstEq (matchIdx idxB)
                  rw [hMatchEq idxB, List.getLast?_eq_getElem?,
                    List.getElem?_eq_getElem (by omega)] at hTipEnd
                  simpa [← hEqD, hEqK] using Option.some.inj hTipEnd
                exact hNe (hEndSrcInj (hWEndS.symm.trans hWEndD))
          · obtain ⟨kS, hkS, hEqS⟩ := List.getElem_of_mem hwSB
            obtain ⟨kD, hkD, hEqD⟩ := List.getElem_of_mem hwDA
            by_cases hLtS : kS + 1 < (qSrc idxB).length
            · have hWSideS := hEqS ▸ (hQSrc idxB).2.2.2.2 kS hLtS
              by_cases hLtD : kD + 1 < (qDst (matchIdx idxA)).length
              · exact Finset.disjoint_left.mp hSidesDisj hWSideS
                  (hEqD ▸ (hQDst (matchIdx idxA)).2.2.2.2 kD hLtD)
              · have hWEndD : w = endSrc idxA := by
                  have hEqK : kD = (qDst (matchIdx idxA)).length - 1 := by omega
                  have hTipEnd := hEndDstEq (matchIdx idxA)
                  rw [hMatchEq idxA, List.getLast?_eq_getElem?,
                    List.getElem?_eq_getElem (by omega)] at hTipEnd
                  simpa [← hEqD, hEqK] using Option.some.inj hTipEnd
                exact Finset.disjoint_left.mp hSideSrcDisjCut hWSideS (hWEndD ▸ hEndSrcMem idxA)
            · have hWEndS : w = endSrc idxB := by
                have hEqK : kS = (qSrc idxB).length - 1 := by omega
                have hTipEnd := hEndSrcEq idxB
                rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hTipEnd
                simpa [← hEqS, hEqK] using Option.some.inj hTipEnd
              by_cases hLtD : kD + 1 < (qDst (matchIdx idxA)).length
              · exact Finset.disjoint_left.mp hSideDstDisjCut
                  (hEqD ▸ (hQDst (matchIdx idxA)).2.2.2.2 kD hLtD) (hWEndS ▸ hEndSrcMem idxB)
              · have hWEndD : w = endSrc idxA := by
                  have hEqK : kD = (qDst (matchIdx idxA)).length - 1 := by omega
                  have hTipEnd := hEndDstEq (matchIdx idxA)
                  rw [hMatchEq idxA, List.getLast?_eq_getElem?,
                    List.getElem?_eq_getElem (by omega)] at hTipEnd
                  simpa [← hEqD, hEqK] using Option.some.inj hTipEnd
                exact hNe (hEndSrcInj (hWEndD.symm.trans hWEndS))
          · exact hDisjDst (matchIdx idxA) (matchIdx idxB) (fun h => hNe (hMatchInj h)) w
              ((hQDst (matchIdx idxA)).2.2.2.1 w hwDA) ((hQDst (matchIdx idxB)).2.2.2.1 w hwDB)
      · -- Base case: `G` has no edges, so `srcSet ∩ dstSet` is a separator!
        push Not at hHasEdge
        have hInterSep : IsSeparator G srcSet dstSet (srcSet ∩ dstSet) := by
          intro p hp hS hD
          have hLenEq : p.length = 1 := by
            by_contra hNe
            have hPos := isSimplePath_length_pos hp
            exact hHasEdge _ _ (hp.2.2 0 (by omega))
          obtain ⟨a, haS, haH⟩ := hS
          obtain ⟨b, hbD, hbE⟩ := hD
          have hA : p[0]'(by omega) = a := by
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at haH
            exact Option.some.inj haH
          have hB : p[0]'(by omega) = b := by
            rw [List.getLast?_eq_getElem?, hLenEq, Nat.sub_self,
              List.getElem?_eq_getElem (by omega)] at hbE
            exact Option.some.inj hbE
          have hAB : a = b := hA.symm.trans hB
          exact ⟨a, hA ▸ List.getElem_mem (by omega), Finset.mem_inter.mpr ⟨haS, hAB ▸ hbD⟩⟩
        have hCard : width ≤ (srcSet ∩ dstSet).card := hMinSep (srcSet ∩ dstSet) hInterSep
        obtain ⟨sub, hSub, hSubCard⟩ := Finset.exists_subset_card_eq hCard
        let equiv := sub.equivFinOfCardEq hSubCard
        refine ⟨fun idx => [(equiv.symm idx).val], fun idx => ?_, ?_⟩
        · have hMem := Finset.mem_inter.mp (hSub (equiv.symm idx).property)
          exact ⟨isSimplePath_singleton G _, ⟨_, hMem.1, rfl⟩, ⟨_, hMem.2, rfl⟩⟩
        · intro idxA idxB hNe w hwA hwB
          have hA := List.mem_singleton.mp hwA
          have hB := List.mem_singleton.mp hwB
          have hEq : equiv.symm idxA = equiv.symm idxB := Subtype.ext (hA.symm.trans hB)
          exact hNe (equiv.symm.injective hEq)
  intro G _
  exact hMain (adjPairCount G) G rfl

/-- Fan-Menger Lemma: in a `conn`-connected graph, any vertex `src ∉ target` has a `conn`-fan
to any `target` of size at least `conn`. -/
theorem hasFanTo_of_isVertexConnected {G : SimpleGraph V} [DecidableRel G.Adj] {conn : ℕ}
    (hConn : IsVertexConnected G conn) {src : V} {target : Finset V}
    (hTargetCard : conn ≤ target.card) (hNotMem : src ∉ target) :
    HasFanTo G src target conn := by
  classical
  -- Work on `G` with all edges incident to `src` deleted
  let Gdel : SimpleGraph V := {
    Adj := fun a b => G.Adj a b ∧ a ≠ src ∧ b ≠ src
    symm := ⟨fun _ _ ⟨h, ha, hb⟩ => ⟨SimpleGraph.Adj.symm h, hb, ha⟩⟩
    loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩
  }
  let nbrs := G.neighborFinset src
  have hSep : ∀ sep : Finset V, IsSeparator Gdel nbrs target sep → conn ≤ sep.card := by
    intro sep hSep
    by_contra hLt
    push Not at hLt
    have hCutCard : (sep.erase src).card < conn :=
      lt_of_le_of_lt Finset.card_erase_le hLt
    have hTargetRem : (target \ sep.erase src).Nonempty := by
      apply Finset.card_pos.mp
      have := Finset.card_sdiff_add_card_inter target (sep.erase src)
      have := Finset.card_le_card (Finset.inter_subset_right : target ∩ sep.erase src ⊆ sep.erase src)
      omega
    obtain ⟨dst, hDst⟩ := hTargetRem
    rw [Finset.mem_sdiff] at hDst
    have hSubConn := hConn.2 (sep.erase src) hCutCard
    have hSrcMem : src ∈ Finset.univ \ sep.erase src := by simp
    have hDstMem : dst ∈ Finset.univ \ sep.erase src := by simp [hDst.2]
    obtain ⟨path, hPath, hHead, hEnd⟩ := hSubConn.2 src hSrcMem dst hDstMem
    have hSrcNeDst : src ≠ dst := fun h => hNotMem (h ▸ hDst.1)
    have hLen : 2 ≤ path.length :=
      isSimplePathBetween_length_ge_pair ⟨hPath.1, hHead, hEnd⟩ hSrcNeDst
    have hTail := isSimplePath_drop hPath.1 (by omega : 1 < path.length)
    have hSrcNotTail : src ∉ path.drop 1 := by
      intro hIn
      obtain ⟨j, hj, hEq⟩ := List.getElem_of_mem hIn
      rw [List.length_drop] at hj
      rw [List.getElem_drop] at hEq
      have hStart : path[0]'(by omega) = src :=
        isSimplePath_head_getElem ⟨hPath.1, hHead, hEnd⟩ (by omega)
      have hIdxEq := (List.Nodup.getElem_inj_iff hPath.1.2.1).mp (hEq.trans hStart.symm)
      omega
    have hTailInGdel : IsSimplePath Gdel (path.drop 1) := by
      refine ⟨hTail.1, hTail.2.1, fun idx hIdx => ?_⟩
      exact ⟨hTail.2.2 idx hIdx,
        fun h => hSrcNotTail (h ▸ List.getElem_mem (by omega)),
        fun h => hSrcNotTail (h ▸ List.getElem_mem hIdx)⟩
    have hTailHead : ∃ a ∈ nbrs, (path.drop 1).head? = some a := by
      refine ⟨path[1]'(by omega), ?_, ?_⟩
      · rw [SimpleGraph.mem_neighborFinset]
        have hStart : path[0]'(by omega) = src :=
          isSimplePath_head_getElem ⟨hPath.1, hHead, hEnd⟩ (by omega)
        simpa [hStart] using hPath.1.2.2 0 (by omega)
      · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega), List.getElem_drop]
    have hTailEnd : ∃ b ∈ target, (path.drop 1).getLast? = some b := by
      refine ⟨dst, hDst.1, ?_⟩
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega), List.getElem_drop]
      have hEq : 1 + ((path.drop 1).length - 1) = path.length - 1 := by simp; omega
      simp only [hEq, isSimplePath_end_getElem ⟨hPath.1, hHead, hEnd⟩ (by omega)]
    obtain ⟨w, hwTail, hwSep⟩ := hSep (path.drop 1) hTailInGdel hTailHead hTailEnd
    have hwNeSrc : w ≠ src := fun h => hSrcNotTail (h ▸ hwTail)
    have hwNotCut := (Finset.mem_sdiff.mp (hPath.2 w (List.mem_of_mem_drop hwTail))).2
    exact hwNotCut (Finset.mem_erase.mpr ⟨hwNeSrc, hwSep⟩)
  obtain ⟨rawPaths, hRaw, hRawDisj⟩ := menger_vertex_disjoint_paths Gdel nbrs target conn hSep
  -- Trim each `rawPaths idx` at its initial hit of `target` and prepend `src`
  have hTrimEx : ∀ idx : Fin conn, ∃ fanPath : List V,
      IsSimplePath G fanPath ∧ 2 ≤ fanPath.length ∧ fanPath.head? = some src ∧
      (∃ dst ∈ target, fanPath.getLast? = some dst) ∧
      (∀ v ∈ fanPath.dropLast, v ∉ target) ∧
      (∀ v ∈ fanPath, v = src ∨ v ∈ rawPaths idx) := by
    intro idx
    obtain ⟨hP, ⟨a, haNbr, haHead⟩, ⟨b, hbTgt, hbEnd⟩⟩ := hRaw idx
    have hbMem : b ∈ rawPaths idx := List.mem_of_getLast? hbEnd
    have hHitEx : ∃ k : ℕ, ∃ hk : k < (rawPaths idx).length, (rawPaths idx)[k]'hk ∈ target := by
      obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hbMem
      exact ⟨k, hk, hEq ▸ hbTgt⟩
    let hit := Nat.find hHitEx
    obtain ⟨hHitLt, hHitTgt⟩ := Nat.find_spec hHitEx
    let seg := subpath (rawPaths idx) 0 hit
    have hSeg := isSimplePathBetween_subpath hP (Nat.zero_le _) hHitLt
    have hSegLen : seg.length = hit + 1 := by
      simpa [seg] using subpath_length (Nat.zero_le hit) hHitLt
    have hSegG : IsSimplePath G seg := ⟨hSeg.1.1, hSeg.1.2.1, fun j hj => (hSeg.1.2.2 j hj).1⟩
    have hRStart : (rawPaths idx)[0]'(by omega) = a := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at haHead
      exact Option.some.inj haHead
    have hSrcNotSeg : src ∉ seg := by
      intro hIn
      have hInRaw := subpath_mem hIn
      obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hInRaw
      by_cases hLenEq : (rawPaths idx).length = 1
      · have hkEmpty : k = 0 := by omega
        subst hkEmpty
        rw [hRStart] at hEq
        exact G.loopless.irrefl src (hEq ▸ (SimpleGraph.mem_neighborFinset G src a).mp haNbr)
      · by_cases hHasS : k + 1 < (rawPaths idx).length
        · exact (hEq ▸ hP.2.2 k hHasS).2.1 rfl
        · have hSt := hP.2.2 (k - 1) (by omega)
          have hEqVert : (rawPaths idx)[k - 1 + 1]'(by omega) = src := by
            have hEqK : k - 1 + 1 = k := by omega
            simpa [hEqK] using hEq
          rw [hEqVert] at hSt
          exact hSt.2.2 rfl
    have hAdjSrcA : G.Adj src a := (SimpleGraph.mem_neighborFinset G src a).mp haNbr
    have hCons := isSimplePathBetween_cons ⟨hSegG, by simpa [hRStart] using hSeg.2.1, hSeg.2.2⟩
      hAdjSrcA hSrcNotSeg
    refine ⟨src :: seg, hCons.1, by simp [hSegLen], hCons.2.1,
      ⟨(rawPaths idx)[hit]'hHitLt, hHitTgt, hCons.2.2⟩, ?_, ?_⟩
    · intro v hvDrop
      obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hvDrop
      rw [List.length_dropLast] at hk
      rw [List.getElem_dropLast] at hvk
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero] at hvk
        exact hvk ▸ hNotMem
      | succ m =>
        simp only [List.getElem_cons_succ] at hvk
        have hMLtHit : m < hit := by
          simp only [List.length_cons, hSegLen] at hk; omega
        have hMLtSeg : m < seg.length := by omega
        have hGetSeg : seg[m]'hMLtSeg = (rawPaths idx)[m]'(by omega) := by
          simpa [seg] using subpath_getElem (path := rawPaths idx) (lo := 0) (hi := hit) (idx := m)
            (by simpa [seg] using hMLtSeg)
        rw [hGetSeg] at hvk
        intro hTgt
        exact Nat.find_min hHitEx hMLtHit ⟨by omega, hvk.symm ▸ hTgt⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hvSeg
      · exact Or.inl rfl
      · exact Or.inr (subpath_mem hvSeg)
  choose fanPaths hFan using hTrimEx
  refine ⟨fanPaths, fun idx => ⟨(hFan idx).1, (hFan idx).2.1, (hFan idx).2.2.1,
    (hFan idx).2.2.2.1, (hFan idx).2.2.2.2.1⟩, ?_⟩
  intro idxA idxB hNe v hvA hvB
  rcases (hFan idxA).2.2.2.2.2 v hvA with rfl | hvRA
  · rfl
  · rcases (hFan idxB).2.2.2.2.2 v hvB with rfl | hvRB
    · rfl
    · exact absurd hvRB (hRawDisj idxA idxB hNe v hvRA)

/-- In a `conn`-connected graph (`2 ≤ conn`), any longest cycle `cyc` and any component `comp`
of `G - V(cyc)` form a `conn`-triple system. -/
theorem global_to_local_tripleSystem {G : SimpleGraph V} [DecidableRel G.Adj] {conn : ℕ}
    (hConnLe : 2 ≤ conn) (hConn : IsVertexConnected G conn)
    {cyc : List V} {comp : Finset V}
    (hLong : IsLongestCycle G cyc)
    (hComp : IsComponentOf G (Finset.univ \ cyc.toFinset) comp) :
    IsTripleSystem G cyc comp conn := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by have := hConn.1; omega)
  have hMinDeg : ∀ v : V, conn ≤ G.degree v := min_deg_ge_of_isVertexConnected hConn
  obtain ⟨seedCyc, hSeed, hSeedLen⟩ := exists_cycle_ge_minDeg_add_unit hConnLe hMinDeg
  have hCycLen : conn + 1 ≤ cyc.length := le_trans hSeedLen (hLong.2 seedCyc hSeed)
  have hCycCard : conn ≤ cyc.toFinset.card := by
    rw [List.toFinset_card_of_nodup hLong.1.2.1]
    omega
  refine ⟨isLocallyLongestCycle_of_isLongestCycle hLong hComp, ?_⟩
  intro v hv
  have hvNotCyc : v ∉ cyc.toFinset := (Finset.mem_sdiff.mp (hComp.1 hv)).2
  exact hasFanTo_of_isVertexConnected hConn hCycCard hvNotCyc

/-- Every `dropLast` vertex of a fan path starting inside a component `comp` of `G - target`
lies in `comp`. -/
lemma fan_init_subset_comp {G : SimpleGraph V} {target comp : Finset V}
    (hComp : IsComponentOf G (Finset.univ \ target) comp)
    {src : V} (hSrc : src ∈ comp) {path : List V}
    (hPath : IsSimplePath G path) (hHead : path.head? = some src)
    (hDropAvoid : ∀ v ∈ path.dropLast, v ∉ target) :
    ∀ v ∈ path.dropLast, v ∈ comp := by
  have hWalk : ∀ (k : ℕ) (hk : k < path.dropLast.length),
      path.dropLast[k]'hk ∈ comp := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [List.getElem_dropLast]
      have hPos := isSimplePath_length_pos hPath
      have hStart : path[0]'hPos = src := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hPos] at hHead
        exact Option.some.inj hHead
      simpa [hStart] using hSrc
    | succ m ih =>
      intro hm
      have hPriorMem := ih (by omega)
      rw [List.getElem_dropLast] at hPriorMem ⊢
      have hmLen : m + 1 < path.length := by rw [List.length_dropLast] at hm; omega
      have hLinkAdj := hPath.2.2 m hmLen
      have hNotTgt : path[m + 1]'hmLen ∉ target := by
        have hMemDrop : path[m + 1]'hmLen ∈ path.dropLast := by
          rw [← List.getElem_dropLast (i := m + 1) (h := hm)]
          exact List.getElem_mem hm
        exact hDropAvoid _ hMemDrop
      exact hComp.2.2 _ hPriorMem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNotTgt⟩) hLinkAdj
  intro v hv
  obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hv
  exact hEq ▸ hWalk k hk

/-- König's Bipartite Matching / Fan's `lem:22` (component-fan form): if `comp` is a
component of `G - target`, every vertex of `comp` has a `width`-fan to `target`, and
`width ≤ comp.card`, then there exist `width` pairwise vertex-disjoint edges between `comp`
and `target`. -/
theorem exists_indep_edges_of_comp_fans {G : SimpleGraph V} {target comp : Finset V}
    {width : ℕ} (hComp : IsComponentOf G (Finset.univ \ target) comp)
    (hFans : ∀ v ∈ comp, HasFanTo G v target width) (hCard : width ≤ comp.card) :
    ∃ (leftV rightV : Fin width → V),
      Function.Injective leftV ∧ Function.Injective rightV ∧
      (∀ idx, leftV idx ∈ comp ∧ rightV idx ∈ target ∧ G.Adj (leftV idx) (rightV idx)) := by
  classical
  have hDisjCompCyc : Disjoint comp target :=
    Finset.disjoint_of_subset_left hComp.1 Finset.sdiff_disjoint
  let Gbip : SimpleGraph V := {
    Adj := fun a b => G.Adj a b ∧
      ((a ∈ comp ∧ b ∈ target) ∨ (b ∈ comp ∧ a ∈ target))
    symm := ⟨fun _ _ ⟨h, hOr⟩ => ⟨SimpleGraph.Adj.symm h, hOr.symm⟩⟩
    loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩
  }
  have hSep : ∀ sep : Finset V, IsSeparator Gbip comp target sep → width ≤ sep.card := by
    intro sep hSep
    by_contra hLt
    push Not at hLt
    have hCompRem : (comp \ sep).Nonempty := by
      apply Finset.card_pos.mp
      have := Finset.card_sdiff_add_card_inter comp sep
      have := Finset.card_le_card (Finset.inter_subset_right : comp ∩ sep ⊆ sep)
      omega
    obtain ⟨src, hSrcRem⟩ := hCompRem
    rw [Finset.mem_sdiff] at hSrcRem
    obtain ⟨fanPaths, hFan, hFanMeet⟩ := hFans src hSrcRem.1
    -- By pigeonhole, some fan path completely avoids `sep`
    have hAvoid : ∃ idx : Fin width, ∀ v ∈ fanPaths idx, v ∉ sep := by
      by_contra hAllHit
      push Not at hAllHit
      choose hitV hHitIn hHitSep using hAllHit
      have hInj : Function.Injective hitV := by
        intro iA iB hEq
        by_contra hNe
        have hSrcEq := hFanMeet iA iB hNe (hitV iA) (hHitIn iA) (hEq ▸ hHitIn iB)
        exact hSrcRem.2 (hSrcEq ▸ hHitSep iA)
      have hSub : Finset.univ.image hitV ⊆ sep := by
        intro w hw
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
        exact hHitSep i
      have hCardLe := Finset.card_le_card hSub
      rw [Finset.card_image_of_injective _ hInj, Finset.card_fin] at hCardLe
      omega
    obtain ⟨idx, hIdxAvoid⟩ := hAvoid
    obtain ⟨hFP, hFLen, hFHead, ⟨dst, hDstCyc, hFEnd⟩, hFDrop⟩ := hFan idx
    have hDropComp := fan_init_subset_comp hComp hSrcRem.1 hFP hFHead hFDrop
    let penIdx := (fanPaths idx).length - 2
    have hPenLt : penIdx < (fanPaths idx).dropLast.length := by
      rw [List.length_dropLast]; omega
    let penV := (fanPaths idx)[penIdx]'(by omega)
    have hPenMem : penV ∈ (fanPaths idx).dropLast := by
      have : penV = (fanPaths idx).dropLast[penIdx]'hPenLt := by rw [List.getElem_dropLast]
      rw [this]
      exact List.getElem_mem hPenLt
    have hPenComp : penV ∈ comp := hDropComp penV hPenMem
    have hAdjPenDst : G.Adj penV dst := by
      have hEdge := hFP.2.2 penIdx (by omega)
      have hEqEnd : (fanPaths idx)[penIdx + 1]'(by omega) = dst := by
        have hEndIdx : penIdx + 1 = (fanPaths idx).length - 1 := by omega
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hFEnd
        simpa [hEndIdx] using Option.some.inj hFEnd
      rwa [← hEqEnd]
    have hEdgePath : IsSimplePath Gbip [penV, dst] :=
      isSimplePath_pair ⟨hAdjPenDst, Or.inl ⟨hPenComp, hDstCyc⟩⟩
    obtain ⟨w, hwPair, hwSep⟩ := hSep [penV, dst] hEdgePath ⟨penV, hPenComp, rfl⟩ ⟨dst, hDstCyc, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwPair
    rcases hwPair with hEqPen | hEqDst
    · exact hIdxAvoid penV (List.getElem_mem (by omega)) (hEqPen ▸ hwSep)
    · exact hIdxAvoid dst (List.mem_of_getLast? hFEnd) (hEqDst ▸ hwSep)
  obtain ⟨paths, hPaths, hDisj⟩ := menger_vertex_disjoint_paths Gbip comp target width hSep
  -- Take the edge from index 0 to index 1 of each path (since `comp` and `target` are disjoint,
  -- `paths idx` has length ≥ 2, index 0 is in `comp`, and index 1 must be in `target`)
  have hPairEx : ∀ idx : Fin width, ∃ u v : V,
      u ∈ comp ∧ v ∈ target ∧ G.Adj u v ∧ u ∈ paths idx ∧ v ∈ paths idx := by
    intro idx
    obtain ⟨hP, ⟨a, haComp, haHead⟩, ⟨b, hbCyc, hbEnd⟩⟩ := hPaths idx
    have hANeB : a ≠ b := fun h => Finset.disjoint_left.mp hDisjCompCyc haComp (h ▸ hbCyc)
    have hLen : 2 ≤ (paths idx).length :=
      isSimplePathBetween_length_ge_pair ⟨hP, haHead, hbEnd⟩ hANeB
    have hStart : (paths idx)[0]'(by omega) = a :=
      isSimplePath_head_getElem ⟨hP, haHead, hbEnd⟩ (by omega)
    have hEdge := hP.2.2 0 (by omega)
    rw [hStart] at hEdge
    rcases hEdge.2 with ⟨_, hbInCyc⟩ | ⟨_, haInCyc⟩
    · exact ⟨a, (paths idx)[1]'(by omega), haComp, hbInCyc, hEdge.1,
        hStart ▸ List.getElem_mem (by omega), List.getElem_mem (by omega)⟩
    · exact absurd haInCyc (Finset.disjoint_left.mp hDisjCompCyc haComp)
  choose leftV rightV hLR using hPairEx
  refine ⟨leftV, rightV, ?_, ?_, fun idx => ⟨(hLR idx).1, (hLR idx).2.1, (hLR idx).2.2.1⟩⟩
  · intro iA iB hEq
    by_contra hNe
    exact hDisj iA iB hNe (leftV iA) (hLR iA).2.2.2.1 (hEq ▸ (hLR iB).2.2.2.1)
  · intro iA iB hEq
    by_contra hNe
    exact hDisj iA iB hNe (rightV iA) (hLR iA).2.2.2.2 (hEq ▸ (hLR iB).2.2.2.2)

/-- König's Bipartite Matching / Fan's `lem:22`: in a `width`-triple system `(G, cyc, comp)`
with `width ≤ comp.card`, there exist `width` pairwise vertex-disjoint edges between `comp`
and `cyc.toFinset`. -/
theorem exists_indep_edges_to_cycle {G : SimpleGraph V} {cyc : List V} {comp : Finset V}
    {width : ℕ} (hSys : IsTripleSystem G cyc comp width) (hCard : width ≤ comp.card) :
    ∃ (leftV rightV : Fin width → V),
      Function.Injective leftV ∧ Function.Injective rightV ∧
      (∀ idx, leftV idx ∈ comp ∧ rightV idx ∈ cyc.toFinset ∧ G.Adj (leftV idx) (rightV idx)) :=
  exists_indep_edges_of_comp_fans hSys.1.2.1 hSys.2 hCard

end MengerAndMatching

section CyclicCountingAndEndBlocks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Subpath spacing (`lem:21`) -/

/-- Index form of `lem:21`: for any two nonempty finite sets of natural numbers, there exist
`idxA ∈ leftIdx` and `idxB ∈ rightIdx` whose distance is at least
`(|leftIdx| + |rightIdx| - 2) / 2`. -/
lemma exists_far_pair_in_index_sets {leftIdx rightIdx : Finset ℕ}
    (hL : leftIdx.Nonempty) (hR : rightIdx.Nonempty) :
    ∃ idxA ∈ leftIdx, ∃ idxB ∈ rightIdx,
      leftIdx.card + rightIdx.card ≤
        2 * (if idxA ≤ idxB then idxB - idxA else idxA - idxB) + 2 := by
  let aLo := leftIdx.min' hL
  let aHi := leftIdx.max' hL
  let bLo := rightIdx.min' hR
  let bHi := rightIdx.max' hR
  have haLoMem : aLo ∈ leftIdx := Finset.min'_mem leftIdx hL
  have haHiMem : aHi ∈ leftIdx := Finset.max'_mem leftIdx hL
  have hbLoMem : bLo ∈ rightIdx := Finset.min'_mem rightIdx hR
  have hbHiMem : bHi ∈ rightIdx := Finset.max'_mem rightIdx hR
  have haLe : aLo ≤ aHi := Finset.min'_le leftIdx aHi haHiMem
  have hbLe : bLo ≤ bHi := Finset.min'_le rightIdx bHi hbHiMem
  have hSubL : leftIdx ⊆ Finset.Icc aLo aHi := fun x hx =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le leftIdx x hx, Finset.le_max' leftIdx x hx⟩
  have hSubR : rightIdx ⊆ Finset.Icc bLo bHi := fun x hx =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le rightIdx x hx, Finset.le_max' rightIdx x hx⟩
  have hCardL : leftIdx.card ≤ aHi - aLo + 1 := by
    have := Finset.card_le_card hSubL
    rw [Nat.card_Icc] at this; omega
  have hCardR : rightIdx.card ≤ bHi - bLo + 1 := by
    have := Finset.card_le_card hSubR
    rw [Nat.card_Icc] at this; omega
  let distA := if aLo ≤ bHi then bHi - aLo else aLo - bHi
  let distB := if aHi ≤ bLo then bLo - aHi else aHi - bLo
  have hSumDist : (aHi - aLo) + (bHi - bLo) ≤ distA + distB := by
    dsimp only [distA, distB]
    split_ifs <;> omega
  by_cases hPick : distB ≤ distA
  · exact ⟨aLo, haLoMem, bHi, hbHiMem, by dsimp only [distA] at hSumDist hPick; omega⟩
  · exact ⟨aHi, haHiMem, bLo, hbLoMem, by dsimp only [distB] at hSumDist hPick; omega⟩

/-- Path form of `lem:21`: for any simple path `path` and two nonempty subsets `subA`, `subB`
of its vertices, there exist `a ∈ subA`, `b ∈ subB`, and a subpath of `path` between `a` and `b`
whose edge-length `L` satisfies `subA.card + subB.card ≤ 2 * L + 2`. -/
lemma exists_long_subpath_between_sets {G : SimpleGraph V} {path : List V}
    (hPath : IsSimplePath G path) {subA subB : Finset V}
    (hSubA : subA ⊆ path.toFinset) (hSubB : subB ⊆ path.toFinset)
    (hNeA : subA.Nonempty) (hNeB : subB.Nonempty) :
    ∃ a ∈ subA, ∃ b ∈ subB, ∃ seg : List V,
      IsSimplePathBetween G a b seg ∧ (∀ v ∈ seg, v ∈ path) ∧
      subA.card + subB.card ≤ 2 * (seg.length - 1) + 2 := by
  let idxA := (Finset.range path.length).filter (fun i => ∃ h : i < path.length, path[i]'h ∈ subA)
  let idxB := (Finset.range path.length).filter (fun i => ∃ h : i < path.length, path[i]'h ∈ subB)
  have hCardA : idxA.card = subA.card := by
    refine Finset.card_bij (fun i hi => path[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
      ?_ ?_ ?_
    · intro i hi
      obtain ⟨hLt, hv⟩ := (Finset.mem_filter.mp hi).2
      exact hv
    · intro i hi j hj hEq
      exact (List.Nodup.getElem_inj_iff hPath.2.1).mp hEq
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hSubA hv))
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hv⟩, rfl⟩
  have hCardB : idxB.card = subB.card := by
    refine Finset.card_bij (fun i hi => path[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
      ?_ ?_ ?_
    · intro i hi
      obtain ⟨hLt, hv⟩ := (Finset.mem_filter.mp hi).2
      exact hv
    · intro i hi j hj hEq
      exact (List.Nodup.getElem_inj_iff hPath.2.1).mp hEq
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hSubB hv))
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hv⟩, rfl⟩
  have hNeIdxA : idxA.Nonempty := Finset.card_pos.mp (hCardA ▸ Finset.card_pos.mpr hNeA)
  have hNeIdxB : idxB.Nonempty := Finset.card_pos.mp (hCardB ▸ Finset.card_pos.mpr hNeB)
  obtain ⟨pA, hpA, pB, hpB, hDist⟩ := exists_far_pair_in_index_sets hNeIdxA hNeIdxB
  obtain ⟨hpALt, hpAMem⟩ := (Finset.mem_filter.mp hpA).2
  obtain ⟨hpBLt, hpBMem⟩ := (Finset.mem_filter.mp hpB).2
  rw [hCardA, hCardB] at hDist
  by_cases hLe : pA ≤ pB
  · refine ⟨path[pA]'hpALt, hpAMem, path[pB]'hpBLt, hpBMem, subpath path pA pB,
      isSimplePathBetween_subpath hPath hLe hpBLt, fun _ hv => subpath_mem hv, ?_⟩
    rw [subpath_length hLe hpBLt]
    simp only [hLe, ite_true] at hDist
    omega
  · have hLeB : pB ≤ pA := by omega
    refine ⟨path[pA]'hpALt, hpAMem, path[pB]'hpBLt, hpBMem, (subpath path pB pA).reverse,
      isSimplePathBetween_reverse (isSimplePathBetween_subpath hPath hLeB hpALt),
      fun _ hv => subpath_mem (List.mem_reverse.mp hv), ?_⟩
    rw [List.length_reverse, subpath_length hLeB hpALt]
    simp only [hLe, ite_false] at hDist
    omega

/-! ### Sorted cycle positions and cyclic segment partition -/

/-- Sorted list of cycle positions (strictly increasing in `Fin cyc.length`) whose vertices lie
in `sub`. -/
def sortedCycleIndices (cyc : List V) (sub : Finset V) : List (Fin cyc.length) :=
  (Finset.univ.filter (fun pos : Fin cyc.length => cyc[pos.val] ∈ sub)).sort (· ≤ ·)

lemma sortedCycleIndices_mem {cyc : List V} {sub : Finset V} {pos : Fin cyc.length} :
    pos ∈ sortedCycleIndices cyc sub ↔ cyc[pos.val] ∈ sub := by
  unfold sortedCycleIndices
  simp [Finset.mem_sort]

lemma sortedCycleIndices_length {cyc : List V} {sub : Finset V}
    (hNodup : cyc.Nodup) (hSub : sub ⊆ cyc.toFinset) :
    (sortedCycleIndices cyc sub).length = sub.card := by
  unfold sortedCycleIndices
  rw [Finset.length_sort]
  refine Finset.card_bij (fun pos _ => cyc[pos.val]) ?_ ?_ ?_
  · intro pos hpos; exact (Finset.mem_filter.mp hpos).2
  · intro pA _ pB _ hEq; exact Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hEq)
  · intro v hv
    obtain ⟨idx, hIdx, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hSub hv))
    exact ⟨⟨idx, hIdx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩

lemma sortedCycleIndices_pairwise_lt (cyc : List V) (sub : Finset V) :
    (sortedCycleIndices cyc sub).Pairwise (· < ·) := by
  unfold sortedCycleIndices
  have hLe := Finset.pairwise_sort (Finset.univ.filter (fun pos : Fin cyc.length => cyc[pos.val] ∈ sub)) (· ≤ ·)
  have hNd := Finset.sort_nodup (Finset.univ.filter (fun pos : Fin cyc.length => cyc[pos.val] ∈ sub)) (· ≤ ·)
  exact (List.pairwise_iff_getElem.mpr fun i j hi hj hLt =>
    lt_of_le_of_ne (List.pairwise_iff_getElem.mp hLe i j hi hj hLt)
      (fun hEq => Nat.ne_of_lt hLt ((List.Nodup.getElem_inj_iff hNd).mp hEq)))

lemma sortedCycleIndices_getElem_lt {cyc : List V} {sub : Finset V} {i j : ℕ}
    (hi : i < (sortedCycleIndices cyc sub).length)
    (hj : j < (sortedCycleIndices cyc sub).length) (hLt : i < j) :
    ((sortedCycleIndices cyc sub)[i]'hi).val < ((sortedCycleIndices cyc sub)[j]'hj).val :=
  List.pairwise_iff_getElem.mp (sortedCycleIndices_pairwise_lt cyc sub) i j hi hj hLt

/-- Telescoping sum of clockwise cyclic segment distances equals `cyc.length`. -/
lemma cycle_len_eq_sum_segments {cyc : List V} {sub : Finset V}
    (hNodup : cyc.Nodup) (hSub : sub ⊆ cyc.toFinset) (hCard : 2 ≤ sub.card) :
    ∑ idx : Fin (sortedCycleIndices cyc sub).length,
      cycleDist cyc.length
        ((sortedCycleIndices cyc sub)[idx.val]).val
        ((sortedCycleIndices cyc sub)[(idx.val + 1) % (sortedCycleIndices cyc sub).length]'(
          Nat.mod_lt _ (by have := sortedCycleIndices_length hNodup hSub; omega))).val
      = cyc.length := by
  set idxs := sortedCycleIndices cyc sub with hIdxsDef
  have hLen : idxs.length = sub.card := sortedCycleIndices_length hNodup hSub
  have hLenGe : 2 ≤ idxs.length := by omega
  have hPos : 0 < idxs.length := by omega
  have hGetLt : ∀ {i j : ℕ} (hi : i < idxs.length) (hj : j < idxs.length), i < j →
      (idxs[i]'hi).val < (idxs[j]'hj).val := fun hi hj hLt =>
    sortedCycleIndices_getElem_lt (by simpa [hIdxsDef] using hi) (by simpa [hIdxsDef] using hj) hLt
  have hTele : ∀ (k : ℕ) (hk : k < idxs.length),
      ∑ j ∈ Finset.range k,
        (if hj : j + 1 < idxs.length then
          (idxs[j + 1]'hj).val - (idxs[j]'(by omega)).val
         else 0) =
        (idxs[k]'hk).val - (idxs[0]'hPos).val := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega), dite_eq_left hm]
      have hLtA : (idxs[0]'hPos).val ≤ (idxs[m]'(by omega)).val := by
        by_cases hmEmpty : m = 0
        · subst hmEmpty; exact le_rfl
        · exact le_of_lt (hGetLt hPos (by omega) (by omega))
      have hLtB : (idxs[m]'(by omega)).val < (idxs[m + 1]'hm).val :=
        hGetLt (by omega) hm (by omega)
      omega
  have hSumRange :
      ∑ idx : Fin idxs.length,
        cycleDist cyc.length (idxs[idx.val]).val
          (idxs[(idx.val + 1) % idxs.length]'(Nat.mod_lt _ hPos)).val =
      ∑ j ∈ Finset.range idxs.length,
        if hj : j < idxs.length then
          cycleDist cyc.length (idxs[j]'hj).val
            (idxs[(j + 1) % idxs.length]'(Nat.mod_lt _ hPos)).val
        else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j =>
      if hj : j < idxs.length then
        cycleDist cyc.length (idxs[j]'hj).val
          (idxs[(j + 1) % idxs.length]'(Nat.mod_lt _ hPos)).val
      else 0)]
    refine Finset.sum_congr rfl fun idx _ => by simp [idx.isLt]
  have hSumFin :
      ∑ idx : Fin idxs.length,
        cycleDist cyc.length (idxs[idx.val]).val
          (idxs[(idx.val + 1) % idxs.length]'(Nat.mod_lt _ hPos)).val =
      (∑ j ∈ Finset.range (idxs.length - 1),
        if hj : j + 1 < idxs.length then
          (idxs[j + 1]'hj).val - (idxs[j]'(by omega)).val
        else 0) +
      (cyc.length - (idxs[idxs.length - 1]'(by omega)).val + (idxs[0]'hPos).val) := by
    rw [hSumRange]
    have hSplit : Finset.range idxs.length = insert (idxs.length - 1) (Finset.range (idxs.length - 1)) := by
      have hEq : idxs.length = (idxs.length - 1) + 1 := by omega
      conv_lhs => rw [hEq, Finset.range_add_one]
    rw [hSplit, Finset.sum_insert (by simp), add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hjLt : j < idxs.length := by omega
      have hjSuccLt : j + 1 < idxs.length := by omega
      simp only [hjLt, hjSuccLt, dite_true]
      have hMod : (j + 1) % idxs.length = j + 1 := Nat.mod_eq_of_lt hjSuccLt
      have hInc : (idxs[j]'hjLt).val < (idxs[j + 1]'hjSuccLt).val := hGetLt hjLt hjSuccLt (by omega)
      have hModEq : idxs[(j + 1) % idxs.length]'(Nat.mod_lt _ hPos) = idxs[j + 1]'hjSuccLt := by
        congr 1
      rw [hModEq]
      unfold cycleDist
      simp [le_of_lt hInc]
    · have hEndLt : idxs.length - 1 < idxs.length := by omega
      simp only [hEndLt, dite_true]
      have hModWrap : (idxs.length - 1 + 1) % idxs.length = 0 := by
        rw [Nat.sub_add_cancel hPos, Nat.mod_self]
      have hModEq : idxs[(idxs.length - 1 + 1) % idxs.length]'(Nat.mod_lt _ hPos) =
          idxs[0]'hPos := by congr 1
      rw [hModEq]
      have hGt : (idxs[0]'hPos).val < (idxs[idxs.length - 1]'hEndLt).val :=
        hGetLt hPos hEndLt (by omega)
      unfold cycleDist
      have hNotLe : ¬ (idxs[idxs.length - 1]'hEndLt).val ≤ (idxs[0]'hPos).val := by omega
      simp [hNotLe]
  rw [hSumFin, hTele (idxs.length - 1) (by omega)]
  have hLoLtHi : (idxs[0]'hPos).val < (idxs[idxs.length - 1]'(by omega)).val :=
    hGetLt hPos (by omega) (by omega)
  have hHiLtLen : (idxs[idxs.length - 1]'(by omega)).val < cyc.length :=
    (idxs[idxs.length - 1]'(by omega)).isLt
  omega

/-- Strict clockwise interior predicate on a cycle of length `len`: `pos` lies strictly inside
the clockwise arc from `posA` to `posB`. -/
def inOpenCycleArc (len posA posB pos : ℕ) : Prop :=
  0 < cycleDist len posA pos ∧ cycleDist len posA pos < cycleDist len posA posB

instance decidableInOpenCycleArc (len posA posB pos : ℕ) :
    Decidable (inOpenCycleArc len posA posB pos) := by
  unfold inOpenCycleArc
  infer_instance

lemma cycleDist_add_inOpenCycleArc {len posA posB pos : ℕ}
    (hA : posA < len) (hB : posB < len) (hP : pos < len)
    (hOpen : inOpenCycleArc len posA posB pos) :
    cycleDist len posA pos + cycleDist len pos posB = cycleDist len posA posB := by
  unfold inOpenCycleArc at hOpen
  unfold cycleDist at hOpen ⊢
  split_ifs at hOpen ⊢ <;> omega

lemma inOpenCycleArc_trans_left {len posA posB posC pos : ℕ}
    (_hA : posA < len) (_hB : posB < len) (_hC : posC < len) (_hP : pos < len)
    (hOpenC : inOpenCycleArc len posA posB posC)
    (hOpenP : inOpenCycleArc len posA posC pos) :
    inOpenCycleArc len posA posB pos := by
  exact ⟨hOpenP.1, lt_trans hOpenP.2 hOpenC.2⟩

/-- Every cycle position outside `sub` (`2 ≤ sub.card`) belongs to a unique open segment
between consecutive elements of `sortedCycleIndices cyc sub`. -/
lemma card_eq_sum_inOpenCycleArc {cyc : List V} {sub weakSet : Finset V}
    (hNodup : cyc.Nodup) (hSub : sub ⊆ cyc.toFinset) (hWeak : weakSet ⊆ cyc.toFinset)
    (hDisj : Disjoint sub weakSet) (hCard : 2 ≤ sub.card) :
    weakSet.card =
      ∑ r : Fin (sortedCycleIndices cyc sub).length,
        (Finset.univ.filter (fun pos : Fin cyc.length =>
          cyc[pos.val] ∈ weakSet ∧
          inOpenCycleArc cyc.length
            ((sortedCycleIndices cyc sub)[r.val]).val
            ((sortedCycleIndices cyc sub)[(r.val + 1) % (sortedCycleIndices cyc sub).length]'(
              Nat.mod_lt _ (by have := sortedCycleIndices_length hNodup hSub; omega))).val
            pos.val)).card := by
  set idxs := sortedCycleIndices cyc sub with hIdxsDef
  have hLen : idxs.length = sub.card := sortedCycleIndices_length hNodup hSub
  have hPosLen : 0 < idxs.length := by omega
  have hGetLt : ∀ {i j : ℕ} (hi : i < idxs.length) (hj : j < idxs.length), i < j →
      (idxs[i]'hi).val < (idxs[j]'hj).val := fun hi hj hLt =>
    sortedCycleIndices_getElem_lt (by simpa [hIdxsDef] using hi) (by simpa [hIdxsDef] using hj) hLt
  let weakPos := Finset.univ.filter (fun pos : Fin cyc.length => cyc[pos.val] ∈ weakSet)
  have hWeakCard : weakSet.card = weakPos.card := by
    symm
    refine Finset.card_bij (fun pos _ => cyc[pos.val]) ?_ ?_ ?_
    · intro pos hpos; exact (Finset.mem_filter.mp hpos).2
    · intro pA _ pB _ hEq; exact Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hEq)
    · intro v hv
      obtain ⟨idx, hIdx, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hWeak hv))
      exact ⟨⟨idx, hIdx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  let bucket : Fin idxs.length → Finset (Fin cyc.length) := fun r =>
    Finset.univ.filter (fun pos : Fin cyc.length =>
      cyc[pos.val] ∈ weakSet ∧
      inOpenCycleArc cyc.length (idxs[r.val]).val
        (idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val pos.val)
  have hDisjBuckets : Set.PairwiseDisjoint (Finset.univ : Finset (Fin idxs.length)) bucket := by
    intro rA _ rB _ hNe
    change Disjoint (bucket rA) (bucket rB)
    rw [Finset.disjoint_left]
    intro pos hInA hInB
    have hOpenA := (Finset.mem_filter.mp hInA).2.2
    have hOpenB := (Finset.mem_filter.mp hInB).2.2
    have hSegChar : ∀ (r : Fin idxs.length),
        inOpenCycleArc cyc.length (idxs[r.val]).val
          (idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val pos.val →
        (if hLt : r.val + 1 < idxs.length then
          (idxs[r.val]).val < pos.val ∧ pos.val < (idxs[r.val + 1]'hLt).val
         else
          (idxs[idxs.length - 1]'(by omega)).val < pos.val ∨ pos.val < (idxs[0]'hPosLen).val) := by
      intro r hOpen
      split_ifs with hLt
      · have hMod : (r.val + 1) % idxs.length = r.val + 1 := Nat.mod_eq_of_lt hLt
        have hEqIdx : idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen) =
            idxs[r.val + 1]'hLt := by congr 1
        rw [hEqIdx] at hOpen
        have hInc : (idxs[r.val]).val < (idxs[r.val + 1]'hLt).val :=
          hGetLt r.isLt hLt (by omega)
        unfold inOpenCycleArc cycleDist at hOpen
        have hPosLt := pos.isLt
        have hRLt := (idxs[r.val]).isLt
        have hSLt := (idxs[r.val + 1]'hLt).isLt
        split_ifs at hOpen <;> omega
      · have hAtEnd : r.val = idxs.length - 1 := by omega
        have hMod : (r.val + 1) % idxs.length = 0 := by
          rw [hAtEnd, Nat.sub_add_cancel hPosLen, Nat.mod_self]
        have hEqIdx : idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen) =
            idxs[0]'hPosLen := by congr 1
        have hEqR : idxs[r.val] = idxs[idxs.length - 1]'(by omega) := by congr 1
        rw [hEqIdx, hEqR] at hOpen
        have hGt : (idxs[0]'hPosLen).val < (idxs[idxs.length - 1]'(by omega)).val :=
          hGetLt hPosLen (by omega) (by omega)
        unfold inOpenCycleArc cycleDist at hOpen
        have hPosLt := pos.isLt
        have hEndLt := (idxs[idxs.length - 1]'(by omega)).isLt
        have hStartLt := (idxs[0]'hPosLen).isLt
        split_ifs at hOpen <;> omega
    have hCharA := hSegChar rA hOpenA
    have hCharB := hSegChar rB hOpenB
    split_ifs at hCharA with hA <;> split_ifs at hCharB with hB
    · have hNeVal : rA.val ≠ rB.val := fun h => hNe (Fin.ext h)
      by_cases hOrd : rA.val < rB.val
      · have hLe : (idxs[rA.val + 1]'hA).val ≤ (idxs[rB.val]).val := by
          by_cases hEq : rA.val + 1 = rB.val
          · simp [hEq]
          · exact le_of_lt (hGetLt hA rB.isLt (by omega))
        omega
      · have hLe : (idxs[rB.val + 1]'hB).val ≤ (idxs[rA.val]).val := by
          by_cases hEq : rB.val + 1 = rA.val
          · simp [hEq]
          · exact le_of_lt (hGetLt hB rA.isLt (by omega))
        omega
    · have hLo : (idxs[0]'hPosLen).val ≤ (idxs[rA.val]).val := by
        by_cases hEq : rA.val = 0
        · simp [hEq]
        · exact le_of_lt (hGetLt hPosLen rA.isLt (by omega))
      have hHi : (idxs[rA.val + 1]'hA).val ≤ (idxs[idxs.length - 1]'(by omega)).val := by
        by_cases hEq : rA.val + 1 = idxs.length - 1
        · simp [hEq]
        · exact le_of_lt (hGetLt hA (by omega) (by omega))
      omega
    · have hLo : (idxs[0]'hPosLen).val ≤ (idxs[rB.val]).val := by
        by_cases hEq : rB.val = 0
        · simp [hEq]
        · exact le_of_lt (hGetLt hPosLen rB.isLt (by omega))
      have hHi : (idxs[rB.val + 1]'hB).val ≤ (idxs[idxs.length - 1]'(by omega)).val := by
        by_cases hEq : rB.val + 1 = idxs.length - 1
        · simp [hEq]
        · exact le_of_lt (hGetLt hB (by omega) (by omega))
      omega
    · exact hNe (Fin.ext (by omega))
  have hUnionEq : Finset.univ.biUnion bucket = weakPos := by
    ext pos
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, bucket, weakPos, Finset.mem_filter]
    constructor
    · rintro ⟨_, hW, _⟩; exact hW
    · intro hW
      have hNotSub : ∀ (k : ℕ) (hk : k < idxs.length), (idxs[k]'hk).val ≠ pos.val := by
        intro k hk hEq
        have hMemSub : cyc[(idxs[k]'hk).val] ∈ sub :=
          sortedCycleIndices_mem.mp (List.getElem_mem hk)
        have hEqCyc : cyc[(idxs[k]'hk).val] = cyc[pos.val] := by congr 1
        rw [hEqCyc] at hMemSub
        exact Finset.disjoint_left.mp hDisj hMemSub hW
      by_cases hWrap : pos.val < (idxs[0]'hPosLen).val ∨
          (idxs[idxs.length - 1]'(by omega)).val < pos.val
      · refine ⟨⟨idxs.length - 1, by omega⟩, hW, ?_⟩
        have hMod : (idxs.length - 1 + 1) % idxs.length = 0 := by
          rw [Nat.sub_add_cancel hPosLen, Nat.mod_self]
        have hEqIdx : idxs[(idxs.length - 1 + 1) % idxs.length]'(Nat.mod_lt _ hPosLen) =
            idxs[0]'hPosLen := by congr 1
        have hEndLtLen : idxs.length - 1 < idxs.length := by omega
        have hEndValEq : idxs[(⟨idxs.length - 1, hEndLtLen⟩ : Fin idxs.length).val] =
            idxs[idxs.length - 1]'hEndLtLen := rfl
        rw [hEqIdx, hEndValEq]
        have hGt : (idxs[0]'hPosLen).val < (idxs[idxs.length - 1]'hEndLtLen).val :=
          hGetLt hPosLen hEndLtLen (by omega)
        unfold inOpenCycleArc cycleDist
        have hPosLt := pos.isLt
        have hEndLt := (idxs[idxs.length - 1]'hEndLtLen).isLt
        have hStartLt := (idxs[0]'hPosLen).isLt
        rcases hWrap with hL | hR
        · split_ifs <;> omega
        · split_ifs <;> omega
      · push Not at hWrap
        have hStartLtPos : (idxs[0]'hPosLen).val < pos.val :=
          lt_of_le_of_ne hWrap.1 (hNotSub 0 hPosLen)
        have hPosLtEnd : pos.val < (idxs[idxs.length - 1]'(by omega)).val :=
          lt_of_le_of_ne hWrap.2 (hNotSub (idxs.length - 1) (by omega)).symm
        let below := Finset.univ.filter (fun r : Fin idxs.length => (idxs[r.val]).val < pos.val)
        have hBelowNe : below.Nonempty := ⟨⟨0, hPosLen⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hStartLtPos⟩⟩
        let rMax := below.max' hBelowNe
        have hrMaxMem : rMax ∈ below := Finset.max'_mem below hBelowNe
        have hrMaxLtPos : (idxs[rMax.val]).val < pos.val := (Finset.mem_filter.mp hrMaxMem).2
        have hrMaxNotEnd : rMax.val + 1 < idxs.length := by
          by_contra hGe
          have hEq : rMax.val = idxs.length - 1 := by omega
          have hEqV : idxs[rMax.val] = idxs[idxs.length - 1]'(by omega) := by congr 1
          rw [hEqV] at hrMaxLtPos
          omega
        have hPosLtSucc : pos.val < (idxs[rMax.val + 1]'hrMaxNotEnd).val := by
          by_contra hNotLt
          have hLtOrEq : (idxs[rMax.val + 1]'hrMaxNotEnd).val < pos.val :=
            lt_of_le_of_ne (by omega) (hNotSub (rMax.val + 1) hrMaxNotEnd)
          have hInB : (⟨rMax.val + 1, hrMaxNotEnd⟩ : Fin idxs.length) ∈ below :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLtOrEq⟩
          have hLe := Finset.le_max' below ⟨rMax.val + 1, hrMaxNotEnd⟩ hInB
          have : rMax.val + 1 ≤ rMax.val := hLe
          omega
        refine ⟨rMax, hW, ?_⟩
        have hMod : (rMax.val + 1) % idxs.length = rMax.val + 1 := Nat.mod_eq_of_lt hrMaxNotEnd
        have hEqIdx : idxs[(rMax.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen) =
            idxs[rMax.val + 1]'hrMaxNotEnd := by congr 1
        rw [hEqIdx]
        unfold inOpenCycleArc cycleDist
        have hPosLt := pos.isLt
        have hRLt := (idxs[rMax.val]).isLt
        have hSLt := (idxs[rMax.val + 1]'hrMaxNotEnd).isLt
        split_ifs <;> omega
  rw [hWeakCard, ← hUnionEq, Finset.card_biUnion hDisjBuckets]

/-! ### Strong attachments and `lem:23` -/

/-- Two distinct vertices `u, v` are strongly attached to `comp` in `G` if they have two
distinct neighbors in `comp`. -/
def IsStronglyAttached (G : SimpleGraph V) (comp : Finset V) (u v : V) : Prop :=
  u ≠ v ∧ ∃ x ∈ comp, ∃ y ∈ comp, x ≠ y ∧ G.Adj u x ∧ G.Adj v y

/-- A subset `strongSet ⊆ N_C(comp)` of size at least 2 whose consecutive pairs in cyclic order
along `cyc` are strongly attached to `comp`. -/
def IsStrongAttachment (G : SimpleGraph V) [DecidableRel G.Adj]
    (cyc : List V) (comp strongSet : Finset V) : Prop :=
  strongSet ⊆ openNeighborhood G comp cyc.toFinset ∧ 2 ≤ strongSet.card ∧
    ∀ r : Fin (sortedCycleIndices cyc strongSet).length,
      IsStronglyAttached G comp
        cyc[((sortedCycleIndices cyc strongSet)[r.val]).val]
        cyc[((sortedCycleIndices cyc strongSet)[(r.val + 1) % (sortedCycleIndices cyc strongSet).length]'(
          Nat.mod_lt _ (by have := r.isLt; omega))).val]

/-- Every vertex of `N_C(comp) \ strongSet` has degree exactly 1 into `comp` whenever
`strongSet` is a maximal strong attachment (`lem:23(i)`). -/
lemma weak_attachment_deg_eq_unit {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {comp strongSet : Finset V}
    (hNodup : cyc.Nodup) (hStrong : IsStrongAttachment G cyc comp strongSet)
    (hMax : ∀ other : Finset V, IsStrongAttachment G cyc comp other → other.card ≤ strongSet.card)
    {w : V} (hw : w ∈ openNeighborhood G comp cyc.toFinset \ strongSet) :
    degIn G comp w = 1 := by
  rw [Finset.mem_sdiff] at hw
  obtain ⟨hwCyc, xBase, hxBaseComp, hxBaseAdj⟩ := mem_openNeighborhood.mp hw.1
  have hGe : 1 ≤ degIn G comp w := by
    unfold degIn
    exact Finset.card_pos.mpr ⟨xBase, mem_neighborsIn.mpr ⟨hxBaseComp, SimpleGraph.Adj.symm hxBaseAdj⟩⟩
  by_contra hNe
  have hGePair : 2 ≤ degIn G comp w := by omega
  have hStrongWithAny : ∀ u ∈ openNeighborhood G comp cyc.toFinset, u ≠ w →
      IsStronglyAttached G comp u w ∧ IsStronglyAttached G comp w u := by
    intro u hu hUNeW
    obtain ⟨_, a, haComp, haAdj⟩ := mem_openNeighborhood.mp hu
    have hExOther : ∃ b ∈ neighborsIn G comp w, b ≠ a := by
      by_contra hNone
      push Not at hNone
      have hSub : neighborsIn G comp w ⊆ {a} := fun b hb => Finset.mem_singleton.mpr (hNone b hb)
      have hLe := Finset.card_le_card hSub
      rw [Finset.card_singleton] at hLe
      unfold degIn at hGePair
      omega
    obtain ⟨b, hbIn, hbNeA⟩ := hExOther
    rw [mem_neighborsIn] at hbIn
    exact ⟨⟨hUNeW, a, haComp, b, hbIn.1, hbNeA.symm, SimpleGraph.Adj.symm haAdj, hbIn.2⟩,
           ⟨hUNeW.symm, b, hbIn.1, a, haComp, hbNeA, hbIn.2, SimpleGraph.Adj.symm haAdj⟩⟩
  -- Show `insert w strongSet` is a strictly larger strong attachment!
  have hInsStrong : IsStrongAttachment G cyc comp (insert w strongSet) := by
    refine ⟨Finset.insert_subset hw.1 hStrong.1, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hw.2]; have := hStrong.2.1; omega
    · set idxsI := sortedCycleIndices cyc (insert w strongSet) with hIdxsIDef
      intro r
      have hRLtI : r.val < idxsI.length := r.isLt
      have hGetLtI : ∀ {i j : ℕ} (hi : i < idxsI.length) (hj : j < idxsI.length), i < j →
          (idxsI[i]'hi).val < (idxsI[j]'hj).val := fun hi hj hLt =>
        sortedCycleIndices_getElem_lt (by simpa [hIdxsIDef] using hi) (by simpa [hIdxsIDef] using hj) hLt
      have hPosLenI : 0 < idxsI.length := by omega
      let posA := idxsI[r.val]'hRLtI
      let posB := idxsI[(r.val + 1) % idxsI.length]'(Nat.mod_lt _ hPosLenI)
      have hPosAMem : cyc[posA.val] ∈ insert w strongSet :=
        sortedCycleIndices_mem.mp (List.getElem_mem hRLtI)
      have hPosBMem : cyc[posB.val] ∈ insert w strongSet :=
        sortedCycleIndices_mem.mp (List.getElem_mem (Nat.mod_lt _ hPosLenI))
      have hLenI : idxsI.length = (insert w strongSet).card :=
        sortedCycleIndices_length hNodup (Finset.Subset.trans (Finset.insert_subset hw.1 hStrong.1)
          openNeighborhood_subset)
      have hILenGe : 3 ≤ idxsI.length := by
        rw [hLenI, Finset.card_insert_of_notMem hw.2]; have := hStrong.2.1; omega
      have hPosNe : posA ≠ posB := by
        intro hEq
        have hIdxEq := (List.Nodup.getElem_inj_iff
          (Finset.sort_nodup _ (· ≤ ·))).mp hEq
        by_cases hWrap : r.val + 1 < idxsI.length
        · rw [Nat.mod_eq_of_lt hWrap] at hIdxEq; omega
        · have hAtEnd : r.val = idxsI.length - 1 := by omega
          have hMod : (r.val + 1) % idxsI.length = 0 := by
            rw [hAtEnd, Nat.sub_add_cancel hPosLenI, Nat.mod_self]
          rw [hMod] at hIdxEq; omega
      have hVertNe : cyc[posA.val] ≠ cyc[posB.val] := fun hEq =>
        hPosNe (Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hEq))
      by_cases hAW : cyc[posA.val] = w
      · have hBIn : cyc[posB.val] ∈ openNeighborhood G comp cyc.toFinset :=
          Finset.insert_subset hw.1 hStrong.1 hPosBMem
        have hBNeW : cyc[posB.val] ≠ w := fun h => hVertNe (hAW.trans h.symm)
        have hS := (hStrongWithAny cyc[posB.val] hBIn hBNeW).2
        change IsStronglyAttached G comp cyc[posA.val] cyc[posB.val]
        rwa [hAW]
      · by_cases hBW : cyc[posB.val] = w
        · have hAIn : cyc[posA.val] ∈ openNeighborhood G comp cyc.toFinset :=
            Finset.insert_subset hw.1 hStrong.1 hPosAMem
          have hANeW : cyc[posA.val] ≠ w := fun h => hVertNe (h.trans hBW.symm)
          have hS := (hStrongWithAny cyc[posA.val] hAIn hANeW).1
          change IsStronglyAttached G comp cyc[posA.val] cyc[posB.val]
          rwa [hBW]
        · have hAInS : cyc[posA.val] ∈ strongSet := by
            rcases Finset.mem_insert.mp hPosAMem with hEq | hIn
            · exact absurd hEq hAW
            · exact hIn
          have hBInS : cyc[posB.val] ∈ strongSet := by
            rcases Finset.mem_insert.mp hPosBMem with hEq | hIn
            · exact absurd hEq hBW
            · exact hIn
          set idxsS := sortedCycleIndices cyc strongSet with hIdxsSDef
          have hAMemS : posA ∈ idxsS := sortedCycleIndices_mem.mpr hAInS
          have hBMemS : posB ∈ idxsS := sortedCycleIndices_mem.mpr hBInS
          obtain ⟨kA, hkA, hEqA⟩ := List.getElem_of_mem hAMemS
          obtain ⟨kB, hkB, hEqB⟩ := List.getElem_of_mem hBMemS
          have hSLenPos : 0 < idxsS.length := by omega
          have hSLenGe : 2 ≤ idxsS.length := by
            have hSLen : idxsS.length = strongSet.card :=
              sortedCycleIndices_length hNodup (Finset.Subset.trans hStrong.1 openNeighborhood_subset)
            have := hStrong.2.1
            omega
          have hGetLtS : ∀ {i j : ℕ} (hi : i < idxsS.length) (hj : j < idxsS.length), i < j →
              (idxsS[i]'hi).val < (idxsS[j]'hj).val := fun hi hj hLt =>
            sortedCycleIndices_getElem_lt (by simpa [hIdxsSDef] using hi) (by simpa [hIdxsSDef] using hj) hLt
          have hNoBetween : ∀ p : Fin cyc.length, cyc[p.val] ∈ insert w strongSet →
              ¬ inOpenCycleArc cyc.length posA.val posB.val p.val := by
            intro p hp hOpen
            have hpMemI : p ∈ idxsI := sortedCycleIndices_mem.mpr hp
            obtain ⟨m, hm, hpm⟩ := List.getElem_of_mem hpMemI
            have hOpenM : inOpenCycleArc cyc.length (idxsI[r.val]'hRLtI).val
                (idxsI[(r.val + 1) % idxsI.length]'(Nat.mod_lt _ hPosLenI)).val
                (idxsI[m]'hm).val := by
              have hPVal : (idxsI[m]'hm).val = p.val := congrArg Fin.val hpm
              simpa only [posA, posB, hPVal] using hOpen
            by_cases hWrap : r.val + 1 < idxsI.length
            · have hMod : (r.val + 1) % idxsI.length = r.val + 1 := Nat.mod_eq_of_lt hWrap
              have hEqB' : idxsI[(r.val + 1) % idxsI.length]'(Nat.mod_lt _ hPosLenI) =
                  idxsI[r.val + 1]'hWrap := by congr 1
              rw [hEqB'] at hOpenM
              have hInc := hGetLtI hRLtI hWrap (by omega)
              unfold inOpenCycleArc cycleDist at hOpenM
              have hALt := (idxsI[r.val]'hRLtI).isLt
              have hBLt := (idxsI[r.val + 1]'hWrap).isLt
              have hMLt := (idxsI[m]'hm).isLt
              have hBet : (idxsI[r.val]'hRLtI).val < (idxsI[m]'hm).val ∧
                  (idxsI[m]'hm).val < (idxsI[r.val + 1]'hWrap).val := by
                split_ifs at hOpenM <;> omega
              by_cases hmLe : m ≤ r.val
              · have : (idxsI[m]'hm).val ≤ (idxsI[r.val]'hRLtI).val := by
                  rcases eq_or_lt_of_le hmLe with rfl | hLt
                  · exact le_rfl
                  · exact le_of_lt (hGetLtI hm hRLtI hLt)
                omega
              · have : (idxsI[r.val + 1]'hWrap).val ≤ (idxsI[m]'hm).val := by
                  rcases eq_or_lt_of_le (show r.val + 1 ≤ m by omega) with hEq | hLt
                  · simp [hEq]
                  · exact le_of_lt (hGetLtI hWrap hm hLt)
                omega
            · have hAtEnd : r.val = idxsI.length - 1 := by omega
              have hMod : (r.val + 1) % idxsI.length = 0 := by
                rw [hAtEnd, Nat.sub_add_cancel hPosLenI, Nat.mod_self]
              have hEqB' : idxsI[(r.val + 1) % idxsI.length]'(Nat.mod_lt _ hPosLenI) =
                  idxsI[0]'hPosLenI := by congr 1
              have hEndLtI : idxsI.length - 1 < idxsI.length := by omega
              have hEqA' : idxsI[r.val]'hRLtI = idxsI[idxsI.length - 1]'hEndLtI := by congr 1
              rw [hEqB', hEqA'] at hOpenM
              have hGt := hGetLtI hPosLenI hEndLtI (by omega)
              unfold inOpenCycleArc cycleDist at hOpenM
              have hALt := (idxsI[idxsI.length - 1]'hEndLtI).isLt
              have hBLt := (idxsI[0]'hPosLenI).isLt
              have hMLt := (idxsI[m]'hm).isLt
              have hOut : (idxsI[idxsI.length - 1]'hEndLtI).val < (idxsI[m]'hm).val ∨
                  (idxsI[m]'hm).val < (idxsI[0]'hPosLenI).val := by
                split_ifs at hOpenM <;> omega
              have hLo : (idxsI[0]'hPosLenI).val ≤ (idxsI[m]'hm).val := by
                by_cases hmEmpty : m = 0
                · simp [hmEmpty]
                · exact le_of_lt (hGetLtI hPosLenI hm (by omega))
              have hHi : (idxsI[m]'hm).val ≤ (idxsI[idxsI.length - 1]'hEndLtI).val := by
                by_cases hmEnd : m = idxsI.length - 1
                · simp [hmEnd]
                · exact le_of_lt (hGetLtI hm hEndLtI (by omega))
              omega
          let posSucc := idxsS[(kA + 1) % idxsS.length]'(Nat.mod_lt _ hSLenPos)
          have hSuccEqB : posSucc = posB := by
            by_contra hNeS
            have hSuccNeA : posSucc ≠ posA := by
              rw [← hEqA]
              intro hEq
              have hIdxEq := (List.Nodup.getElem_inj_iff
                (Finset.sort_nodup _ (· ≤ ·))).mp hEq
              by_cases hWrap : kA + 1 < idxsS.length
              · rw [Nat.mod_eq_of_lt hWrap] at hIdxEq; omega
              · have hAtEnd : kA = idxsS.length - 1 := by omega
                have hMod : (kA + 1) % idxsS.length = 0 := by
                  rw [hAtEnd, Nat.sub_add_cancel hSLenPos, Nat.mod_self]
                rw [hMod] at hIdxEq; omega
            have hSuccInS : cyc[posSucc.val] ∈ strongSet :=
              sortedCycleIndices_mem.mp (List.getElem_mem _)
            have hNotOpen : ¬ inOpenCycleArc cyc.length posA.val posB.val posSucc.val :=
              hNoBetween posSucc (Finset.mem_insert_of_mem hSuccInS)
            have hDistLt : cycleDist cyc.length posA.val posSucc.val <
                cycleDist cyc.length posA.val posB.val := by
              have hNeKB : kB ≠ kA := by
                intro hEq; apply hPosNe
                rw [← hEqA, ← hEqB]; congr 1; exact hEq.symm
              have hNeKSucc : kB ≠ (kA + 1) % idxsS.length := by
                intro hEq; apply hNeS
                rw [← hEqB]; dsimp only [posSucc]; congr 1; exact hEq.symm
              rw [← hEqA, ← hEqB]
              by_cases hWrap : kA + 1 < idxsS.length
              · have hMod : (kA + 1) % idxsS.length = kA + 1 := Nat.mod_eq_of_lt hWrap
                have hEqS : posSucc = idxsS[kA + 1]'hWrap := by dsimp only [posSucc]; congr 1
                rw [hEqS]
                have hIncA := hGetLtS hkA hWrap (by omega)
                by_cases hBGt : kA + 1 < kB
                · have hIncB := hGetLtS hWrap hkB hBGt
                  unfold cycleDist; split_ifs <;> omega
                · have hBLt : kB < kA := by omega
                  have hIncB := hGetLtS hkB hkA hBLt
                  have hALt := (idxsS[kA]'hkA).isLt
                  have hSLt := (idxsS[kA + 1]'hWrap).isLt
                  have hBLt' := (idxsS[kB]'hkB).isLt
                  unfold cycleDist; split_ifs <;> omega
              · have hAtEnd : kA = idxsS.length - 1 := by omega
                have hMod : (kA + 1) % idxsS.length = 0 := by
                  rw [hAtEnd, Nat.sub_add_cancel hSLenPos, Nat.mod_self]
                have hEqS : posSucc = idxsS[0]'hSLenPos := by dsimp only [posSucc]; congr 1
                rw [hEqS]
                have hBPos : 0 < kB := by omega
                have hBLtA : kB < kA := by omega
                have hIncA := hGetLtS hSLenPos hkB hBPos
                have hIncB := hGetLtS hkB hkA hBLtA
                have hALt := (idxsS[kA]'hkA).isLt
                have hSLt := (idxsS[0]'hSLenPos).isLt
                have hBLt' := (idxsS[kB]'hkB).isLt
                unfold cycleDist; split_ifs <;> omega
            have hDistPos : 0 < cycleDist cyc.length posA.val posSucc.val :=
              cycleDist_pos posA.isLt posSucc.isLt (fun h => hSuccNeA (Fin.ext h.symm))
            exact hNotOpen ⟨hDistPos, hDistLt⟩
          have hStrongK := hStrong.2.2 ⟨kA, hkA⟩
          change IsStronglyAttached G comp cyc[posA.val] cyc[posB.val]
          have hVertA : cyc[(idxsS[kA]'hkA).val] = cyc[posA.val] := by
            congr 1; exact congrArg Fin.val hEqA
          have hVertB : cyc[(idxsS[(kA + 1) % idxsS.length]'(Nat.mod_lt _ hSLenPos)).val] =
              cyc[posB.val] := by
            congr 1; exact congrArg Fin.val hSuccEqB
          rw [← hVertA, ← hVertB]
          exact hStrongK
  have hCardLe := hMax (insert w strongSet) hInsStrong
  rw [Finset.card_insert_of_notMem hw.2] at hCardLe
  omega

/-- Existence of a maximum strong attachment from `width ≥ 2` independent edges between `comp`
and `cyc`. -/
lemma exists_max_strongAttachment {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {comp : Finset V} {width : ℕ}
    (hNodup : cyc.Nodup) (hWidthGe : 2 ≤ width)
    (hMatch : ∃ (leftV rightV : Fin width → V),
      Function.Injective leftV ∧ Function.Injective rightV ∧
      ∀ idx, leftV idx ∈ comp ∧ rightV idx ∈ cyc.toFinset ∧ G.Adj (leftV idx) (rightV idx)) :
    ∃ strongSet : Finset V,
      IsStrongAttachment G cyc comp strongSet ∧
      width ≤ strongSet.card ∧
      ∀ other : Finset V, IsStrongAttachment G cyc comp other → other.card ≤ strongSet.card := by
  classical
  obtain ⟨leftV, rightV, hInjL, hInjR, hEdges⟩ := hMatch
  let seed : Finset V := Finset.univ.image rightV
  have hSeedCard : seed.card = width := by
    rw [Finset.card_image_of_injective _ hInjR, Finset.card_fin]
  have hSeedStrong : IsStrongAttachment G cyc comp seed := by
    refine ⟨?_, by omega, ?_⟩
    · intro w hw
      obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hw
      exact mem_openNeighborhood.mpr ⟨(hEdges idx).2.1, leftV idx, (hEdges idx).1, (hEdges idx).2.2⟩
    · intro r
      let idxs := sortedCycleIndices cyc seed
      have hRLt : r.val < idxs.length := r.isLt
      have hLen : idxs.length = width := by
        rw [sortedCycleIndices_length hNodup (fun w hw => by
          obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hw; exact (hEdges idx).2.1), hSeedCard]
      let pA := idxs[r.val]'hRLt
      let pB := idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ (by omega))
      have hpANe : pA ≠ pB := by
        intro hEq
        have hIdxEq := (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ (· ≤ ·))).mp hEq
        by_cases hWrap : r.val + 1 < idxs.length
        · rw [Nat.mod_eq_of_lt hWrap] at hIdxEq; omega
        · have hAtEnd : r.val = idxs.length - 1 := by omega
          have hMod : (r.val + 1) % idxs.length = 0 := by
            rw [hAtEnd, Nat.sub_add_cancel (by omega), Nat.mod_self]
          rw [hMod] at hIdxEq; omega
      have hVertNe : cyc[pA.val] ≠ cyc[pB.val] := fun hEq =>
        hpANe (Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hEq))
      have hModLt : (r.val + 1) % idxs.length < idxs.length := Nat.mod_lt _ (by omega)
      obtain ⟨iA, _, hEqA⟩ := Finset.mem_image.mp (sortedCycleIndices_mem.mp (List.getElem_mem hRLt))
      obtain ⟨iB, _, hEqB⟩ := Finset.mem_image.mp
        (sortedCycleIndices_mem.mp (List.getElem_mem hModLt))
      have hiNe : iA ≠ iB := fun hEq => hVertNe (hEqA.symm.trans (by rw [hEq]; exact hEqB))
      exact ⟨hVertNe, leftV iA, (hEdges iA).1, leftV iB, (hEdges iB).1,
        fun h => hiNe (hInjL h),
        SimpleGraph.Adj.symm (hEqA ▸ (hEdges iA).2.2),
        SimpleGraph.Adj.symm (hEqB ▸ (hEdges iB).2.2)⟩
  let allStrong := (cyc.toFinset.powerset).filter (fun s => IsStrongAttachment G cyc comp s)
  have hSeedMem : seed ∈ allStrong := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.Subset.trans hSeedStrong.1 openNeighborhood_subset, hSeedStrong⟩
  obtain ⟨best, hBestMem, hBestMax⟩ := Finset.exists_max_image allStrong Finset.card ⟨seed, hSeedMem⟩
  rw [Finset.mem_filter] at hBestMem
  refine ⟨best, hBestMem.2, ?_, ?_⟩
  · have hLe := hBestMax seed hSeedMem
    omega
  · intro other hOther
    have hOMem : other ∈ allStrong := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.Subset.trans hOther.1 openNeighborhood_subset, hOther⟩
    exact hBestMax other hOMem

/-- Splitting a through-path via an external vertex `pivot` (`pivot ∉ {src, dst}`, `pivot ∉ comp`)
having at least one neighbor in a connected `comp`: produces two through-paths `(src, comp, pivot)`
and `(pivot, comp, dst)` whose edge-lengths sum to at least `(mainPath.length - 1) + 2`. -/
lemma through_path_split_via_neighbor {G : SimpleGraph V} {comp : Finset V}
    (hConn : IsConnectedSubgraph G comp) {src dst pivot : V}
    (hSrcNot : src ∉ comp) (hDstNot : dst ∉ comp) (hPivNot : pivot ∉ comp)
    (hPivSrc : pivot ≠ src) (hPivDst : pivot ≠ dst)
    {mainPath : List V} (hMain : IsThroughPath G comp src dst mainPath)
    {attach : V} (hAttachComp : attach ∈ comp) (hAttachAdj : G.Adj pivot attach) :
    ∃ leftPath rightPath : List V,
      IsThroughPath G comp src pivot leftPath ∧
      IsThroughPath G comp pivot dst rightPath ∧
      (mainPath.length - 1) + 2 ≤ (leftPath.length - 1) + (rightPath.length - 1) := by
  have hMainLen : 3 ≤ mainPath.length := hMain.2.2.1
  have hMainStart : mainPath[0]'(by omega) = src := isSimplePath_head_getElem hMain.1 (by omega)
  have hMainEnd : mainPath[mainPath.length - 1]'(by omega) = dst :=
    isSimplePath_end_getElem hMain.1 (by omega)
  have hPivNotMain : pivot ∉ mainPath := by
    intro hIn
    obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hIn
    by_cases hkInit : k = 0
    · exact hPivSrc (hEq.symm.trans (by simpa [hkInit] using hMainStart))
    · by_cases hkEnd : k = mainPath.length - 1
      · exact hPivDst (hEq.symm.trans (by simpa [hkEnd] using hMainEnd))
      · exact hPivNot (hEq ▸ hMain.2.2.2 k (by omega) (by omega))
  -- Take a simple path in `comp` from `attach` to `mainPath[1] ∈ comp`, and stop at its initial
  -- hit of `mainPath`!
  have hInnerComp : mainPath[1]'(by omega) ∈ comp := hMain.2.2.2 1 (by omega) (by omega)
  obtain ⟨link, hLinkSub, hLinkHead, hLinkEnd⟩ := hConn.2 attach hAttachComp _ hInnerComp
  have hHitEx : ∃ k : ℕ, ∃ hk : k < link.length, link[k]'hk ∈ mainPath := by
    have hPos := isSimplePath_length_pos hLinkSub.1
    refine ⟨link.length - 1, by omega, ?_⟩
    rw [isSimplePath_end_getElem ⟨hLinkSub.1, hLinkHead, hLinkEnd⟩ hPos]
    exact List.getElem_mem (by omega)
  let hit := Nat.find hHitEx
  obtain ⟨hHitLt, hHitMain⟩ := Nat.find_spec hHitEx
  let stem := subpath link 0 hit
  have hStem := isSimplePathBetween_subpath hLinkSub.1 (Nat.zero_le _) hHitLt
  have hStemLen : stem.length = hit + 1 := by simpa [stem] using subpath_length (Nat.zero_le hit) hHitLt
  have hStemComp : ∀ v ∈ stem, v ∈ comp := fun v hv => hLinkSub.2 v (subpath_mem hv)
  have hStemStart : link[0]'(by omega) = attach :=
    isSimplePath_head_getElem ⟨hLinkSub.1, hLinkHead, hLinkEnd⟩ (by omega)
  have hStemDisj : ∀ v ∈ stem, v ∈ mainPath → v = link[hit]'hHitLt := by
    intro v hvS hvM
    obtain ⟨j, hj, hvj⟩ := List.getElem_of_mem hvS
    have hjLe : j ≤ hit := by omega
    have hGet : stem[j]'hj = link[j]'(by omega) := by
      simpa [stem] using subpath_getElem (path := link) (lo := 0) (hi := hit) (idx := j)
        (by simpa [stem] using hj)
    rw [hGet] at hvj
    by_cases hjLt : j < hit
    · exact absurd (hvj ▸ hvM) (fun hIn => Nat.find_min hHitEx hjLt ⟨by omega, hIn⟩)
    · have hEq : j = hit := by omega
      simp [← hvj, hEq]
  obtain ⟨mIdx, hmLt, hmEq⟩ := List.getElem_of_mem hHitMain
  have hmPos : 0 < mIdx := by
    by_contra hLe
    have hEq : mIdx = 0 := by omega
    have hSrcEq : link[hit]'hHitLt = src := hmEq.symm.trans (by simpa [hEq] using hMainStart)
    exact hSrcNot (hSrcEq ▸ hLinkSub.2 _ (List.getElem_mem hHitLt))
  have hmNotEnd : mIdx + 1 < mainPath.length := by
    by_contra hGe
    have hEq : mIdx = mainPath.length - 1 := by omega
    have hDstEq : link[hit]'hHitLt = dst := hmEq.symm.trans (by simpa [hEq] using hMainEnd)
    exact hDstNot (hDstEq ▸ hLinkSub.2 _ (List.getElem_mem hHitLt))
  -- Build `leftPath = subpath mainPath 0 mIdx ++ stem.reverse.tail ++ [pivot]`
  let pLeft := subpath mainPath 0 mIdx
  have hpLeft := isSimplePathBetween_subpath hMain.1.1 (Nat.zero_le mIdx) hmLt
  have hpLeftLen : pLeft.length = mIdx + 1 := by
    simpa [pLeft] using subpath_length (Nat.zero_le mIdx) hmLt
  have hStemPiv : IsSimplePathBetween G pivot (link[hit]'hHitLt) (pivot :: stem) := by
    refine isSimplePathBetween_cons ⟨hStem.1, by simpa [hStemStart] using hStem.2.1, hStem.2.2⟩
      hAttachAdj (fun hIn => hPivNot (hStemComp pivot hIn))
  have hStemPivRev : IsSimplePathBetween G (link[hit]'hHitLt) pivot (pivot :: stem).reverse :=
    isSimplePathBetween_reverse hStemPiv
  have hMeetL : ∀ v, v ∈ pLeft → v ∈ (pivot :: stem).reverse → v = link[hit]'hHitLt := by
    intro v hvL hvR
    rw [List.mem_reverse, List.mem_cons] at hvR
    rcases hvR with rfl | hvS
    · exact absurd (subpath_mem hvL) hPivNotMain
    · exact hStemDisj v hvS (subpath_mem hvL)
  let leftPath := pLeft ++ (pivot :: stem).reverse.tail
  have hLeftBetween : IsSimplePathBetween G src pivot leftPath := by
    have hL : IsSimplePathBetween G src (link[hit]'hHitLt) pLeft := by
      simpa [hMainStart, hmEq] using hpLeft
    exact isSimplePathBetween_append_tail hL hStemPivRev hMeetL
  have hLeftLen : leftPath.length = mIdx + 1 + stem.length := by
    simp [leftPath, List.length_append, hpLeftLen]
  have hLeftThrough : IsThroughPath G comp src pivot leftPath := by
    refine ⟨hLeftBetween, hPivSrc.symm, by omega, ?_⟩
    intro idx hLo hHi
    by_cases hInL : idx < pLeft.length
    · rw [List.getElem_append_left hInL]
      have hGet : pLeft[idx]'hInL = mainPath[idx]'(by omega) := by
        simpa [pLeft] using subpath_getElem (path := mainPath) (lo := 0) (hi := mIdx) (idx := idx)
          (by simpa [pLeft] using hInL)
      rw [hGet]
      exact hMain.2.2.2 idx hLo (by omega)
    · rw [List.getElem_append_right (by omega)]
      have hMemRev : (pivot :: stem).reverse.tail[idx - pLeft.length]'(by
          simp only [leftPath, List.length_append] at hHi; omega) ∈ (pivot :: stem).reverse :=
        List.mem_of_mem_tail (List.getElem_mem _)
      rw [List.mem_reverse, List.mem_cons] at hMemRev
      rcases hMemRev with hEqPiv | hInStem
      · exfalso
        have hEndL : leftPath[leftPath.length - 1]'(by omega) = pivot :=
          isSimplePath_end_getElem hLeftBetween (by omega)
        have hAtIdx : leftPath[idx]'(by omega) = pivot := by
          rw [List.getElem_append_right (by omega)]
          exact hEqPiv
        have hIdxEq := (List.Nodup.getElem_inj_iff hLeftBetween.1.2.1).mp (hAtIdx.trans hEndL.symm)
        omega
      · exact hStemComp _ hInStem
  -- Build `rightPath = (pivot :: stem) ++ (subpath mainPath mIdx (mainPath.length - 1)).tail`
  let pRight := subpath mainPath mIdx (mainPath.length - 1)
  have hpRight := isSimplePathBetween_subpath hMain.1.1 (by omega : mIdx ≤ mainPath.length - 1)
    (by omega)
  have hpRightLen : pRight.length = mainPath.length - 1 - mIdx + 1 := by
    simpa [pRight] using subpath_length (by omega : mIdx ≤ mainPath.length - 1) (by omega)
  have hMeetR : ∀ v, v ∈ (pivot :: stem) → v ∈ pRight → v = link[hit]'hHitLt := by
    intro v hvL hvR
    rcases List.mem_cons.mp hvL with rfl | hvS
    · exact absurd (subpath_mem hvR) hPivNotMain
    · exact hStemDisj v hvS (subpath_mem hvR)
  let rightPath := (pivot :: stem) ++ pRight.tail
  have hRightBetween : IsSimplePathBetween G pivot dst rightPath := by
    have hR : IsSimplePathBetween G (link[hit]'hHitLt) dst pRight := by
      simpa [hMainEnd, hmEq] using hpRight
    exact isSimplePathBetween_append_tail hStemPiv hR hMeetR
  have hRightLen : rightPath.length = stem.length + 1 + (mainPath.length - 1 - mIdx) := by
    simp only [rightPath, List.length_append, List.length_cons, List.length_tail, hpRightLen]
    omega
  have hRightThrough : IsThroughPath G comp pivot dst rightPath := by
    refine ⟨hRightBetween, hPivDst, by omega, ?_⟩
    intro idx hLo hHi
    by_cases hInS : idx < (pivot :: stem).length
    · rw [List.getElem_append_left hInS]
      have hMem : (pivot :: stem)[idx]'hInS ∈ stem := by
        cases idx with
        | zero => omega
        | succ k => simp only [List.getElem_cons_succ]; exact List.getElem_mem _
      exact hStemComp _ hMem
    · rw [List.getElem_append_right (by omega)]
      rw [List.getElem_tail]
      have hSubIdx : idx - (pivot :: stem).length + 1 < pRight.length := by
        simp only [rightPath, List.length_append, List.length_tail, List.length_cons] at hHi
        simp only [List.length_cons] at hInS ⊢
        omega
      have hGet : pRight[idx - (pivot :: stem).length + 1]'hSubIdx =
          mainPath[mIdx + (idx - (pivot :: stem).length + 1)]'(by omega) := by
        simpa [pRight] using subpath_getElem (path := mainPath) (lo := mIdx)
          (hi := mainPath.length - 1) (idx := idx - (pivot :: stem).length + 1)
          (by simpa [pRight] using hSubIdx)
      rw [hGet]
      exact hMain.2.2.2 _ (by omega) (by
        simp only [List.length_cons] at hInS ⊢
        omega)
  refine ⟨leftPath, rightPath, hLeftThrough, hRightThrough, ?_⟩
  omega

/-- Segment lower bound with weak interior attachments (used in BOTH `lem:23(ii)` and `thm:24`):
if every sub-arc inside `[posA, posB]` obeys local maximality for through-paths, then any
through-path `mainPath` between `cyc[posA]` and `cyc[posB]` satisfies
`(mainPath.length - 1) + 2 * weakSub.card ≤ cycleDist cyc.length posA posB`. -/
lemma segment_len_ge_through_add_double_weak {G : SimpleGraph V} {cyc : List V}
    {comp : Finset V} (hNodup : cyc.Nodup) (hConn : IsConnectedSubgraph G comp)
    (hDisj : Disjoint comp cyc.toFinset)
    {posA posB : Fin cyc.length} (hPosNe : posA ≠ posB)
    {weakSub : Finset (Fin cyc.length)}
    (hWeakOpen : ∀ p ∈ weakSub, inOpenCycleArc cyc.length posA.val posB.val p.val)
    (hWeakNbr : ∀ p ∈ weakSub, ∃ z ∈ comp, G.Adj cyc[p.val] z)
    (hArcMax : ∀ (p q : Fin cyc.length) (path : List V),
      (p = posA ∨ inOpenCycleArc cyc.length posA.val posB.val p.val) →
      (q = posB ∨ inOpenCycleArc cyc.length posA.val posB.val q.val) →
      (p = posA ∨ q = posB ∨ cycleDist cyc.length posA.val p.val < cycleDist cyc.length posA.val q.val) →
      IsThroughPath G comp cyc[p.val] cyc[q.val] path →
      path.length - 1 ≤ cycleDist cyc.length p.val q.val)
    {mainPath : List V} (hMain : IsThroughPath G comp cyc[posA.val] cyc[posB.val] mainPath) :
    (mainPath.length - 1) + 2 * weakSub.card ≤ cycleDist cyc.length posA.val posB.val := by
  have hAux : ∀ (cnt : ℕ) (pB : Fin cyc.length) (wSub : Finset (Fin cyc.length))
      (mPath : List V),
      wSub.card = cnt →
      posA ≠ pB →
      (pB = posB ∨ inOpenCycleArc cyc.length posA.val posB.val pB.val) →
      (∀ p ∈ wSub, inOpenCycleArc cyc.length posA.val pB.val p.val) →
      (∀ p ∈ wSub, ∃ z ∈ comp, G.Adj cyc[p.val] z) →
      IsThroughPath G comp cyc[posA.val] cyc[pB.val] mPath →
      (mPath.length - 1) + 2 * wSub.card ≤ cycleDist cyc.length posA.val pB.val := by
    intro cnt
    induction cnt with
    | zero =>
      intro pB wSub mPath hCnt hNe hPBIn _ _ hM
      rw [hCnt]
      have hLe := hArcMax posA pB mPath (Or.inl rfl) hPBIn (Or.inl rfl) hM
      omega
    | succ k ih =>
      intro pB wSub mPath hCnt hNe hPBIn hWOpen hWNbr hM
      have hWNe : wSub.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨splitPos, hSplitMem, hSplitMax⟩ :=
        Finset.exists_max_image wSub (fun p => cycleDist cyc.length posA.val p.val) hWNe
      have hSplitOpenPB := hWOpen splitPos hSplitMem
      have hSplitOpenB : inOpenCycleArc cyc.length posA.val posB.val splitPos.val := by
        rcases hPBIn with rfl | hPBOpen
        · exact hSplitOpenPB
        · exact inOpenCycleArc_trans_left posA.isLt posB.isLt pB.isLt splitPos.isLt hPBOpen hSplitOpenPB
      have hSplitNeA : splitPos ≠ posA := by
        intro hEq
        have := hSplitOpenPB.1
        rw [hEq] at this
        unfold cycleDist at this
        simp at this
      have hSplitNeB : splitPos ≠ pB := by
        intro hEq
        have := hSplitOpenPB.2
        rw [hEq] at this
        exact lt_irrefl _ this
      obtain ⟨attach, hAttachComp, hAttachAdj⟩ := hWNbr splitPos hSplitMem
      have hNotComp : ∀ q : Fin cyc.length, cyc[q.val] ∉ comp := fun q hIn =>
        Finset.disjoint_left.mp hDisj hIn (List.mem_toFinset.mpr (List.getElem_mem q.isLt))
      have hVertNeA : cyc[splitPos.val] ≠ cyc[posA.val] := fun h =>
        hSplitNeA (Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp h))
      have hVertNeB : cyc[splitPos.val] ≠ cyc[pB.val] := fun h =>
        hSplitNeB (Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp h))
      obtain ⟨leftPath, rightPath, hLeft, hRight, hSplitSum⟩ :=
        through_path_split_via_neighbor hConn (hNotComp posA) (hNotComp pB) (hNotComp splitPos)
          hVertNeA hVertNeB hM hAttachComp hAttachAdj
      let wRest := wSub.erase splitPos
      have hRestCard : wRest.card = k := by
        rw [Finset.card_erase_of_mem hSplitMem]; omega
      have hRestOpen : ∀ p ∈ wRest, inOpenCycleArc cyc.length posA.val splitPos.val p.val := by
        intro p hp
        rw [Finset.mem_erase] at hp
        have hpOpen := hWOpen p hp.2
        have hLe := hSplitMax p hp.2
        have hNeDist : cycleDist cyc.length posA.val p.val ≠
            cycleDist cyc.length posA.val splitPos.val := by
          intro hEq
          have hValEq : p.val = splitPos.val := by
            unfold cycleDist at hEq
            have hALt := posA.isLt; have hPLt := p.isLt; have hSLt := splitPos.isLt
            split_ifs at hEq <;> omega
          exact hp.1 (Fin.ext hValEq)
        exact ⟨hpOpen.1, lt_of_le_of_ne hLe hNeDist⟩
      have hLeftBound := ih splitPos wRest leftPath hRestCard hSplitNeA.symm (Or.inr hSplitOpenB)
        hRestOpen (fun p hp => hWNbr p (Finset.mem_of_mem_erase hp)) hLeft
      have hRightBound : rightPath.length - 1 ≤ cycleDist cyc.length splitPos.val pB.val := by
        apply hArcMax splitPos pB rightPath (Or.inr hSplitOpenB) hPBIn
        · rcases hPBIn with rfl | _
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr hSplitOpenPB.2)
        · exact hRight
      have hDistSum := cycleDist_add_inOpenCycleArc posA.isLt pB.isLt splitPos.isLt hSplitOpenPB
      omega
  exact hAux weakSub.card posB weakSub mainPath rfl hPosNe (Or.inl rfl) hWeakOpen hWeakNbr hMain

/-- Fan's `lem:23(ii)`: if `cyc` is locally longest with respect to `comp`, `strongSet` is a
strong attachment of `comp` to `cyc`, and for each consecutive pair `(u_r, u_{r+1})` on `cyc`
we have a witness through-path of edge-length `segLen r`, then
`∑ r, segLen r + 2 * |(N_C(comp) \ strongSet)| ≤ cyc.length`. -/
theorem cycle_len_ge_sum_through_add_weak {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {comp strongSet : Finset V}
    (hLocal : IsLocallyLongestCycle G cyc comp)
    (hStrong : IsStrongAttachment G cyc comp strongSet)
    {segLen : Fin (sortedCycleIndices cyc strongSet).length → ℕ}
    (hSeg : ∀ r : Fin (sortedCycleIndices cyc strongSet).length,
      ∃ path : List V,
        IsThroughPath G comp
          cyc[((sortedCycleIndices cyc strongSet)[r.val]).val]
          cyc[((sortedCycleIndices cyc strongSet)[(r.val + 1) % (sortedCycleIndices cyc strongSet).length]'(
            Nat.mod_lt _ (by have := r.isLt; omega))).val]
          path ∧ segLen r ≤ path.length - 1) :
    (∑ r : Fin (sortedCycleIndices cyc strongSet).length, segLen r) +
      2 * (openNeighborhood G comp cyc.toFinset \ strongSet).card ≤ cyc.length := by
  let idxs := sortedCycleIndices cyc strongSet
  have hSubCyc : strongSet ⊆ cyc.toFinset := Finset.Subset.trans hStrong.1 openNeighborhood_subset
  have hLen : idxs.length = strongSet.card := sortedCycleIndices_length hLocal.1.2.1 hSubCyc
  have hStrongGe := hStrong.2.1
  have hLenGe : 2 ≤ idxs.length := by omega
  have hPosLen : 0 < idxs.length := by omega
  have hDisjCompCyc : Disjoint comp cyc.toFinset :=
    Finset.disjoint_of_subset_left hLocal.2.1.1 Finset.sdiff_disjoint
  let weakSet := openNeighborhood G comp cyc.toFinset \ strongSet
  have hWeakSubCyc : weakSet ⊆ cyc.toFinset :=
    Finset.Subset.trans Finset.sdiff_subset openNeighborhood_subset
  have hWeakCard := card_eq_sum_inOpenCycleArc hLocal.1.2.1 hSubCyc hWeakSubCyc
    Finset.disjoint_sdiff hStrong.2.1
  have hSegSum := cycle_len_eq_sum_segments hLocal.1.2.1 hSubCyc hStrong.2.1
  have hPerSeg : ∀ r : Fin idxs.length,
      segLen r + 2 * (Finset.univ.filter (fun pos : Fin cyc.length =>
        cyc[pos.val] ∈ weakSet ∧
        inOpenCycleArc cyc.length (idxs[r.val]).val
          (idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val pos.val)).card ≤
      cycleDist cyc.length (idxs[r.val]).val
        (idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val := by
    intro r
    obtain ⟨mainPath, hMain, hLeLen⟩ := hSeg r
    let posA := idxs[r.val]
    let posB := idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)
    have hPosNe : posA ≠ posB := by
      intro hEq
      have hIdxEq := (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ (· ≤ ·))).mp hEq
      by_cases hWrap : r.val + 1 < idxs.length
      · rw [Nat.mod_eq_of_lt hWrap] at hIdxEq; omega
      · have hAtEnd : r.val = idxs.length - 1 := by omega
        have hMod : (r.val + 1) % idxs.length = 0 := by
          rw [hAtEnd, Nat.sub_add_cancel hPosLen, Nat.mod_self]
        rw [hMod] at hIdxEq; omega
    let wSub := Finset.univ.filter (fun pos : Fin cyc.length =>
      cyc[pos.val] ∈ weakSet ∧ inOpenCycleArc cyc.length posA.val posB.val pos.val)
    have hBound := segment_len_ge_through_add_double_weak hLocal.1.2.1 hLocal.2.1.2.1
      hDisjCompCyc hPosNe (weakSub := wSub)
      (fun p hp => (Finset.mem_filter.mp hp).2.2)
      (fun p hp => by
        have hpW := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).2.1).1
        obtain ⟨_, z, hzComp, hzAdj⟩ := mem_openNeighborhood.mp hpW
        exact ⟨z, hzComp, SimpleGraph.Adj.symm hzAdj⟩)
      (fun p q path _ _ _ hThrough => hLocal.2.2 p q path hThrough)
      hMain
    exact le_trans (Nat.add_le_add_right hLeLen _) hBound
  have hSumLe := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hPerSeg r)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hSumLe
  have hWeakEq :
      ∑ r : Fin idxs.length,
        (Finset.univ.filter (fun pos : Fin cyc.length =>
          cyc[pos.val] ∈ weakSet ∧
          inOpenCycleArc cyc.length (idxs[r.val]).val
            (idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val pos.val)).card =
      weakSet.card := hWeakCard.symm
  rw [hWeakEq] at hSumLe
  linarith [hSegSum]

/-- Uniform-gap corollary of `lem:23(ii)`: if every distinct pair in `comp` has an internal
path of edge-length at least `innerMin` (so every strongly attached pair has a through-path
of edge-length at least `innerMin + 2`), then
`(innerMin + 2) * strongSet.card + 2 * |(N_C(comp) \ strongSet)| ≤ cyc.length`. -/
theorem cycle_len_ge_strong_weak {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {comp strongSet : Finset V} {innerMin : ℕ}
    (hLocal : IsLocallyLongestCycle G cyc comp)
    (hStrong : IsStrongAttachment G cyc comp strongSet)
    (hInner : ∀ u ∈ comp, ∀ v ∈ comp, u ≠ v →
      ∃ p : List V, PathInSubgraph G comp p ∧ p.head? = some u ∧ p.getLast? = some v ∧
        innerMin + 1 ≤ p.length) :
    (innerMin + 2) * strongSet.card +
      2 * (openNeighborhood G comp cyc.toFinset \ strongSet).card ≤ cyc.length := by
  have hDisjCompCyc : Disjoint comp cyc.toFinset :=
    Finset.disjoint_of_subset_left hLocal.2.1.1 Finset.sdiff_disjoint
  have hSubCyc : strongSet ⊆ cyc.toFinset := Finset.Subset.trans hStrong.1 openNeighborhood_subset
  have hLen := sortedCycleIndices_length hLocal.1.2.1 hSubCyc
  have hBound := cycle_len_ge_sum_through_add_weak hLocal hStrong
    (segLen := fun _ => innerMin + 2) (by
      intro r
      obtain ⟨hNe, x, hxComp, y, hyComp, hxyNe, hAdjX, hAdjY⟩ := hStrong.2.2 r
      obtain ⟨corePath, hCoreSub, hCoreHead, hCoreEnd, hCoreLen⟩ := hInner x hxComp y hyComp hxyNe
      let posA := (sortedCycleIndices cyc strongSet)[r.val]
      let posB := (sortedCycleIndices cyc strongSet)[(r.val + 1) % (sortedCycleIndices cyc strongSet).length]'(
        Nat.mod_lt _ (by have := r.isLt; omega))
      have hANotInner : cyc[posA.val] ∉ corePath := fun hIn =>
        Finset.disjoint_left.mp hDisjCompCyc (hCoreSub.2 _ hIn)
          (List.mem_toFinset.mpr (List.getElem_mem posA.isLt))
      have hBNotInner : cyc[posB.val] ∉ corePath := fun hIn =>
        Finset.disjoint_left.mp hDisjCompCyc (hCoreSub.2 _ hIn)
          (List.mem_toFinset.mpr (List.getElem_mem posB.isLt))
      have hLeftCons := isSimplePathBetween_cons ⟨hCoreSub.1, hCoreHead, hCoreEnd⟩ hAdjX hANotInner
      have hFull := isSimplePathBetween_append_tail hLeftCons
        (isSimplePathBetween_pair (SimpleGraph.Adj.symm hAdjY)) (by
          intro v hvL hvR
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hvR
          rcases hvR with rfl | rfl
          · rfl
          · rcases List.mem_cons.mp hvL with hEq | hInM
            · exact absurd hEq.symm hNe
            · exact absurd hInM hBNotInner)
      refine ⟨(cyc[posA.val] :: corePath) ++ [y, cyc[posB.val]].tail,
        ⟨hFull, hNe, by simp; omega, ?_⟩, by simp; omega⟩
      intro idx hLo hHi
      simp only [List.tail_cons, List.length_append, List.length_cons, List.length_nil] at hHi
      have hInL : idx < (cyc[posA.val] :: corePath).length := by simp; omega
      rw [List.getElem_append_left hInL]
      cases idx with
      | zero => omega
      | succ k =>
        simp only [List.getElem_cons_succ]
        exact hCoreSub.2 _ (List.getElem_mem _))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hLen] at hBound
  linarith

/-! ### Linked-set cycle counting bound (`eq:41-counting`) -/

/-- Ma–Ning–Zhao `eq:41-counting`: if `cyc` is locally longest w.r.t. `comp`, `basePath` is a
simple path in `comp`, `linkEnd : Fin basePath.length → V` is injective with image `attachSet ⊆ comp`,
and `linkPath i` are pairwise vertex-disjoint simple paths in `comp` from `linkEnd i` to
`basePath[i]` meeting `basePath` only at `basePath[i]`, then whenever
`2 ≤ |N_C(attachSet)|`, we have `e(attachSet, C) + |N_C(attachSet)| ≤ |C|`. -/
theorem cycle_len_ge_edges_add_neighbors_of_linked {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc basePath : List V} {comp attachSet : Finset V}
    (hLocal : IsLocallyLongestCycle G cyc comp)
    (hBase : PathInSubgraph G comp basePath)
    {linkEnd : Fin basePath.length → V} (hInj : Function.Injective linkEnd)
    (hImg : Finset.univ.image linkEnd = attachSet)
    {linkPath : Fin basePath.length → List V}
    (hLinkPath : ∀ i : Fin basePath.length,
      PathInSubgraph G comp (linkPath i) ∧
      (linkPath i).head? = some (linkEnd i) ∧
      (linkPath i).getLast? = some basePath[i.val] ∧
      ∀ v ∈ linkPath i, v ∈ basePath → v = basePath[i.val])
    (hLinkDisj : ∀ i j : Fin basePath.length, i ≠ j → ∀ v ∈ linkPath i, v ∉ linkPath j)
    (hNbrGe : 2 ≤ (openNeighborhood G attachSet cyc.toFinset).card) :
    edgesBetween G attachSet cyc.toFinset +
      (openNeighborhood G attachSet cyc.toFinset).card ≤ cyc.length := by
  let nbrSet := openNeighborhood G attachSet cyc.toFinset
  have hSubCyc : nbrSet ⊆ cyc.toFinset := openNeighborhood_subset
  let idxs := sortedCycleIndices cyc nbrSet
  have hLen : idxs.length = nbrSet.card := sortedCycleIndices_length hLocal.1.2.1 hSubCyc
  have hNbrGe' : 2 ≤ nbrSet.card := hNbrGe
  have hPosLen : 0 < idxs.length := by omega
  have hDisjCompCyc : Disjoint comp cyc.toFinset :=
    Finset.disjoint_of_subset_left hLocal.2.1.1 Finset.sdiff_disjoint
  have hAttachSubComp : attachSet ⊆ comp := by
    intro u hu
    rw [← hImg] at hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact (hLinkPath i).1.2 _ (isSimplePathBetween_mem_src ⟨(hLinkPath i).1.1,
      (hLinkPath i).2.1, (hLinkPath i).2.2.1⟩)
  -- For each cyclic segment `r`, prove `deg_U(x_r) + deg_U(x_{r+1}) + 2 ≤ 2 * |C[x_r, x_{r+1}]|`
  have hPerSeg : ∀ r : Fin idxs.length,
      degIn G attachSet cyc[(idxs[r.val]).val] +
        degIn G attachSet cyc[(idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val] + 2 ≤
      2 * cycleDist cyc.length (idxs[r.val]).val
        (idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val := by
    intro r
    let posA := idxs[r.val]
    let posB := idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)
    let xA := cyc[posA.val]
    let xB := cyc[posB.val]
    have hPosNe : posA ≠ posB := by
      intro hEq
      have hIdxEq := (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ (· ≤ ·))).mp hEq
      by_cases hWrap : r.val + 1 < idxs.length
      · rw [Nat.mod_eq_of_lt hWrap] at hIdxEq; omega
      · have hAtEnd : r.val = idxs.length - 1 := by omega
        have hMod : (r.val + 1) % idxs.length = 0 := by
          rw [hAtEnd, Nat.sub_add_cancel hPosLen, Nat.mod_self]
        rw [hMod] at hIdxEq; omega
    have hXNe : xA ≠ xB := fun h => hPosNe (Fin.ext ((List.Nodup.getElem_inj_iff hLocal.1.2.1).mp h))
    let setA : Finset ℕ := (Finset.univ.filter (fun i : Fin basePath.length => G.Adj xA (linkEnd i))).image Fin.val
    let setB : Finset ℕ := (Finset.univ.filter (fun i : Fin basePath.length => G.Adj xB (linkEnd i))).image Fin.val
    have hCardA : setA.card = degIn G attachSet xA := by
      rw [Finset.card_image_of_injective _ Fin.val_injective]
      unfold degIn
      refine Finset.card_bij (fun i _ => linkEnd i) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi
        exact mem_neighborsIn.mpr ⟨hImg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i), hi.2⟩
      · intro iA _ iB _ hEq; exact hInj hEq
      · intro u hu
        rw [mem_neighborsIn] at hu
        rw [← hImg] at hu
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu.1
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu.2⟩, rfl⟩
    have hCardB : setB.card = degIn G attachSet xB := by
      rw [Finset.card_image_of_injective _ Fin.val_injective]
      unfold degIn
      refine Finset.card_bij (fun i _ => linkEnd i) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi
        exact mem_neighborsIn.mpr ⟨hImg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i), hi.2⟩
      · intro iA _ iB _ hEq; exact hInj hEq
      · intro u hu
        rw [mem_neighborsIn] at hu
        rw [← hImg] at hu
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu.1
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu.2⟩, rfl⟩
    have hNeA : setA.Nonempty := by
      apply Finset.card_pos.mp
      rw [hCardA]
      obtain ⟨_, u, huAtt, huAdj⟩ := mem_openNeighborhood.mp
        (sortedCycleIndices_mem.mp (List.getElem_mem r.isLt))
      exact Finset.card_pos.mpr ⟨u, mem_neighborsIn.mpr ⟨huAtt, SimpleGraph.Adj.symm huAdj⟩⟩
    have hNeB : setB.Nonempty := by
      apply Finset.card_pos.mp
      rw [hCardB]
      obtain ⟨_, u, huAtt, huAdj⟩ := mem_openNeighborhood.mp
        (sortedCycleIndices_mem.mp (List.getElem_mem (Nat.mod_lt _ hPosLen)))
      exact Finset.card_pos.mpr ⟨u, mem_neighborsIn.mpr ⟨huAtt, SimpleGraph.Adj.symm huAdj⟩⟩
    obtain ⟨mA, hmA, mB, hmB, hDist⟩ := exists_far_pair_in_index_sets hNeA hNeB
    rw [hCardA, hCardB] at hDist
    obtain ⟨iA, hiA, rfl⟩ := Finset.mem_image.mp hmA
    obtain ⟨iB, hiB, rfl⟩ := Finset.mem_image.mp hmB
    have hAdjA : G.Adj xA (linkEnd iA) := (Finset.mem_filter.mp hiA).2
    have hAdjB : G.Adj xB (linkEnd iB) := (Finset.mem_filter.mp hiB).2
    by_cases hEqIdx : iA = iB
    · -- `mA = mB`, so `deg_U(xA) + deg_U(xB) ≤ 2`, and 2-edge path `[xA, linkEnd iA, xB]` suffices!
      subst hEqIdx
      have hNotCyc : linkEnd iA ∉ cyc.toFinset :=
        Finset.disjoint_left.mp hDisjCompCyc
          (hAttachSubComp (hImg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ iA)))
      have hANeL : xA ≠ linkEnd iA := G.ne_of_adj hAdjA
      have hBNeL : xB ≠ linkEnd iA := G.ne_of_adj hAdjB
      have hPairPath : IsThroughPath G comp xA xB [xA, linkEnd iA, xB] := by
        have hP := isSimplePathBetween_cons (isSimplePathBetween_pair (SimpleGraph.Adj.symm hAdjB))
          hAdjA (by simp [hANeL, hXNe])
        refine ⟨hP, hXNe, by simp, ?_⟩
        intro k hkLo hkHi
        have hkEq : k = 1 := by simp at hkHi; omega
        subst hkEq
        exact hAttachSubComp (hImg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ iA))
      have hLoc : 2 ≤ cycleDist cyc.length posA.val posB.val := by
        simpa using hLocal.2.2 posA posB [xA, linkEnd iA, xB] hPairPath
      have hDegSum : degIn G attachSet xA + degIn G attachSet xB ≤ 2 := by
        simpa using hDist
      change degIn G attachSet xA + degIn G attachSet xB + 2 ≤
        2 * cycleDist cyc.length posA.val posB.val
      omega
    · -- `iA ≠ iB`: concatenate `[xA] ++ linkPath iA ++ baseSeg ++ (linkPath iB).reverse ++ [xB]`
      let baseSeg := if hLe : iA.val ≤ iB.val then subpath basePath iA.val iB.val
        else (subpath basePath iB.val iA.val).reverse
      have hBaseSeg : IsSimplePathBetween G basePath[iA.val] basePath[iB.val] baseSeg := by
        dsimp only [baseSeg]
        split_ifs with hLe
        · exact isSimplePathBetween_subpath hBase.1 hLe iB.isLt
        · exact isSimplePathBetween_reverse
            (isSimplePathBetween_subpath hBase.1 (by omega) iA.isLt)
      have hBaseSegSub : ∀ v ∈ baseSeg, v ∈ basePath := by
        intro v hv
        dsimp only [baseSeg] at hv
        split_ifs at hv with hLe
        · exact subpath_mem hv
        · exact subpath_mem (List.mem_reverse.mp hv)
      have hBaseSegLen : baseSeg.length =
          (if iA.val ≤ iB.val then iB.val - iA.val else iA.val - iB.val) + 1 := by
        dsimp only [baseSeg]
        split_ifs with hLe
        · exact subpath_length hLe iB.isLt
        · rw [List.length_reverse, subpath_length (by omega) iA.isLt]
      have hLinkPathA : IsSimplePathBetween G (linkEnd iA) basePath[iA.val] (linkPath iA) :=
        ⟨(hLinkPath iA).1.1, (hLinkPath iA).2.1, (hLinkPath iA).2.2.1⟩
      have hLinkPathB : IsSimplePathBetween G basePath[iB.val] (linkEnd iB) (linkPath iB).reverse :=
        isSimplePathBetween_reverse
          ⟨(hLinkPath iB).1.1, (hLinkPath iB).2.1, (hLinkPath iB).2.2.1⟩
      have hPathAB := isSimplePathBetween_append_tail hLinkPathA hBaseSeg
        (fun v hvL hvR => (hLinkPath iA).2.2.2 v hvL (hBaseSegSub v hvR))
      have hPathABC := isSimplePathBetween_append_tail hPathAB hLinkPathB (by
        intro v hvL hvR
        rw [List.mem_reverse] at hvR
        rcases List.mem_append.mp hvL with hvLA | hvB
        · exact absurd hvR (hLinkDisj iA iB hEqIdx v hvLA)
        · exact (hLinkPath iB).2.2.2 v hvR (hBaseSegSub v (List.mem_of_mem_tail hvB)))
      have hPathABCComp : ∀ v ∈ (linkPath iA ++ baseSeg.tail) ++ (linkPath iB).reverse.tail, v ∈ comp := by
        intro v hv
        rcases List.mem_append.mp hv with hvL | hvR
        · rcases List.mem_append.mp hvL with hvA | hvB
          · exact (hLinkPath iA).1.2 v hvA
          · exact hBase.2 v (hBaseSegSub v (List.mem_of_mem_tail hvB))
        · exact (hLinkPath iB).1.2 v (List.mem_reverse.mp (List.mem_of_mem_tail hvR))
      have hXANot : xA ∉ (linkPath iA ++ baseSeg.tail) ++ (linkPath iB).reverse.tail := fun hIn =>
        Finset.disjoint_left.mp hDisjCompCyc (hPathABCComp xA hIn)
          (List.mem_toFinset.mpr (List.getElem_mem posA.isLt))
      have hXBNot : xB ∉ (linkPath iA ++ baseSeg.tail) ++ (linkPath iB).reverse.tail := fun hIn =>
        Finset.disjoint_left.mp hDisjCompCyc (hPathABCComp xB hIn)
          (List.mem_toFinset.mpr (List.getElem_mem posB.isLt))
      let full := (xA :: ((linkPath iA ++ baseSeg.tail) ++ (linkPath iB).reverse.tail)) ++ [xB]
      have hCons := isSimplePathBetween_cons hPathABC hAdjA hXANot
      have hFull := isSimplePathBetween_append_tail hCons
        (isSimplePathBetween_pair (SimpleGraph.Adj.symm hAdjB)) (by
          intro v hvL hvR
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hvR
          rcases hvR with rfl | rfl
          · rfl
          · rcases List.mem_cons.mp hvL with hEq | hIn
            · exact absurd hEq.symm hXNe
            · exact absurd hIn hXBNot)
      have hLinkAPos := isSimplePath_length_pos (hLinkPath iA).1.1
      have hLinkBPos := isSimplePath_length_pos (hLinkPath iB).1.1
      have hFullLen : (if iA.val ≤ iB.val then iB.val - iA.val else iA.val - iB.val) + 3 ≤
          full.length := by
        simp only [full, List.length_append, List.length_cons, List.length_nil, List.length_tail,
          List.length_reverse, hBaseSegLen]
        omega
      have hFullThrough : IsThroughPath G comp xA xB full := by
        refine ⟨by simpa [full] using hFull, hXNe, by omega, ?_⟩
        intro k hkLo hkHi
        have hInL : k < (xA :: ((linkPath iA ++ baseSeg.tail) ++ (linkPath iB).reverse.tail)).length := by
          simp only [full, List.length_append, List.length_cons, List.length_nil] at hkHi ⊢
          omega
        rw [List.getElem_append_left hInL]
        cases k with
        | zero => omega
        | succ m =>
          simp only [List.getElem_cons_succ]
          exact hPathABCComp _ (List.getElem_mem _)
      have hLoc := hLocal.2.2 posA posB full hFullThrough
      have hDistBound : (if iA.val ≤ iB.val then iB.val - iA.val else iA.val - iB.val) + 2 ≤
          cycleDist cyc.length posA.val posB.val := by omega
      have hDistBound' : degIn G attachSet xA + degIn G attachSet xB ≤
          2 * (if iA.val ≤ iB.val then iB.val - iA.val else iA.val - iB.val) + 2 := hDist
      change degIn G attachSet xA + degIn G attachSet xB + 2 ≤
        2 * cycleDist cyc.length posA.val posB.val
      omega
  have hSumLe := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hPerSeg r)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hSumLe
  have hSegSum := cycle_len_eq_sum_segments hLocal.1.2.1 hSubCyc hNbrGe
  have hSumDegA :
      ∑ r : Fin idxs.length, degIn G attachSet cyc[(idxs[r.val]).val] =
      edgesBetween G attachSet cyc.toFinset := by
    rw [edgesBetween_eq_sum_openNeighborhood]
    refine Finset.sum_bij (fun r _ => cyc[(idxs[r.val]).val]) ?_ ?_ ?_ ?_
    · intro r _; exact sortedCycleIndices_mem.mp (List.getElem_mem r.isLt)
    · intro rA _ rB _ hEq
      have hPosEq : idxs[rA.val] = idxs[rB.val] :=
        Fin.ext ((List.Nodup.getElem_inj_iff hLocal.1.2.1).mp hEq)
      exact Fin.ext ((List.Nodup.getElem_inj_iff (Finset.sort_nodup _ (· ≤ ·))).mp hPosEq)
    · intro w hw
      obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hSubCyc hw))
      obtain ⟨r, hr, hPosEq⟩ := List.getElem_of_mem
        (sortedCycleIndices_mem.mpr (by simpa [hEq] using hw : cyc[(⟨k, hk⟩ : Fin cyc.length).val] ∈ nbrSet))
      refine ⟨⟨r, hr⟩, Finset.mem_univ _, ?_⟩
      have hValEq : (idxs[r]'hr).val = k := congrArg Fin.val hPosEq
      simp only [hValEq, hEq]
    · intro _ _; rfl
  have hSumDegB :
      ∑ r : Fin idxs.length,
        degIn G attachSet cyc[(idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val] =
      edgesBetween G attachSet cyc.toFinset := by
    rw [← hSumDegA]
    refine Finset.sum_bij (fun r _ => (⟨(r.val + 1) % idxs.length, Nat.mod_lt _ hPosLen⟩ : Fin idxs.length))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro rA _ rB _ hEq
      have hModEq : (rA.val + 1) % idxs.length = (rB.val + 1) % idxs.length := congrArg Fin.val hEq
      apply Fin.ext
      by_cases hA : rA.val + 1 < idxs.length <;> by_cases hB : rB.val + 1 < idxs.length
      · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at hModEq; omega
      · have hBEnd : rB.val = idxs.length - 1 := by omega
        rw [Nat.mod_eq_of_lt hA, hBEnd, Nat.sub_add_cancel hPosLen, Nat.mod_self] at hModEq; omega
      · have hAEnd : rA.val = idxs.length - 1 := by omega
        rw [Nat.mod_eq_of_lt hB, hAEnd, Nat.sub_add_cancel hPosLen, Nat.mod_self] at hModEq; omega
      · omega
    · intro r _
      by_cases hrEmpty : r.val = 0
      · refine ⟨⟨idxs.length - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp only
        rw [Nat.sub_add_cancel hPosLen, Nat.mod_self, hrEmpty]
      · refine ⟨⟨r.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp only
        have hEq : r.val - 1 + 1 = r.val := by omega
        rw [hEq, Nat.mod_eq_of_lt r.isLt]
  have hConstSum : ∑ _r : Fin idxs.length, (2 : ℕ) = 2 * nbrSet.card := by
    simp [hLen]; ring
  have hSegSum' :
      ∑ r : Fin idxs.length,
        cycleDist cyc.length (idxs[r.val]).val
          (idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val =
      cyc.length := hSegSum
  rw [hSumDegA, hSumDegB, hConstSum, hSegSum'] at hSumLe
  change edgesBetween G attachSet cyc.toFinset + nbrSet.card ≤ cyc.length
  omega

/-! ### Minimal Cut-Component Lemma (end-blocks without block-cut trees) -/

/-- `(cutV, blkInner)` is an end-block of `sub`: `cutV ∈ sub`, `blkInner` is a nonempty
component of `sub.erase cutV`, `sub \ insert cutV blkInner` is nonempty, and the block
`B = insert cutV blkInner` has no cut-vertex (deleting any vertex of `B` leaves a connected
subgraph; hence `B` is either a single edge `K_2` or biconnected). -/
def IsEndBlock (G : SimpleGraph V) (sub : Finset V) (cutV : V) (blkInner : Finset V) : Prop :=
  cutV ∈ sub ∧ blkInner ⊆ sub.erase cutV ∧ IsComponentOf G (sub.erase cutV) blkInner ∧
    (sub \ insert cutV blkInner).Nonempty ∧
    ∀ y ∈ insert cutV blkInner, IsConnectedSubgraph G ((insert cutV blkInner).erase y)

/-- Removing a component `comp` of `sub.erase cutV` from a connected `sub` leaves a connected
subgraph `sub \ comp`. -/
lemma isConnectedSubgraph_sdiff_cut_component {G : SimpleGraph V} {sub comp : Finset V} {cutV : V}
    (hConn : IsConnectedSubgraph G sub) (hCut : cutV ∈ sub)
    (hComp : IsComponentOf G (sub.erase cutV) comp) :
    IsConnectedSubgraph G (sub \ comp) := by
  have hCutNotComp : cutV ∉ comp := fun hIn => (Finset.mem_erase.mp (hComp.1 hIn)).1 rfl
  refine ⟨⟨cutV, Finset.mem_sdiff.mpr ⟨hCut, hCutNotComp⟩⟩, ?_⟩
  intro u hu v hv
  rw [Finset.mem_sdiff] at hu hv
  obtain ⟨path, hPath, hHead, hEnd⟩ := hConn.2 u hu.1 v hv.1
  -- `path` cannot enter `comp` because its endpoints are outside `comp` and any edge between
  -- `comp` and `sub \ comp` must hit `cutV`, which would force `cutV` to appear twice!
  have hAvoidComp : ∀ w ∈ path, w ∉ comp := by
    intro w hw hwComp
    obtain ⟨idx, hIdx, hEq⟩ := List.getElem_of_mem hw
    have hPos := isSimplePath_length_pos hPath.1
    have hStart : path[0]'hPos = u := isSimplePath_head_getElem ⟨hPath.1, hHead, hEnd⟩ hPos
    have hStop : path[path.length - 1]'(by omega) = v :=
      isSimplePath_end_getElem ⟨hPath.1, hHead, hEnd⟩ hPos
    -- Find the largest index `< idx` outside `comp`, and the smallest index `> idx` outside `comp`
    let beforeOut := (Finset.range idx).filter (fun j => ∃ hj : j < path.length, path[j]'hj ∉ comp)
    have hBeforeNe : beforeOut.Nonempty := by
      have hIdxPos : 0 < idx := by
        by_contra hLe
        have hEqStart : idx = 0 := by omega
        have huInComp : u ∈ comp := by
          rw [← hStart]
          have hPathInit : path[0]'hPos = w := by simpa [hEqStart] using hEq
          rwa [hPathInit]
        exact hu.2 huInComp
      exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hIdxPos, hPos, hStart ▸ hu.2⟩⟩
    let jL := beforeOut.max' hBeforeNe
    have hjLMem := Finset.max'_mem beforeOut hBeforeNe
    have hjLLt : jL < idx := Finset.mem_range.mp (Finset.mem_filter.mp hjLMem).1
    obtain ⟨hjLLen, hjLNot⟩ := (Finset.mem_filter.mp hjLMem).2
    have hjLSuccComp : path[jL + 1]'(by omega) ∈ comp := by
      by_contra hNot
      by_cases hEqIdx : jL + 1 = idx
      · exact hNot (by simpa [hEqIdx, hEq] using hwComp)
      · have hInB : jL + 1 ∈ beforeOut :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hNot⟩
        have hLe := Finset.le_max' beforeOut (jL + 1) hInB
        omega
    have hjLEqCut : path[jL]'hjLLen = cutV := by
      by_contra hNeCut
      have hInErase : path[jL]'hjLLen ∈ sub.erase cutV :=
        Finset.mem_erase.mpr ⟨hNeCut, hPath.2 _ (List.getElem_mem hjLLen)⟩
      exact hjLNot (hComp.2.2 _ hjLSuccComp _ hInErase (SimpleGraph.Adj.symm (hPath.1.2.2 jL (by omega))))
    let afterOut := (Finset.range path.length).filter
      (fun j => idx < j ∧ ∃ hj : j < path.length, path[j]'hj ∉ comp)
    have hAfterNe : afterOut.Nonempty := by
      have hIdxLtEnd : idx < path.length - 1 := by
        by_contra hGe
        have hEqEnd : idx = path.length - 1 := by omega
        have hvInComp : v ∈ comp := by
          rw [← hStop]
          have hPEnd : path[path.length - 1]'(by omega) = w := by simpa [hEqEnd] using hEq
          rwa [hPEnd]
        exact hv.2 hvInComp
      exact ⟨path.length - 1, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hIdxLtEnd, by omega, hStop ▸ hv.2⟩⟩
    let jR := afterOut.min' hAfterNe
    have hjRMem := Finset.min'_mem afterOut hAfterNe
    have hjRLt : idx < jR := (Finset.mem_filter.mp hjRMem).2.1
    obtain ⟨hjRLen, hjRNot⟩ := (Finset.mem_filter.mp hjRMem).2.2
    have hjRPredComp : path[jR - 1]'(by omega) ∈ comp := by
      by_contra hNot
      by_cases hEqIdx : jR - 1 = idx
      · exact hNot (by simpa [hEqIdx, hEq] using hwComp)
      · have hInA : jR - 1 ∈ afterOut :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega, hNot⟩
        have hLe := Finset.min'_le afterOut (jR - 1) hInA
        omega
    have hjREqCut : path[jR]'hjRLen = cutV := by
      by_contra hNeCut
      have hInErase : path[jR]'hjRLen ∈ sub.erase cutV :=
        Finset.mem_erase.mpr ⟨hNeCut, hPath.2 _ (List.getElem_mem hjRLen)⟩
      have hAdj := hPath.1.2.2 (jR - 1) (by omega)
      have hSuccEq : jR - 1 + 1 = jR := by omega
      have hLinkAdj : G.Adj (path[jR - 1]'(by omega)) (path[jR]'hjRLen) := by
        simpa only [hSuccEq] using hAdj
      exact hjRNot (hComp.2.2 _ hjRPredComp _ hInErase hLinkAdj)
    have hIdxEq := (List.Nodup.getElem_inj_iff hPath.1.2.1).mp (hjLEqCut.trans hjREqCut.symm)
    omega
  exact ⟨path, ⟨hPath.1, fun w hw => Finset.mem_sdiff.mpr ⟨hPath.2 w hw, hAvoidComp w hw⟩⟩, hHead, hEnd⟩

/-- Minimal Cut-Component Lemma: given a connected `sub`, a cut-vertex `cutV ∈ sub`, and a
component `branch` of `sub.erase cutV` such that `(sub.erase cutV \ branch).Nonempty`, minimizing
`blkInner.card` over all `(b, blkInner)` with `b ∈ insert cutV branch`, `blkInner ⊆ branch`, and
`IsComponentOf G (sub.erase b) blkInner` yields an end-block `(b, blkInner)` with
`b ∈ insert cutV branch` and `blkInner ⊆ branch`! -/
theorem exists_endBlock_in_component {G : SimpleGraph V} {sub branch : Finset V} {cutV : V}
    (_hConn : IsConnectedSubgraph G sub) (hCut : cutV ∈ sub)
    (hBranch : IsComponentOf G (sub.erase cutV) branch)
    (hOther : (sub.erase cutV \ branch).Nonempty) :
    ∃ (b : V) (blkInner : Finset V),
      b ∈ insert cutV branch ∧ blkInner ⊆ branch ∧ IsEndBlock G sub b blkInner := by
  classical
  let cands := branch.powerset.filter (fun X =>
    ∃ b ∈ insert cutV branch, IsComponentOf G (sub.erase b) X)
  have hSeedMem : branch ∈ cands := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.Subset.refl _, cutV, Finset.mem_insert_self _ _, hBranch⟩
  obtain ⟨blkInner, hBlkMem, hBlkMin⟩ := Finset.exists_min_image cands Finset.card ⟨branch, hSeedMem⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hBlkMem
  obtain ⟨hBlkSubBranch, b, hbIn, hBlkComp⟩ := hBlkMem
  have hbSub : b ∈ sub := by
    rcases Finset.mem_insert.mp hbIn with rfl | hbBr
    · exact hCut
    · exact Finset.mem_of_mem_erase (hBranch.1 hbBr)
  have hBlkSubErase : blkInner ⊆ sub.erase b := hBlkComp.1
  have hOtherSub : sub.erase cutV \ branch ⊆ sub \ insert b blkInner := by
    intro w hw
    rw [Finset.mem_sdiff, Finset.mem_erase] at hw
    refine Finset.mem_sdiff.mpr ⟨hw.1.2, ?_⟩
    rw [Finset.mem_insert, not_or]
    refine ⟨?_, fun hIn => hw.2 (hBlkSubBranch hIn)⟩
    intro hEq
    subst hEq
    rcases Finset.mem_insert.mp hbIn with rfl | hbBr
    · exact hw.1.1 rfl
    · exact hw.2 hbBr
  have hRestNe : (sub \ insert b blkInner).Nonempty := hOther.mono hOtherSub
  have hNoCut : ∀ y ∈ insert b blkInner, IsConnectedSubgraph G ((insert b blkInner).erase y) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with hEqY | hyIn
    · rw [hEqY]
      have hbNotBlk : b ∉ blkInner := fun h => (Finset.mem_erase.mp (hBlkSubErase h)).1 rfl
      simpa [Finset.erase_insert hbNotBlk] using hBlkComp.2.1
    · by_contra hNotConn
      have hbNeY : b ≠ y := fun h => (Finset.mem_erase.mp (hBlkSubErase hyIn)).1 h.symm
      let B := insert b blkInner
      have hbMemErase : b ∈ B.erase y := Finset.mem_erase.mpr ⟨hbNeY, Finset.mem_insert_self _ _⟩
      let compB := componentOf G (B.erase y) b
      have hCompB := isComponentOf_componentOf (G := G) hbMemErase
      have hExOut : ∃ w ∈ B.erase y, w ∉ compB := by
        by_contra hAll
        push Not at hAll
        have hEq : compB = B.erase y := Finset.Subset.antisymm hCompB.1 hAll
        exact hNotConn (hEq ▸ hCompB.2.1)
      obtain ⟨w, hwErase, hwNotB⟩ := hExOut
      let small := componentOf G (B.erase y) w
      have hSmallComp := isComponentOf_componentOf (G := G) hwErase
      have hSmallDisjB : Disjoint small compB := by
        rcases isComponentOf_disjoint_or_eq hSmallComp hCompB with hD | hEq
        · exact hD
        · exfalso
          have hwInS : w ∈ componentOf G (B.erase y) w := mem_componentOf_self hwErase
          rw [hEq] at hwInS
          exact hwNotB hwInS
      have hbNotSmall : b ∉ small := fun hIn =>
        Finset.disjoint_left.mp hSmallDisjB hIn (mem_componentOf_self hbMemErase)
      have hSmallSubBlk : small ⊆ blkInner.erase y := by
        intro z hz
        have hzE := Finset.mem_erase.mp (hSmallComp.1 hz)
        refine Finset.mem_erase.mpr ⟨hzE.1, ?_⟩
        rcases Finset.mem_insert.mp hzE.2 with rfl | hzBlk
        · exact absurd hz hbNotSmall
        · exact hzBlk
      have hSmallCardLt : small.card < blkInner.card :=
        lt_of_le_of_lt (Finset.card_le_card hSmallSubBlk) (Finset.card_erase_lt_of_mem hyIn)
      have hSmallCompSub : IsComponentOf G (sub.erase y) small := by
        refine ⟨fun z hz => Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp (hSmallSubBlk hz)).1,
           Finset.mem_of_mem_erase (hBlkSubErase (Finset.mem_of_mem_erase (hSmallSubBlk hz)))⟩,
          hSmallComp.2.1, ?_⟩
        intro u hu v hv hAdj
        have huBlk : u ∈ blkInner := Finset.mem_of_mem_erase (hSmallSubBlk hu)
        rw [Finset.mem_erase] at hv
        have hvInB : v ∈ B := by
          by_cases hvB : v = b
          · exact hvB ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (hBlkComp.2.2 u huBlk v (Finset.mem_erase.mpr ⟨hvB, hv.2⟩) hAdj)
        exact hSmallComp.2.2 u hu v (Finset.mem_erase.mpr ⟨hv.1, hvInB⟩) hAdj
      have hSmallCand : small ∈ cands := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.Subset.trans (Finset.Subset.trans hSmallSubBlk (Finset.erase_subset _ _))
          hBlkSubBranch, y, Finset.mem_insert_of_mem (hBlkSubBranch hyIn), hSmallCompSub⟩
      have hMin := hBlkMin small hSmallCand
      omega
  exact ⟨b, blkInner, hbIn, hBlkSubBranch, hbSub, hBlkSubErase, hBlkComp, hRestNe, hNoCut⟩

/-- Existence of an end-block avoiding any specified vertex `exc`: if `sub` is connected,
`3 ≤ sub.card`, and `sub` is NOT biconnected, then for every `exc : V` there exists an end-block
`(cutV, blkInner)` of `sub` with `exc ∉ blkInner`. -/
theorem exists_endBlock_avoiding {G : SimpleGraph V} {sub : Finset V}
    (hConn : IsConnectedSubgraph G sub) (hCard : 3 ≤ sub.card)
    (hNotBi : ¬ IsVertexConnectedSubgraph G sub 2) (exc : V) :
    ∃ (cutV : V) (blkInner : Finset V), exc ∉ blkInner ∧ IsEndBlock G sub cutV blkInner := by
  have hCutEx : ∃ x ∈ sub, ¬ IsConnectedSubgraph G (sub.erase x) := by
    by_contra hAll
    push Not at hAll
    apply hNotBi
    refine ⟨by omega, fun cut hCut => ?_⟩
    by_cases hEmpty : cut = ∅
    · simpa [hEmpty] using hConn
    · have hCardEq : cut.card = 1 := by
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty); omega
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hCardEq
      by_cases hx : x ∈ sub
      · simpa [Finset.sdiff_singleton_eq_erase] using hAll x hx
      · simpa [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hx] using hConn
  obtain ⟨cutV, hCutMem, hDisconn⟩ := hCutEx
  have hEraseNe : (sub.erase cutV).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hCutMem]; omega
  obtain ⟨vA, hvA⟩ := hEraseNe
  let compA := componentOf G (sub.erase cutV) vA
  have hCompA := isComponentOf_componentOf (G := G) hvA
  have hExB : ∃ vB ∈ sub.erase cutV, vB ∉ compA := by
    by_contra hAll
    push Not at hAll
    have hEq : compA = sub.erase cutV := Finset.Subset.antisymm hCompA.1 hAll
    exact hDisconn (hEq ▸ hCompA.2.1)
  obtain ⟨vB, hvB, hvBNotA⟩ := hExB
  let compB := componentOf G (sub.erase cutV) vB
  have hCompB := isComponentOf_componentOf (G := G) hvB
  have hDisjAB : Disjoint compA compB := by
    rcases isComponentOf_disjoint_or_eq hCompA hCompB with hD | hEq
    · exact hD
    · exfalso
      have hvInB : vB ∈ componentOf G (sub.erase cutV) vB := mem_componentOf_self hvB
      rw [← hEq] at hvInB
      exact hvBNotA hvInB
  by_cases hExcA : exc ∉ compA
  · have hOtherA : (sub.erase cutV \ compA).Nonempty :=
      ⟨vB, Finset.mem_sdiff.mpr ⟨hvB, hvBNotA⟩⟩
    obtain ⟨b, blkInner, _, hSubA, hEnd⟩ := exists_endBlock_in_component hConn hCutMem hCompA hOtherA
    exact ⟨b, blkInner, fun hIn => hExcA (hSubA hIn), hEnd⟩
  · push Not at hExcA
    have hExcNotB : exc ∉ compB := Finset.disjoint_left.mp hDisjAB hExcA
    have hOtherB : (sub.erase cutV \ compB).Nonempty :=
      ⟨vA, Finset.mem_sdiff.mpr ⟨hvA, Finset.disjoint_left.mp hDisjAB (mem_componentOf_self hvA)⟩⟩
    obtain ⟨b, blkInner, _, hSubB, hEnd⟩ := exists_endBlock_in_component hConn hCutMem hCompB hOtherB
    exact ⟨b, blkInner, fun hIn => hExcNotB (hSubB hIn), hEnd⟩

/-- An end-block `(cutV, blkInner)` of size at least 3 is biconnected. -/
lemma endBlock_biconnected {G : SimpleGraph V} {sub : Finset V} {cutV : V} {blkInner : Finset V}
    (hEnd : IsEndBlock G sub cutV blkInner) (hSize : 3 ≤ (insert cutV blkInner).card) :
    IsVertexConnectedSubgraph G (insert cutV blkInner) 2 := by
  refine ⟨by omega, fun cut hCut => ?_⟩
  by_cases hEmpty : cut = ∅
  · rw [hEmpty, Finset.sdiff_empty]
    -- `insert cutV blkInner` is connected because `blkInner` is connected and `cutV` has a neighbor
    -- in `blkInner` (or via `hEnd.2.2.2.2` on two distinct vertices!)
    obtain ⟨yA, hyA⟩ := hEnd.2.2.1.2.1.1
    have hSubCard : 2 ≤ blkInner.card := by
      have hNot : cutV ∉ blkInner := fun h => (Finset.mem_erase.mp (hEnd.2.1 h)).1 rfl
      rw [Finset.card_insert_of_notMem hNot] at hSize; omega
    have hExB : ∃ yB ∈ blkInner, yB ≠ yA := by
      by_contra hNone
      push Not at hNone
      have hSub : blkInner ⊆ {yA} := fun z hz => Finset.mem_singleton.mpr (hNone z hz)
      have := Finset.card_le_card hSub; simp at this; omega
    obtain ⟨yB, hyB, hyNe⟩ := hExB
    have hConnA := hEnd.2.2.2.2 yA (Finset.mem_insert_of_mem hyA)
    have hConnB := hEnd.2.2.2.2 yB (Finset.mem_insert_of_mem hyB)
    have hCutNeA : cutV ≠ yA := fun h => (Finset.mem_erase.mp (hEnd.2.1 hyA)).1 h.symm
    have hCutNeB : cutV ≠ yB := fun h => (Finset.mem_erase.mp (hEnd.2.1 hyB)).1 h.symm
    have hUnion := isConnectedSubgraph_union_of_nonempty_inter hConnA hConnB
      (bridge := cutV)
      (Finset.mem_erase.mpr ⟨hCutNeA, Finset.mem_insert_self _ _⟩)
      (Finset.mem_erase.mpr ⟨hCutNeB, Finset.mem_insert_self _ _⟩)
    have hUnionEq : (insert cutV blkInner).erase yA ∪ (insert cutV blkInner).erase yB =
        insert cutV blkInner := by
      ext z
      simp only [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (⟨_, hz⟩ | ⟨_, hz⟩) <;> exact hz
      · intro hz
        by_cases hzA : z = yA
        · exact Or.inr ⟨hzA ▸ hyNe.symm, hz⟩
        · exact Or.inl ⟨hzA, hz⟩
    rwa [hUnionEq] at hUnion
  · have hCardEq : cut.card = 1 := by
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty); omega
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hCardEq
    by_cases hy : y ∈ insert cutV blkInner
    · simpa [Finset.sdiff_singleton_eq_erase] using hEnd.2.2.2.2 y hy
    · -- `insert cutV blkInner` is connected as above
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hy]
      obtain ⟨yA, hyA⟩ := hEnd.2.2.1.2.1.1
      have hSubCard : 2 ≤ blkInner.card := by
        have hNot : cutV ∉ blkInner := fun h => (Finset.mem_erase.mp (hEnd.2.1 h)).1 rfl
        rw [Finset.card_insert_of_notMem hNot] at hSize; omega
      have hExB : ∃ yB ∈ blkInner, yB ≠ yA := by
        by_contra hNone
        push Not at hNone
        have hSub : blkInner ⊆ {yA} := fun z hz => Finset.mem_singleton.mpr (hNone z hz)
        have := Finset.card_le_card hSub; simp at this; omega
      obtain ⟨yB, hyB, hyNe⟩ := hExB
      have hConnA := hEnd.2.2.2.2 yA (Finset.mem_insert_of_mem hyA)
      have hConnB := hEnd.2.2.2.2 yB (Finset.mem_insert_of_mem hyB)
      have hCutNeA : cutV ≠ yA := fun h => (Finset.mem_erase.mp (hEnd.2.1 hyA)).1 h.symm
      have hCutNeB : cutV ≠ yB := fun h => (Finset.mem_erase.mp (hEnd.2.1 hyB)).1 h.symm
      have hUnion := isConnectedSubgraph_union_of_nonempty_inter hConnA hConnB
        (bridge := cutV)
        (Finset.mem_erase.mpr ⟨hCutNeA, Finset.mem_insert_self _ _⟩)
        (Finset.mem_erase.mpr ⟨hCutNeB, Finset.mem_insert_self _ _⟩)
      have hUnionEq : (insert cutV blkInner).erase yA ∪ (insert cutV blkInner).erase yB =
          insert cutV blkInner := by
        ext z
        simp only [Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (⟨_, hz⟩ | ⟨_, hz⟩) <;> exact hz
        · intro hz
          by_cases hzA : z = yA
          · exact Or.inr ⟨hzA ▸ hyNe.symm, hz⟩
          · exact Or.inl ⟨hzA, hz⟩
      rwa [hUnionEq] at hUnion

/-- Every end-block `(cutV, blkInner)` is connected (`IsConnectedSubgraph G (insert cutV blkInner)`),
even when it is a single edge (`blkInner.card = 1`). -/
lemma endBlock_connected {G : SimpleGraph V} {sub : Finset V} {cutV : V} {blkInner : Finset V}
    (hConn : IsConnectedSubgraph G sub) (hEnd : IsEndBlock G sub cutV blkInner) :
    IsConnectedSubgraph G (insert cutV blkInner) := by
  -- Find an edge between `cutV` and `blkInner` using connectedness of `sub`!
  obtain ⟨u, hu⟩ := hEnd.2.2.1.2.1.1
  have huSub : u ∈ sub := Finset.mem_of_mem_erase (hEnd.2.1 hu)
  obtain ⟨path, hPath, hHead, hEndP⟩ := hConn.2 cutV hEnd.1 u huSub
  have hHitEx : ∃ k : ℕ, ∃ hk : k < path.length, path[k]'hk ∈ blkInner := by
    have hPos := isSimplePath_length_pos hPath.1
    exact ⟨path.length - 1, by omega, by rwa [isSimplePath_end_getElem ⟨hPath.1, hHead, hEndP⟩ hPos]⟩
  let hit := Nat.find hHitEx
  obtain ⟨hHitLt, hHitIn⟩ := Nat.find_spec hHitEx
  have hCutNotBlk : cutV ∉ blkInner := fun h => (Finset.mem_erase.mp (hEnd.2.1 h)).1 rfl
  have hPos := isSimplePath_length_pos hPath.1
  have hStart : path[0]'hPos = cutV := isSimplePath_head_getElem ⟨hPath.1, hHead, hEndP⟩ hPos
  have hHitPos : 0 < hit := by
    by_contra hLe
    have hEqStart : hit = 0 := by omega
    have hCutInBlk : cutV ∈ blkInner := by
      rw [← hStart]
      have hFindEq : Nat.find hHitEx = 0 := hEqStart
      simpa only [hFindEq] using hHitIn
    exact hCutNotBlk hCutInBlk
  have hPredNotBlk : path[hit - 1]'(by omega) ∉ blkInner :=
    fun hIn => Nat.find_min hHitEx (by omega) ⟨by omega, hIn⟩
  have hPredEqCut : path[hit - 1]'(by omega) = cutV := by
    by_contra hNeCut
    have hInErase : path[hit - 1]'(by omega) ∈ sub.erase cutV :=
      Finset.mem_erase.mpr ⟨hNeCut, hPath.2 _ (List.getElem_mem (by omega))⟩
    have hAdj := hPath.1.2.2 (hit - 1) (by omega)
    have hSuccEq : hit - 1 + 1 = hit := by omega
    have hLinkAdj : G.Adj (path[hit - 1]'(by omega)) (path[hit]'hHitLt) := by
      simpa only [hSuccEq] using hAdj
    exact hPredNotBlk (hEnd.2.2.1.2.2 _ hHitIn _ hInErase (SimpleGraph.Adj.symm hLinkAdj))
  have hAdjCut : G.Adj cutV (path[hit]'hHitLt) := by
    have hAdj := hPath.1.2.2 (hit - 1) (by omega)
    have hSuccEq : hit - 1 + 1 = hit := by omega
    have hLinkAdj : G.Adj (path[hit - 1]'(by omega)) (path[hit]'hHitLt) := by
      simpa only [hSuccEq] using hAdj
    rwa [hPredEqCut] at hLinkAdj
  have hEdgeConn : IsConnectedSubgraph G {cutV, path[hit]'hHitLt} := by
    refine ⟨⟨cutV, Finset.mem_insert_self _ _⟩, ?_⟩
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with hACut | hAHit <;> rcases hb with hBCut | hBHit
    · rw [hACut, hBCut]
      exact ⟨[cutV], ⟨isSimplePath_singleton G cutV, fun _ hz => by simp [List.mem_singleton.mp hz]⟩, rfl, rfl⟩
    · rw [hACut, hBHit]
      exact ⟨[cutV, path[hit]'hHitLt], ⟨isSimplePath_pair hAdjCut, fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> simp⟩, rfl, rfl⟩
    · rw [hAHit, hBCut]
      exact ⟨[path[hit]'hHitLt, cutV], ⟨isSimplePath_pair (SimpleGraph.Adj.symm hAdjCut), fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> simp⟩, rfl, rfl⟩
    · rw [hAHit, hBHit]
      exact ⟨[path[hit]'hHitLt], ⟨isSimplePath_singleton G _, fun _ hz => by
        simp [List.mem_singleton.mp hz]⟩, rfl, rfl⟩
  have hUnion := isConnectedSubgraph_union_of_nonempty_inter hEdgeConn hEnd.2.2.1.2.1
    (bridge := path[hit]'hHitLt) (by simp) hHitIn
  have hUnionEq : ({cutV, path[hit]'hHitLt} : Finset V) ∪ blkInner = insert cutV blkInner := by
    ext z
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((rfl | rfl) | hz)
      · exact Or.inl rfl
      · exact Or.inr hHitIn
      · exact Or.inr hz
    · rintro (rfl | hz)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hz
  rwa [hUnionEq] at hUnion

end CyclicCountingAndEndBlocks

end BondyLongestCycle
