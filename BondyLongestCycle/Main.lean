module

public import BondyLongestCycle.ShortPathBound

/-!
# Bondy's 1980 Longest-Cycle Conjecture for `k = 4` (All `n`)

This module exposes the complete, self-contained formal proofs of **Bondy's 1980 longest-cycle
conjecture for `k = 4` and all finite graph orders `n`**, in both its local `4`-triple-system
form and its global `4`-connected form:

- `local_bondy_longest_cycle_four`: in every `4`-triple system `(G, cyc, comp)` with
  `∀ v ∈ comp, degBound ≤ G.degree v` and `Fintype.card V + 12 ≤ 5 * degBound`, we have
  `maxPathVertices G comp ≤ 3` (equivalently, every simple path in `comp` has at most `3`
  vertices).
- `global_bondy_longest_cycle_four_list`: in every `4`-connected finite simple graph `G` with
  `∀ v, degBound ≤ G.degree v` and `Fintype.card V + 12 ≤ 5 * degBound`, every longest cycle
  `cyc` of `G` satisfies: every simple path in `G - V(cyc)` has at most `3` vertices.
- `global_bondy_longest_cycle_four_minDegree`: same conclusion stated directly in terms of
  `G.minDegree` (`Fintype.card V + 12 ≤ 5 * G.minDegree`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

namespace BondyLongestCycle

open SimpleGraph Finset

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Local Bondy's 1980 Longest-Cycle Conjecture for `k = 4` (all `n`)**:
for any finite simple graph `G` on `V`, any `4`-triple system `(G, cyc, comp)`, and any
degree bound `degBound` with `∀ v ∈ comp, degBound ≤ G.degree v` and
`Fintype.card V + 12 ≤ 5 * degBound`, we have `maxPathVertices G comp ≤ 3`. -/
theorem local_bondy_longest_cycle_four {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {comp : Finset V} {degBound : ℕ}
    (hSys : IsTripleSystem G cyc comp 4)
    (hDeg : ∀ v ∈ comp, degBound ≤ G.degree v)
    (hOrder : Fintype.card V + 12 ≤ 5 * degBound) :
    maxPathVertices G comp ≤ 3 :=
  local_bondy_longest_cycle_four_core hSys hDeg hOrder

/-- Path-level form of `local_bondy_longest_cycle_four`: every simple path inside `comp` has at
most `3` vertices. -/
theorem local_bondy_longest_cycle_four_path {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {comp : Finset V} {degBound : ℕ}
    (hSys : IsTripleSystem G cyc comp 4)
    (hDeg : ∀ v ∈ comp, degBound ≤ G.degree v)
    (hOrder : Fintype.card V + 12 ≤ 5 * degBound)
    {path : List V} (hPath : PathInSubgraph G comp path) :
    path.length ≤ 3 :=
  le_trans (path_length_le_maxPathVertices hPath)
    (local_bondy_longest_cycle_four hSys hDeg hOrder)

/-- **Global Bondy's 1980 Longest-Cycle Conjecture for `k = 4` (all `n`)**:
for any `4`-connected finite simple graph `G` on `V` with `∀ v, degBound ≤ G.degree v` and
`Fintype.card V + 12 ≤ 5 * degBound`, and for every longest cycle `cyc` of `G`, every simple path
in `G - V(cyc)` has at most `3` vertices. -/
theorem global_bondy_longest_cycle_four_list {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {degBound : ℕ}
    (hConn : IsVertexConnected G 4)
    (hDeg : ∀ v : V, degBound ≤ G.degree v)
    (hOrder : Fintype.card V + 12 ≤ 5 * degBound)
    (hLong : IsLongestCycle G cyc) :
    ∀ path : List V, PathInSubgraph G (Finset.univ \ cyc.toFinset) path → path.length ≤ 3 := by
  intro path hPath
  have hPos : 0 < path.length := isSimplePath_length_pos hPath.1
  let anchor : V := path[0]'hPos
  have hAnchorMem : anchor ∈ Finset.univ \ cyc.toFinset := hPath.2 anchor (List.getElem_mem hPos)
  let comp := componentOf G (Finset.univ \ cyc.toFinset) anchor
  have hComp : IsComponentOf G (Finset.univ \ cyc.toFinset) comp :=
    isComponentOf_componentOf hAnchorMem
  have hPathInComp : PathInSubgraph G comp path := by
    refine ⟨hPath.1, fun v hv => ?_⟩
    obtain ⟨idx, hIdx, rfl⟩ := List.getElem_of_mem hv
    have hSub := isSimplePathBetween_subpath hPath.1 (Nat.zero_le idx) hIdx
    have hSubIn : PathInSubgraph G (Finset.univ \ cyc.toFinset) (subpath path 0 idx) :=
      ⟨hSub.1, fun w hw => hPath.2 w (subpath_mem hw)⟩
    have hReach : ∃ q : List V, PathInSubgraph G (Finset.univ \ cyc.toFinset) q ∧
        q.head? = some anchor ∧ q.getLast? = some (path[idx]'hIdx) :=
      ⟨subpath path 0 idx, hSubIn, hSub.2.1, hSub.2.2⟩
    simpa [comp, componentOf] using And.intro (hPath.2 _ (List.getElem_mem hIdx)) hReach
  have hSys : IsTripleSystem G cyc comp 4 :=
    global_to_local_tripleSystem (by omega) hConn hLong hComp
  exact local_bondy_longest_cycle_four_path hSys (fun v _ => hDeg v) hOrder hPathInComp

/-- `maxPathVertices` form of `global_bondy_longest_cycle_four_list`:
`maxPathVertices G (Finset.univ \ cyc.toFinset) ≤ 3`. -/
theorem global_bondy_longest_cycle_four_maxPathVertices {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {degBound : ℕ}
    (hConn : IsVertexConnected G 4)
    (hDeg : ∀ v : V, degBound ≤ G.degree v)
    (hOrder : Fintype.card V + 12 ≤ 5 * degBound)
    (hLong : IsLongestCycle G cyc) :
    maxPathVertices G (Finset.univ \ cyc.toFinset) ≤ 3 := by
  by_cases hRem : (Finset.univ \ cyc.toFinset).Nonempty
  · obtain ⟨path, hPath, hMax⟩ := exists_longest_path_in_subgraph (G := G) hRem
    rw [← hMax]
    exact global_bondy_longest_cycle_four_list hConn hDeg hOrder hLong path hPath
  · rw [Finset.not_nonempty_iff_eq_empty] at hRem
    rw [hRem]
    have hLe := maxPathVertices_le_card G (∅ : Finset V)
    rw [Finset.card_empty] at hLe
    omega

/-- Minimum-degree corollary of `global_bondy_longest_cycle_four_list`, stated directly in terms of
`G.minDegree` without an auxiliary degree parameter. -/
theorem global_bondy_longest_cycle_four_minDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V}
    (hConn : IsVertexConnected G 4)
    (hOrder : Fintype.card V + 12 ≤ 5 * G.minDegree)
    (hLong : IsLongestCycle G cyc) :
    ∀ path : List V, PathInSubgraph G (Finset.univ \ cyc.toFinset) path → path.length ≤ 3 :=
  global_bondy_longest_cycle_four_list hConn (fun v => G.minDegree_le_degree v) hOrder hLong

end MainTheorems

end BondyLongestCycle
