module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Lattice.Nat

/-!
# Bondy's 1980 Longest-Cycle Conjecture (Minimum-Degree Version) for `k = 4` (All Orders)

Standalone Lean 4 (v4.35.0) challenge statement for Palomar Comparator verification.

Bondy (1980) conjectured (in Ore-type degree-sum form, with minimum-degree specialization stated
as Conjecture 1 in Ma, Ning, and Zhao, *IMRN* 2026(21), `arXiv:2606.03696`) that if `G` is a
`k`-connected finite simple graph on `n` vertices with minimum degree
`δ(G) ≥ (n + k(k - 1)) / (k + 1)`, then for every longest cycle `C` of `G`, every path in
`G - V(C)` has at most `k - 1` vertices. This file states the `k = 4` case across all finite
graph orders `n`, matching the Mathlib walk formulation of
`FormalConjectures/Arxiv/2606.03696/BondyLongestCycles.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace BondyLongestCycle

open SimpleGraph

/-- Vertices of `G` not visited by a walk `w`. For a longest cycle `C`, the induced subgraph
`G.induce (offWalk C)` is the remainder graph `G - V(C)`. -/
def offWalk {V : Type*} {a b : V} {G : SimpleGraph V} (w : G.Walk a b) : Set V :=
  {v | v ∉ w.support}

/-- A finite simple graph `G` is `k`-vertex-connected if `|V| > k` and deleting any set of fewer
than `k` vertices leaves a connected induced subgraph. -/
def IsKConnected {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

/-- The set of lengths of cycles in `G`. -/
def cycleLengths {V : Type*} (G : SimpleGraph V) : Set ℕ :=
  {m | ∃ (a : V) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

/-- The circumference of `G`: the supremum of its cycle lengths (`0` if `G` is acyclic).
For a finite graph, every cycle has length at most `|V|`, so a cycle `C` satisfies
`C.length = circumference G` if and only if `C` is a longest cycle of `G`. -/
noncomputable def circumference {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup (cycleLengths G)

/-- **Bondy's 1980 Longest-Cycle Conjecture (minimum-degree form) for `k = 4` and all `n`**:
for every finite `4`-connected simple graph `G` with `δ(G) ≥ (|V| + 12) / 5` and every longest
cycle `C` of `G` (`C.length = circumference G`), every simple path `P` in `G - V(C)` has at most
`3` vertices (`P.support.length ≤ 3`). -/
theorem global_bondy_longest_cycle_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsKConnected G 4)
    (hd : ((Fintype.card V : ℝ) + 12) / 5 ≤ G.minDegree)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = circumference G)
    (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v) (hP : P.IsPath) :
    P.support.length ≤ 3 := by
  sorry

end BondyLongestCycle
