module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Lattice.Nat

/-!
# Shared Core Definitions for Bondy's 1980 Longest-Cycle Conjecture (`k = 4`, All Orders)

Minimal Mathlib-only definitions referenced by `Challenge.lean`.
Kept byte-identical with the module/import header and definition prefix of `Challenge.lean`.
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

end BondyLongestCycle
