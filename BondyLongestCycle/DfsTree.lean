module

public import BondyLongestCycle.GraphBasics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Zify

/-!
# DFS Trees, Degree-Sum Lemma, and Short-Path Cycle Bound

This module develops the DFS-tree machinery of Ma, Ning, and Zhao:
1. Construction of a spanning DFS tree `DfsTree` on a connected induced subgraph `comp` extending
   any given simple path `basePath` as an initial root path (`exists_dfsTree_extending_path`),
   satisfying the ancestor-descendant edge comparability property (`prop:31`).
2. Linked vertex-set construction (`exists_linked_set_degree_bounds`, `lem:31`): for a longest path
   `basePath` of length `p` in a connected induced subgraph `comp`, there exists an injective family
   `linkEnd : Fin p → V` joined to `basePath` by pairwise vertex-disjoint paths in `comp` meeting
   `basePath` only at their endpoints, satisfying simultaneously:
   - Non-Hamiltonian degree-sum bound: if `p < comp.card`, then
     `∑ i, degIn G comp (linkEnd i) ≤ p * (p - 2)`.
   - Circumference degree-sum bound: if every simple cycle in `comp` has length at most
     `circBound` (`2 ≤ circBound`), then
     `∑ i, degIn G comp (linkEnd i) ≤ (2 * circBound - 2) * (p - 1)`.
3. Short-path cycle lower bound (`short_path_cycle_bound`, `thm:41`): whenever `cyc` is locally
   longest with respect to a component `comp` of `G - V(cyc)` with minimum `G`-degree at least
   `degBound` and `width - 1 ≤ maxPathVertices G comp ≤ degBound - width + 1` (`2 ≤ width`),
   `width * degBound + 2 * width ≤ cyc.length + width * width`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

namespace BondyLongestCycle

open SimpleGraph Finset

section DfsTreeStructure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A rooted spanning DFS tree on a nonempty connected subset `comp ⊆ V` with root `root ∈ comp`,
represented by its parent map and depth function, together with the DFS comparability property:
every `G`-edge inside `comp` joins an ancestor to a descendant. -/
structure DfsTree (G : SimpleGraph V) (comp : Finset V) (root : V) where
  parent : V → V
  depth : V → ℕ
  root_mem : root ∈ comp
  depth_root : depth root = 0
  parent_root : parent root = root
  parent_mem : ∀ v ∈ comp, parent v ∈ comp
  parent_adj : ∀ v ∈ comp, v ≠ root → G.Adj v (parent v)
  depth_succ : ∀ v ∈ comp, v ≠ root → depth v = depth (parent v) + 1
  depth_pos : ∀ v ∈ comp, v ≠ root → 0 < depth v
  comparable_of_adj : ∀ u ∈ comp, ∀ v ∈ comp, G.Adj u v →
    (depth u ≤ depth v ∧ parent^[depth v - depth u] v = u) ∨
    (depth v ≤ depth u ∧ parent^[depth u - depth v] u = v)

namespace DfsTree

variable {G : SimpleGraph V} {comp : Finset V} {root : V}

/-- `a` is an ancestor of `b` (possibly equal to `b`) in the DFS tree `T`. -/
def IsAnc (T : DfsTree G comp root) (a b : V) : Prop :=
  T.depth a ≤ T.depth b ∧ T.parent^[T.depth b - T.depth a] b = a

/-- `a` and `b` are comparable in the DFS tree `T`. -/
def Comparable (T : DfsTree G comp root) (a b : V) : Prop :=
  T.IsAnc a b ∨ T.IsAnc b a

lemma isAnc_refl (T : DfsTree G comp root) (a : V) : T.IsAnc a a := by
  refine ⟨le_refl _, ?_⟩
  simp

lemma isAnc_antisymm (T : DfsTree G comp root) {a b : V}
    (hAB : T.IsAnc a b) (hBA : T.IsAnc b a) : a = b := by
  have hEq : T.depth b - T.depth a = 0 := by have := hAB.1; have := hBA.1; omega
  have hIt := hAB.2
  rw [hEq, Function.iterate_zero_apply] at hIt
  exact hIt.symm

lemma isAnc_trans (T : DfsTree G comp root) {a b c : V}
    (hAB : T.IsAnc a b) (hBC : T.IsAnc b c) : T.IsAnc a c := by
  refine ⟨le_trans hAB.1 hBC.1, ?_⟩
  have hSub : T.depth c - T.depth a = (T.depth b - T.depth a) + (T.depth c - T.depth b) := by
    have := hAB.1; have := hBC.1; omega
  rw [hSub, Function.iterate_add_apply, hBC.2, hAB.2]

lemma iterate_parent_spec (T : DfsTree G comp root) :
    ∀ (k : ℕ) {v : V}, v ∈ comp → k ≤ T.depth v →
      T.parent^[k] v ∈ comp ∧ T.depth (T.parent^[k] v) = T.depth v - k := by
  intro k
  induction k with
  | zero =>
    intro v hv _
    exact ⟨hv, by simp⟩
  | succ m ih =>
    intro v hv hLe
    have hNeRoot : v ≠ root := by
      intro hEq
      subst hEq
      have := T.depth_root
      omega
    have hParMem : T.parent v ∈ comp := T.parent_mem v hv
    have hParDepth : T.depth v = T.depth (T.parent v) + 1 := T.depth_succ v hv hNeRoot
    rw [Function.iterate_succ_apply]
    obtain ⟨hMem, hDep⟩ := ih hParMem (by omega)
    exact ⟨hMem, by omega⟩

lemma isAnc_parent (T : DfsTree G comp root) {v : V} (hv : v ∈ comp) (hNe : v ≠ root) :
    T.IsAnc (T.parent v) v := by
  have hDep := T.depth_succ v hv hNe
  refine ⟨by omega, ?_⟩
  have hSub : T.depth v - T.depth (T.parent v) = 1 := by omega
  rw [hSub, Function.iterate_one]

lemma isAnc_root (T : DfsTree G comp root) {v : V} (hv : v ∈ comp) :
    T.IsAnc root v := by
  have hDepRoot := T.depth_root
  refine ⟨by omega, ?_⟩
  rw [hDepRoot, Nat.sub_zero]
  obtain ⟨hMem, hDep⟩ := T.iterate_parent_spec (T.depth v) hv (le_refl _)
  have hDepOrigin : T.depth (T.parent^[T.depth v] v) = 0 := by omega
  by_contra hNe
  have hPos := T.depth_pos _ hMem hNe
  omega

lemma isAnc_of_depth_le (T : DfsTree G comp root) {a b x : V}
    (_hx : x ∈ comp) (hAX : T.IsAnc a x) (hBX : T.IsAnc b x) (hLe : T.depth a ≤ T.depth b) :
    T.IsAnc a b := by
  refine ⟨hLe, ?_⟩
  have hSub : T.depth x - T.depth a = (T.depth b - T.depth a) + (T.depth x - T.depth b) := by
    have := hAX.1; have := hBX.1; omega
  have hGoal := hAX.2
  rw [hSub, Function.iterate_add_apply, hBX.2] at hGoal
  exact hGoal

lemma comparable_of_common_descendant (T : DfsTree G comp root) {a b x : V}
    (hx : x ∈ comp) (hAX : T.IsAnc a x) (hBX : T.IsAnc b x) :
    T.Comparable a b := by
  by_cases hLe : T.depth a ≤ T.depth b
  · exact Or.inl (T.isAnc_of_depth_le hx hAX hBX hLe)
  · exact Or.inr (T.isAnc_of_depth_le hx hBX hAX (by omega))

lemma incomparable_of_anc (T : DfsTree G comp root) {w x z : V}
    (hx : x ∈ comp) (hWX : T.IsAnc w x) (hIncomp : ¬ T.Comparable w z) :
    ¬ T.Comparable x z := by
  rintro (hXZ | hZX)
  · exact hIncomp (Or.inl (T.isAnc_trans hWX hXZ))
  · exact hIncomp (T.comparable_of_common_descendant hx hWX hZX)

lemma comparable_symm (T : DfsTree G comp root) {a b : V} (h : T.Comparable a b) :
    T.Comparable b a :=
  h.symm

lemma eq_root_of_depth_origin (T : DfsTree G comp root) {v : V} (hv : v ∈ comp) (hZ : T.depth v = 0) :
    v = root := by
  by_contra hNe
  have := T.depth_pos v hv hNe
  omega

lemma exists_leaf_descendant (T : DfsTree G comp root) {x : V} (hx : x ∈ comp) :
    ∃ u ∈ comp, T.IsAnc x u ∧ ∀ y ∈ comp, T.IsAnc u y → y = u := by
  classical
  let desc := comp.filter (fun y => T.IsAnc x y)
  have hxMem : x ∈ desc := Finset.mem_filter.mpr ⟨hx, T.isAnc_refl x⟩
  obtain ⟨u, huMem, huMax⟩ := Finset.exists_max_image desc T.depth ⟨x, hxMem⟩
  rw [Finset.mem_filter] at huMem
  refine ⟨u, huMem.1, huMem.2, fun y hy hUY => ?_⟩
  have hyDesc : y ∈ desc := Finset.mem_filter.mpr ⟨hy, T.isAnc_trans huMem.2 hUY⟩
  have hLe := huMax y hyDesc
  have hSub : T.depth y - T.depth u = 0 := by have := hUY.1; omega
  have hEq := hUY.2
  rw [hSub, Function.iterate_zero_apply] at hEq
  exact hEq

/-- Upward path from `b` to its ancestor `a`: `[b, parent b, ..., a]`. -/
def treePathUp (T : DfsTree G comp root) (a b : V) : List V :=
  List.ofFn (fun i : Fin (T.depth b - T.depth a + 1) => T.parent^[i.val] b)

/-- Downward tree path from ancestor `a` to descendant `b`. -/
def treePath (T : DfsTree G comp root) (a b : V) : List V :=
  (T.treePathUp a b).reverse

lemma treePathUp_length (T : DfsTree G comp root) (a b : V) :
    (T.treePathUp a b).length = T.depth b - T.depth a + 1 := by
  simp [treePathUp]

lemma treePath_length (T : DfsTree G comp root) (a b : V) :
    (T.treePath a b).length = T.depth b - T.depth a + 1 := by
  simp [treePath, treePathUp]

lemma treePathUp_getElem (T : DfsTree G comp root) (a b : V) (idx : ℕ)
    (hIdx : idx < (T.treePathUp a b).length) :
    (T.treePathUp a b)[idx]'hIdx = T.parent^[idx] b := by
  simp only [treePathUp, List.getElem_ofFn]

lemma treePath_getElem (T : DfsTree G comp root) (a b : V) (idx : ℕ)
    (hIdx : idx < (T.treePath a b).length) :
    (T.treePath a b)[idx]'hIdx = T.parent^[T.depth b - T.depth a - idx] b := by
  simp only [treePath, List.getElem_reverse, treePathUp_length, treePathUp_getElem]
  congr 2

lemma treePathUp_spec (T : DfsTree G comp root) {a b : V} (hb : b ∈ comp) (hAnc : T.IsAnc a b) :
    PathInSubgraph G comp (T.treePathUp a b) ∧
      (T.treePathUp a b).head? = some b ∧
      (T.treePathUp a b).getLast? = some a := by
  have hLen := T.treePathUp_length a b
  have hMem : ∀ v ∈ T.treePathUp a b, v ∈ comp := by
    intro v hv
    obtain ⟨idx, hIdx, rfl⟩ := List.getElem_of_mem hv
    rw [T.treePathUp_getElem]
    exact (T.iterate_parent_spec idx hb (by omega)).1
  have hNodup : (T.treePathUp a b).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hEq
    dsimp only at hEq
    rw [T.treePathUp_getElem, T.treePathUp_getElem] at hEq
    have hDepI := (T.iterate_parent_spec i.val hb (by have := i.isLt; omega)).2
    have hDepJ := (T.iterate_parent_spec j.val hb (by have := j.isLt; omega)).2
    have hDepEq : T.depth (T.parent^[i.val] b) = T.depth (T.parent^[j.val] b) :=
      congrArg T.depth hEq
    have hiLt := i.isLt; have hjLt := j.isLt
    exact Fin.ext (by omega)
  have hAdj : ∀ (idx : ℕ) (hIdx : idx + 1 < (T.treePathUp a b).length),
      G.Adj ((T.treePathUp a b)[idx]'(by omega)) ((T.treePathUp a b)[idx + 1]'hIdx) := by
    intro idx hIdx
    rw [T.treePathUp_getElem, T.treePathUp_getElem, Function.iterate_succ_apply']
    obtain ⟨hAtMem, hAtDep⟩ := T.iterate_parent_spec idx hb (by omega)
    have hNeRoot : T.parent^[idx] b ≠ root := by
      intro hEq
      have hDepZ : T.depth (T.parent^[idx] b) = 0 := by rw [hEq, T.depth_root]
      omega
    exact T.parent_adj _ hAtMem hNeRoot
  have hHead : (T.treePathUp a b).head? = some b := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), T.treePathUp_getElem]
    simp
  have hEnd : (T.treePathUp a b).getLast? = some a := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), T.treePathUp_getElem]
    have hSub : (T.treePathUp a b).length - 1 = T.depth b - T.depth a := by omega
    simp only [hSub, hAnc.2]
  exact ⟨⟨⟨List.ne_nil_of_length_pos (by omega), hNodup, hAdj⟩, hMem⟩, hHead, hEnd⟩

lemma treePath_spec (T : DfsTree G comp root) {a b : V} (hb : b ∈ comp) (hAnc : T.IsAnc a b) :
    PathInSubgraph G comp (T.treePath a b) ∧
      (T.treePath a b).head? = some a ∧
      (T.treePath a b).getLast? = some b := by
  obtain ⟨hUp, hHead, hEnd⟩ := T.treePathUp_spec hb hAnc
  have hRev := isSimplePathBetween_reverse ⟨hUp.1, hHead, hEnd⟩
  exact ⟨⟨hRev.1, fun v hv => hUp.2 v (List.mem_reverse.mp hv)⟩, hRev.2.1, hRev.2.2⟩

lemma mem_treePath_iff (T : DfsTree G comp root) {a b z : V}
    (hb : b ∈ comp) (hAnc : T.IsAnc a b) :
    z ∈ T.treePath a b ↔ T.IsAnc a z ∧ T.IsAnc z b := by
  constructor
  · intro hz
    have hzUp : z ∈ T.treePathUp a b := List.mem_reverse.mp hz
    obtain ⟨idx, hIdx, rfl⟩ := List.getElem_of_mem hzUp
    rw [T.treePathUp_getElem]
    have hLen := T.treePathUp_length a b
    obtain ⟨_, hDep⟩ := T.iterate_parent_spec idx hb (by omega)
    have hZB : T.IsAnc (T.parent^[idx] b) b := by
      refine ⟨by omega, ?_⟩
      have hSub : T.depth b - T.depth (T.parent^[idx] b) = idx := by omega
      rw [hSub]
    exact ⟨T.isAnc_of_depth_le hb hAnc hZB (by have := hAnc.1; omega), hZB⟩
  · rintro ⟨hAZ, hZB⟩
    have hLen := T.treePathUp_length a b
    have hIdx : T.depth b - T.depth z < (T.treePathUp a b).length := by
      have := hAZ.1; have := hZB.1; omega
    rw [treePath, List.mem_reverse]
    have hGet : (T.treePathUp a b)[T.depth b - T.depth z]'hIdx = z := by
      rw [T.treePathUp_getElem]
      exact hZB.2
    rw [← hGet]
    exact List.getElem_mem hIdx

lemma mem_treePath_tail_iff (T : DfsTree G comp root) {a b z : V}
    (hb : b ∈ comp) (hAnc : T.IsAnc a b) :
    z ∈ (T.treePath a b).tail ↔ T.IsAnc a z ∧ T.IsAnc z b ∧ z ≠ a := by
  have hSpec := T.treePath_spec hb hAnc
  have hCons : T.treePath a b = a :: (T.treePath a b).tail := by
    cases hP : T.treePath a b with
    | nil => exact absurd hP hSpec.1.1.1
    | cons hd tl =>
      have hHead := hSpec.2.1
      rw [hP] at hHead
      have hEq : hd = a := Option.some.inj hHead
      subst hEq; rfl
  have hNotTail : a ∉ (T.treePath a b).tail := by
    have hNd := hSpec.1.1.2.1
    rw [hCons, List.nodup_cons] at hNd
    exact hNd.1
  constructor
  · intro hz
    have hzFull : z ∈ T.treePath a b := by rw [hCons]; exact List.mem_cons_of_mem _ hz
    obtain ⟨hAZ, hZB⟩ := (T.mem_treePath_iff hb hAnc).mp hzFull
    exact ⟨hAZ, hZB, fun hEq => hNotTail (hEq ▸ hz)⟩
  · rintro ⟨hAZ, hZB, hNe⟩
    have hzFull : z ∈ T.treePath a b := (T.mem_treePath_iff hb hAnc).mpr ⟨hAZ, hZB⟩
    rw [hCons, List.mem_cons] at hzFull
    exact hzFull.resolve_left hNe

end DfsTree

/-- Build a spanning DFS tree on a connected subgraph `comp` whose initial root path is `basePath`
(Ma–Ning–Zhao Proposition `prop:31` + DFS convention). -/
theorem exists_dfsTree_extending_path {G : SimpleGraph V} [DecidableRel G.Adj]
    {comp : Finset V} {basePath : List V}
    (hConn : IsConnectedSubgraph G comp) (hBase : PathInSubgraph G comp basePath) :
    ∃ T : DfsTree G comp (basePath[0]'(isSimplePath_length_pos hBase.1)),
      (∀ (k : Fin basePath.length), T.depth basePath[k.val] = k.val) ∧
      (∀ (k : ℕ) (hk : k + 1 < basePath.length),
        T.parent (basePath[k + 1]'hk) = basePath[k]'(by omega)) := by
  classical
  have hBasePos : 0 < basePath.length := isSimplePath_length_pos hBase.1
  let root : V := basePath[0]'hBasePos
  have hRootMem : root ∈ comp := hBase.2 root (List.getElem_mem hBasePos)
  -- Strong induction on `measure = 2 * (comp.card - visited.card) + stack.length`
  have hLoop : ∀ (fuel : ℕ) (visited : Finset V) (stack : List V)
      (parent : V → V) (depth : V → ℕ),
      2 * (comp.card - visited.card) + stack.length ≤ fuel →
      visited ⊆ comp →
      root ∈ visited →
      depth root = 0 →
      parent root = root →
      (∀ v ∈ visited, parent v ∈ visited) →
      (∀ v ∈ visited, v ≠ root → G.Adj v (parent v)) →
      (∀ v ∈ visited, v ≠ root → depth v = depth (parent v) + 1) →
      (∀ v ∈ visited, v ≠ root → 0 < depth v) →
      (∀ u ∈ visited, ∀ v ∈ visited, G.Adj u v →
        (depth u ≤ depth v ∧ parent^[depth v - depth u] v = u) ∨
        (depth v ≤ depth u ∧ parent^[depth u - depth v] u = v)) →
      (hStackNe : stack ≠ []) →
      stack.Nodup →
      (∀ v ∈ stack, v ∈ visited) →
      (stack[0]'(List.length_pos_of_ne_nil hStackNe) = root) →
      (∀ (idx : ℕ) (hIdx : idx < stack.length), depth (stack[idx]'hIdx) = idx) →
      (∀ (idx : ℕ) (hIdx : idx + 1 < stack.length),
        parent (stack[idx + 1]'hIdx) = stack[idx]'(by omega)) →
      (∀ u ∈ visited, u ∉ stack → ∀ w ∈ comp, w ∉ visited → ¬ G.Adj u w) →
      ∃ T : DfsTree G comp root,
        (∀ v ∈ visited, T.depth v = depth v ∧ T.parent v = parent v) := by
    intro fuel
    induction fuel with
    | zero =>
      intro visited stack _ _ hFuel _ _ _ _ _ _ _ _ _ hStackNe
      have := List.length_pos_of_ne_nil hStackNe
      omega
    | succ fuel ih =>
      intro visited stack parent depth hFuel hVisSub hRootVis hDepRoot hParRoot
        hParMem hParAdj hDepSucc hDepPos hCompAdj hStackNe hStackNd hStackVis
        hStackStart hStackDep hStackPar hClosed
      have hStackPos : 0 < stack.length := List.length_pos_of_ne_nil hStackNe
      let tip : V := stack[stack.length - 1]'(by omega)
      have hTipVis : tip ∈ visited := hStackVis tip (List.getElem_mem (by omega))
      have hTipComp : tip ∈ comp := hVisSub hTipVis
      have hTipDep : depth tip = stack.length - 1 := hStackDep (stack.length - 1) (by omega)
      -- Ancestor helper along the current stack: every `stack[j]` is reached from `tip` in `(stack.length - 1) - j` steps
      have hStackAnc : ∀ (d : ℕ) (hd : d ≤ stack.length - 1),
          parent^[d] tip = stack[stack.length - 1 - d]'(by omega) := by
        intro d
        induction d with
        | zero => intro _; simp [tip]
        | succ m ihD =>
          intro hm
          rw [Function.iterate_succ_apply', ihD (by omega)]
          have hLink := hStackPar (stack.length - 1 - (m + 1)) (by omega)
          have hEqIdx : stack.length - 1 - (m + 1) + 1 = stack.length - 1 - m := by omega
          simpa only [hEqIdx] using hLink
      -- Check if `tip` has an unvisited neighbor in `comp \ visited`
      by_cases hPush : ∃ w ∈ comp, w ∉ visited ∧ G.Adj tip w
      · obtain ⟨w, hwComp, hwNotVis, hAdjTipW⟩ := hPush
        have hwNeRoot : w ≠ root := fun h => hwNotVis (h ▸ hRootVis)
        let visited' : Finset V := insert w visited
        let stack' : List V := stack ++ [w]
        let parent' : V → V := fun x => if x = w then tip else parent x
        let depth' : V → ℕ := fun x => if x = w then depth tip + 1 else depth x
        have hVisCardLt : visited.card < comp.card := by
          have hSub : visited ⊆ comp.erase w := fun x hx =>
            Finset.mem_erase.mpr ⟨fun h => hwNotVis (h ▸ hx), hVisSub hx⟩
          have := Finset.card_le_card hSub
          have := Finset.card_erase_lt_of_mem hwComp
          omega
        have hVis'Card : visited'.card = visited.card + 1 := Finset.card_insert_of_notMem hwNotVis
        have hStack'Len : stack'.length = stack.length + 1 := by simp [stack']
        have hFuel' : 2 * (comp.card - visited'.card) + stack'.length ≤ fuel := by omega
        -- Iterating `parent'` on any `v ∈ visited` equals iterating `parent`!
        have hIterOld : ∀ (k : ℕ) (v : V), v ∈ visited →
            parent'^[k] v = parent^[k] v := by
          intro k
          induction k with
          | zero => intro _ _; rfl
          | succ m ihI =>
            intro v hv
            have hvNeW : v ≠ w := fun h => hwNotVis (h ▸ hv)
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
            have hPar'V : parent' v = parent v := by simp [parent', hvNeW]
            rw [hPar'V]
            exact ihI (parent v) (hParMem v hv)
        have hStack'Ne : stack' ≠ [] := by simp [stack']
        obtain ⟨T, hTAgree⟩ := ih visited' stack' parent' depth' hFuel'
          (Finset.insert_subset hwComp hVisSub)
          (Finset.mem_insert_of_mem hRootVis)
          (by simp [depth', hwNeRoot.symm, hDepRoot])
          (by simp [parent', hwNeRoot.symm, hParRoot])
          (by
            intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hvOld
            · simp [parent', visited', hTipVis]
            · have hvNeW : v ≠ w := fun h => hwNotVis (h ▸ hvOld)
              simp only [parent', hvNeW, ite_false]
              exact Finset.mem_insert_of_mem (hParMem v hvOld))
          (by
            intro v hv hvNeRoot
            rcases Finset.mem_insert.mp hv with rfl | hvOld
            · simp [parent', SimpleGraph.Adj.symm hAdjTipW]
            · have hvNeW : v ≠ w := fun h => hwNotVis (h ▸ hvOld)
              simp only [parent', hvNeW, ite_false]
              exact hParAdj v hvOld hvNeRoot)
          (by
            intro v hv hvNeRoot
            rcases Finset.mem_insert.mp hv with hVW | hvOld
            · rw [hVW]
              have hTipNeW : tip ≠ w := fun h => hwNotVis (h ▸ hTipVis)
              simp [depth', parent', hTipNeW]
            · have hvNeW : v ≠ w := fun h => hwNotVis (h ▸ hvOld)
              have hParNeW : parent v ≠ w := fun h => hwNotVis (h ▸ hParMem v hvOld)
              simp only [depth', parent', hvNeW, hParNeW, ite_false]
              exact hDepSucc v hvOld hvNeRoot)
          (by
            intro v hv hvNeRoot
            rcases Finset.mem_insert.mp hv with hVW | hvOld
            · rw [hVW]; simp [depth']
            · have hvNeW : v ≠ w := fun h => hwNotVis (h ▸ hvOld)
              simp only [depth', hvNeW, ite_false]
              exact hDepPos v hvOld hvNeRoot)
          (by
            intro u hu v hv hAdjUV
            rcases Finset.mem_insert.mp hu with hUW | huOld <;>
            rcases Finset.mem_insert.mp hv with hVW | hvOld
            · rw [hUW, hVW] at hAdjUV; exact absurd hAdjUV (G.loopless.irrefl w)
            · rw [hUW] at hAdjUV ⊢
              have hvInStack : v ∈ stack := by
                by_contra hvNotStack
                exact hClosed v hvOld hvNotStack w hwComp hwNotVis (SimpleGraph.Adj.symm hAdjUV)
              obtain ⟨j, hjLt, rfl⟩ := List.getElem_of_mem hvInStack
              have hvNeW : stack[j]'hjLt ≠ w := fun h => hwNotVis (h ▸ hvOld)
              have hDepV : depth' (stack[j]'hjLt) = j := by
                simp [depth', hvNeW, hStackDep j hjLt]
              have hDepW : depth' w = stack.length := by simp [depth', hTipDep]; omega
              right
              refine ⟨by omega, ?_⟩
              have hSub : depth' w - depth' (stack[j]'hjLt) = (stack.length - 1 - j) + 1 := by omega
              rw [hSub, Function.iterate_succ_apply]
              have hPar'W : parent' w = tip := by simp [parent']
              rw [hPar'W, hIterOld _ tip hTipVis, hStackAnc (stack.length - 1 - j) (by omega)]
              congr 1; omega
            · rw [hVW] at hAdjUV ⊢
              have huInStack : u ∈ stack := by
                by_contra huNotStack
                exact hClosed u huOld huNotStack w hwComp hwNotVis hAdjUV
              obtain ⟨j, hjLt, rfl⟩ := List.getElem_of_mem huInStack
              have huNeW : stack[j]'hjLt ≠ w := fun h => hwNotVis (h ▸ huOld)
              have hDepU : depth' (stack[j]'hjLt) = j := by
                simp [depth', huNeW, hStackDep j hjLt]
              have hDepW : depth' w = stack.length := by simp [depth', hTipDep]; omega
              left
              refine ⟨by omega, ?_⟩
              have hSub : depth' w - depth' (stack[j]'hjLt) = (stack.length - 1 - j) + 1 := by omega
              rw [hSub, Function.iterate_succ_apply]
              have hPar'W : parent' w = tip := by simp [parent']
              rw [hPar'W, hIterOld _ tip hTipVis, hStackAnc (stack.length - 1 - j) (by omega)]
              congr 1; omega
            · have huNeW : u ≠ w := fun h => hwNotVis (h ▸ huOld)
              have hvNeW : v ≠ w := fun h => hwNotVis (h ▸ hvOld)
              simp only [depth', huNeW, hvNeW, ite_false]
              rcases hCompAdj u huOld v hvOld hAdjUV with ⟨hLe, hIt⟩ | ⟨hLe, hIt⟩
              · exact Or.inl ⟨hLe, by rw [hIterOld _ v hvOld]; exact hIt⟩
              · exact Or.inr ⟨hLe, by rw [hIterOld _ u huOld]; exact hIt⟩)
          hStack'Ne
          (by
            rw [List.nodup_append]
            refine ⟨hStackNd, List.nodup_singleton w, fun a ha b hb hEq => ?_⟩
            rw [List.mem_singleton.mp hb] at hEq
            exact hwNotVis (hEq ▸ hStackVis a ha))
          (by
            intro v hv
            rcases List.mem_append.mp hv with hvS | hvW
            · exact Finset.mem_insert_of_mem (hStackVis v hvS)
            · exact (List.mem_singleton.mp hvW) ▸ Finset.mem_insert_self _ _)
          (by
            simp only [stack']
            rw [List.getElem_append_left hStackPos]
            exact hStackStart)
          (by
            intro idx hIdx
            by_cases hInS : idx < stack.length
            · have hGet : stack'[idx]'hIdx = stack[idx]'hInS := List.getElem_append_left hInS
              rw [hGet]
              have hNeW : stack[idx]'hInS ≠ w := fun h => hwNotVis (h ▸ hStackVis _ (List.getElem_mem hInS))
              simp [depth', hNeW, hStackDep idx hInS]
            · have hEq : idx = stack.length := by omega
              have hGet : stack'[idx]'hIdx = w := by
                simp only [stack']
                rw [List.getElem_append_right (by omega)]
                simp [hEq]
              rw [hGet]
              simp [depth', hTipDep]; omega)
          (by
            intro idx hIdx
            by_cases hInS : idx + 1 < stack.length
            · have hGetA : stack'[idx]'(by omega) = stack[idx]'(by omega) :=
                List.getElem_append_left (by omega)
              have hGetB : stack'[idx + 1]'hIdx = stack[idx + 1]'hInS :=
                List.getElem_append_left hInS
              rw [hGetA, hGetB]
              have hNeW : stack[idx + 1]'hInS ≠ w := fun h =>
                hwNotVis (h ▸ hStackVis _ (List.getElem_mem hInS))
              simp [parent', hNeW, hStackPar idx hInS]
            · have hEq : idx = stack.length - 1 := by omega
              have hGetA : stack'[idx]'(by omega) = tip := by
                simp only [stack', tip]
                rw [List.getElem_append_left (by omega)]
                congr 1
              have hGetB : stack'[idx + 1]'hIdx = w := by
                simp only [stack']
                rw [List.getElem_append_right (by omega)]
                have hSub : idx + 1 - stack.length = 0 := by omega
                simp [hSub]
              rw [hGetA, hGetB]
              simp [parent'])
          (by
            intro u huVis' huNotS' y hyComp hyNotVis'
            have huNeW : u ≠ w := fun h => huNotS' (by simp [stack', h])
            have huVis : u ∈ visited := (Finset.mem_insert.mp huVis').resolve_left huNeW
            have huNotS : u ∉ stack := fun h => huNotS' (List.mem_append_left _ h)
            have hyNotVis : y ∉ visited := fun h => hyNotVis' (Finset.mem_insert_of_mem h)
            exact hClosed u huVis huNotS y hyComp hyNotVis)
        refine ⟨T, fun v hv => ?_⟩
        have hvNeW : v ≠ w := fun h => hwNotVis (h ▸ hv)
        obtain ⟨hD, hP⟩ := hTAgree v (Finset.mem_insert_of_mem hv)
        exact ⟨by simpa [depth', hvNeW] using hD, by simpa [parent', hvNeW] using hP⟩
      · -- No unvisited neighbor of `tip`! Pop `tip` if `2 ≤ stack.length`, else we're done!
        push Not at hPush
        by_cases hPop : 2 ≤ stack.length
        · let stack' := stack.dropLast
          have hStack'Len : stack'.length = stack.length - 1 := List.length_dropLast
          have hStack'Ne : stack' ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hFuel' : 2 * (comp.card - visited.card) + stack'.length ≤ fuel := by omega
          exact ih visited stack' parent depth hFuel' hVisSub hRootVis hDepRoot hParRoot
            hParMem hParAdj hDepSucc hDepPos hCompAdj hStack'Ne
            (hStackNd.sublist (List.dropLast_sublist stack))
            (fun v hv => hStackVis v (List.mem_of_mem_dropLast hv))
            (by
              have hGet : stack'[0]'(List.length_pos_of_ne_nil hStack'Ne) = stack[0]'hStackPos := by
                dsimp only [stack']; exact List.getElem_dropLast (by rw [List.length_dropLast]; omega)
              rw [hGet]; exact hStackStart)
            (fun idx hIdx => by
              have hGet : stack'[idx]'hIdx = stack[idx]'(by omega) := by
                dsimp only [stack']; exact List.getElem_dropLast hIdx
              rw [hGet]; exact hStackDep idx (by omega))
            (fun idx hIdx => by
              have hIdxL : idx < stack.dropLast.length := by rw [List.length_dropLast]; omega
              have hGetA : stack'[idx]'(by omega) = stack[idx]'(by omega) := by
                dsimp only [stack']; exact List.getElem_dropLast hIdxL
              have hGetB : stack'[idx + 1]'hIdx = stack[idx + 1]'(by omega) := by
                dsimp only [stack']; exact List.getElem_dropLast hIdx
              rw [hGetA, hGetB]; exact hStackPar idx (by omega))
            (by
              intro u huVis huNotS' y hyComp hyNotVis
              by_cases huS : u ∈ stack
              · -- `u ∈ stack \ stack.dropLast`, so `u = tip`!
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem huS
                have hjEnd : j = stack.length - 1 := by
                  by_contra hNe
                  have hjLt : j < stack'.length := by omega
                  apply huNotS'
                  have hEq : stack'[j]'hjLt = stack[j]'hj := by
                    dsimp only [stack']; exact List.getElem_dropLast hjLt
                  rw [← hEq]
                  exact List.getElem_mem hjLt
                have hEqTip : stack[j]'hj = tip := by simp [tip, hjEnd]
                rw [hEqTip]
                exact hPush y hyComp hyNotVis
              · exact hClosed u huVis huS y hyComp hyNotVis)
        · -- `stack.length = 1`, so `stack = [root]`, and `tip = root` has no unvisited neighbor!
          -- By connectedness of `comp`, `visited = comp`!
          have hStackEqUnit : stack.length = 1 := by omega
          have hVisEqComp : visited = comp := by
            apply Finset.Subset.antisymm hVisSub
            intro x hxComp
            by_contra hxNotVis
            obtain ⟨walk, hWalkSub, hWalkHead, hWalkEnd⟩ := hConn.2 root hRootMem x hxComp
            have hWalkPos := isSimplePath_length_pos hWalkSub.1
            have hExitEx : ∃ k : ℕ, ∃ hk : k < walk.length, walk[k]'hk ∉ visited :=
              ⟨walk.length - 1, by omega, by
                rwa [isSimplePath_end_getElem ⟨hWalkSub.1, hWalkHead, hWalkEnd⟩ hWalkPos]⟩
            let hit := Nat.find hExitEx
            obtain ⟨hHitLt, hHitNotVis⟩ := Nat.find_spec hExitEx
            have hHitPos : 0 < hit := by
              by_contra hLe
              have hEq : hit = 0 := by omega
              have hHead : walk[0]'hWalkPos = root :=
                isSimplePath_head_getElem ⟨hWalkSub.1, hWalkHead, hWalkEnd⟩ hWalkPos
              have hRootNot : root ∉ visited := by
                rw [← hHead]
                have hF : Nat.find hExitEx = 0 := hEq
                simpa only [hF] using hHitNotVis
              exact hRootNot hRootVis
            have hBackVis : walk[hit - 1]'(by omega) ∈ visited := by
              by_contra hNot
              exact Nat.find_min hExitEx (by omega) ⟨by omega, hNot⟩
            have hAdjLink : G.Adj (walk[hit - 1]'(by omega)) (walk[hit]'hHitLt) := by
              have hE := hWalkSub.1.2.2 (hit - 1) (by omega)
              have hS : hit - 1 + 1 = hit := by omega
              simpa only [hS] using hE
            by_cases hBackS : walk[hit - 1]'(by omega) ∈ stack
            · obtain ⟨j, hj, hEqJ⟩ := List.getElem_of_mem hBackS
              have hjZ : j = 0 := by omega
              have hEqTip : walk[hit - 1]'(by omega) = tip := by
                rw [← hEqJ]; simp [tip, hjZ, hStackEqUnit]
              rw [hEqTip] at hAdjLink
              exact hPush _ (hWalkSub.2 _ (List.getElem_mem hHitLt)) hHitNotVis hAdjLink
            · exact hClosed _ hBackVis hBackS _ (hWalkSub.2 _ (List.getElem_mem hHitLt)) hHitNotVis hAdjLink
          subst hVisEqComp
          exact ⟨⟨parent, depth, hRootVis, hDepRoot, hParRoot, hParMem, hParAdj, hDepSucc,
            hDepPos, hCompAdj⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  -- Build the initial state on `visited = basePath.toFinset`, `stack = basePath`
  let initDepth : V → ℕ := fun v =>
    if h : ∃ idx : Fin basePath.length, basePath[idx.val] = v then h.choose.val else 0
  let initParent : V → V := fun v =>
    if h : ∃ idx : Fin basePath.length, basePath[idx.val] = v then
      if hPos : 0 < h.choose.val then basePath[h.choose.val - 1]'(by have := h.choose.isLt; omega)
      else root
    else root
  have hInitDep : ∀ (k : ℕ) (hk : k < basePath.length), initDepth (basePath[k]'hk) = k := by
    intro k hk
    have hEx : ∃ idx : Fin basePath.length, basePath[idx.val] = basePath[k]'hk := ⟨⟨k, hk⟩, rfl⟩
    simp only [initDepth, hEx, dite_true]
    exact (List.Nodup.getElem_inj_iff hBase.1.2.1).mp hEx.choose_spec
  have hInitPar : ∀ (k : ℕ) (hk : k + 1 < basePath.length),
      initParent (basePath[k + 1]'hk) = basePath[k]'(by omega) := by
    intro k hk
    have hEx : ∃ idx : Fin basePath.length, basePath[idx.val] = basePath[k + 1]'hk :=
      ⟨⟨k + 1, hk⟩, rfl⟩
    have hCh : hEx.choose.val = k + 1 :=
      (List.Nodup.getElem_inj_iff hBase.1.2.1).mp hEx.choose_spec
    simp only [initParent, hEx, dite_true]
    have hPos : 0 < hEx.choose.val := by omega
    simp only [hPos, dite_true]
    congr 1; omega
  have hInitParRoot : initParent root = root := by
    have hEx : ∃ idx : Fin basePath.length, basePath[idx.val] = root := ⟨⟨0, hBasePos⟩, rfl⟩
    have hCh : hEx.choose.val = 0 :=
      (List.Nodup.getElem_inj_iff hBase.1.2.1).mp hEx.choose_spec
    simp only [initParent, hEx, dite_true]
    have hNotPos : ¬ 0 < hEx.choose.val := by omega
    simp [hNotPos]
  have hInitIter : ∀ (d k : ℕ) (hk : k < basePath.length), d ≤ k →
      initParent^[d] (basePath[k]'hk) = basePath[k - d]'(by omega) := by
    intro d
    induction d with
    | zero => intro k hk _; simp
    | succ m ihD =>
      intro k hk hLe
      rw [Function.iterate_succ_apply]
      have hLink : initParent (basePath[k]'hk) = basePath[k - 1]'(by omega) := by
        have hEq : k - 1 + 1 = k := by omega
        simpa only [hEq] using hInitPar (k - 1) (by omega)
      rw [hLink, ihD (k - 1) (by omega) (by omega)]
      congr 1; omega
  obtain ⟨T, hTAgree⟩ := hLoop (2 * comp.card + basePath.length) basePath.toFinset basePath
    initParent initDepth (by omega)
    (fun v hv => hBase.2 v (List.mem_toFinset.mp hv))
    (List.mem_toFinset.mpr (List.getElem_mem hBasePos))
    (hInitDep 0 hBasePos)
    hInitParRoot
    (by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
      by_cases hkZ : k = 0
      · subst hkZ; rw [hInitParRoot]; exact List.mem_toFinset.mpr (List.getElem_mem hBasePos)
      · have hEq : k - 1 + 1 = k := by omega
        have hPar := hInitPar (k - 1) (by omega)
        simp only [hEq] at hPar
        rw [hPar]
        exact List.mem_toFinset.mpr (List.getElem_mem (by omega)))
    (by
      intro v hv hvNeRoot
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
      have hkPos : 0 < k := by
        by_contra hLe
        have hkZ : k = 0 := by omega
        exact hvNeRoot (by simp [root, hkZ])
      have hEq : k - 1 + 1 = k := by omega
      have hPar := hInitPar (k - 1) (by omega)
      simp only [hEq] at hPar
      rw [hPar]
      have hEdge := hBase.1.2.2 (k - 1) (by omega)
      simp only [hEq] at hEdge
      exact SimpleGraph.Adj.symm hEdge)
    (by
      intro v hv hvNeRoot
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
      have hkPos : 0 < k := by
        by_contra hLe
        have hkZ : k = 0 := by omega
        exact hvNeRoot (by simp [root, hkZ])
      have hEq : k - 1 + 1 = k := by omega
      have hPar := hInitPar (k - 1) (by omega)
      simp only [hEq] at hPar
      rw [hPar, hInitDep k hk, hInitDep (k - 1) (by omega)]
      omega)
    (by
      intro v hv hvNeRoot
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
      rw [hInitDep k hk]
      by_contra hLe
      have hkZ : k = 0 := by omega
      exact hvNeRoot (by simp [root, hkZ]))
    (by
      intro u hu v hv _
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hu)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
      rw [hInitDep i hi, hInitDep j hj]
      by_cases hLe : i ≤ j
      · left
        refine ⟨hLe, ?_⟩
        rw [hInitIter (j - i) j hj (by omega)]
        congr 1; omega
      · right
        refine ⟨by omega, ?_⟩
        rw [hInitIter (i - j) i hi (by omega)]
        congr 1; omega)
    hBase.1.1 hBase.1.2.1 (fun v hv => List.mem_toFinset.mpr hv) rfl hInitDep hInitPar
    (fun u huVis huNot => absurd (List.mem_toFinset.mp huVis) huNot)
  refine ⟨T, fun k => ?_, fun k hk => ?_⟩
  · exact (hTAgree _ (List.mem_toFinset.mpr (List.getElem_mem k.isLt))).1.trans (hInitDep k.val k.isLt)
  · exact (hTAgree _ (List.mem_toFinset.mpr (List.getElem_mem hk))).2.trans (hInitPar k hk)

end DfsTreeStructure

section DegreeSumLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: in any connected graph, if `basePath` is a longest path of length `p < comp.card`
(not Hamiltonian), then the sum of `basePath`-degrees of its two endpoints is at most `p - 1`
(Pósa rotation bound `eq:31-posa`). -/
lemma longest_path_endpoints_deg_sum_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {comp : Finset V} {basePath : List V}
    (hConn : IsConnectedSubgraph G comp)
    (hBase : PathInSubgraph G comp basePath)
    (hMax : basePath.length = maxPathVertices G comp)
    (hNonHam : basePath.length < comp.card) :
    degIn G basePath.toFinset (basePath[0]'(isSimplePath_length_pos hBase.1)) +
      degIn G basePath.toFinset (basePath[basePath.length - 1]'(by
        have := isSimplePath_length_pos hBase.1; omega)) ≤ basePath.length - 1 := by
  have hPos : 0 < basePath.length := isSimplePath_length_pos hBase.1
  let headV := basePath[0]'hPos
  let tailV := basePath[basePath.length - 1]'(by omega)
  -- First show `basePath` cannot be closed into a cycle on its own vertices (else `comp` connectedness
  -- gives an outside vertex adjacent to the cycle, extending to a path of length `basePath.length + 1`!)
  have hNoCycle : ∀ (c : List V), IsSimpleCycle G c → c.toFinset = basePath.toFinset → False := by
    intro c hc hEqSet
    have hOutEx : ∃ w ∈ comp, w ∉ basePath.toFinset := by
      by_contra hAll
      push Not at hAll
      have hLe := Finset.card_le_card hAll
      rw [List.toFinset_card_of_nodup hBase.1.2.1] at hLe
      omega
    obtain ⟨w, hwComp, hwNot⟩ := hOutEx
    obtain ⟨walk, hWalkSub, hWalkH, hWalkE⟩ := hConn.2 headV (hBase.2 headV (List.getElem_mem hPos)) w hwComp
    have hWalkPos := isSimplePath_length_pos hWalkSub.1
    have hExitEx : ∃ k : ℕ, ∃ hk : k < walk.length, walk[k]'hk ∉ basePath.toFinset :=
      ⟨walk.length - 1, by omega, by
        rwa [isSimplePath_end_getElem ⟨hWalkSub.1, hWalkH, hWalkE⟩ hWalkPos]⟩
    let hit := Nat.find hExitEx
    obtain ⟨hHitLt, hHitNot⟩ := Nat.find_spec hExitEx
    have hHitPos : 0 < hit := by
      by_contra hLe
      have hEq : hit = 0 := by omega
      have hStart : walk[0]'hWalkPos = headV :=
        isSimplePath_head_getElem ⟨hWalkSub.1, hWalkH, hWalkE⟩ hWalkPos
      have hHeadNot : headV ∉ basePath.toFinset := by
        rw [← hStart]
        have hF : Nat.find hExitEx = 0 := hEq
        simpa only [hF] using hHitNot
      exact hHeadNot (List.mem_toFinset.mpr (List.getElem_mem hPos))
    have hBackIn : walk[hit - 1]'(by omega) ∈ c := by
      have hMem : walk[hit - 1]'(by omega) ∈ basePath.toFinset := by
        by_contra hNot
        exact Nat.find_min hExitEx (by omega) ⟨by omega, hNot⟩
      exact List.mem_toFinset.mp (hEqSet ▸ hMem)
    have hAdjOut : G.Adj (walk[hit]'hHitLt) (walk[hit - 1]'(by omega)) := by
      have hE := hWalkSub.1.2.2 (hit - 1) (by omega)
      have hS : hit - 1 + 1 = hit := by omega
      exact SimpleGraph.Adj.symm (by simpa only [hS] using hE)
    obtain ⟨idx, hIdx, hEqC⟩ := List.getElem_of_mem hBackIn
    let rotC := c.rotate idx
    have hRotCyc : IsSimpleCycle G rotC := isSimpleCycle_rotate hc idx
    have hRotPath : IsSimplePath G rotC := isSimpleCycle_to_path hRotCyc
    have hRotHead : rotC.head? = some (walk[hit - 1]'(by omega)) := by
      have hLen : rotC.length = c.length := List.length_rotate c idx
      have hCGe := hc.1
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      congr 1
      simp only [rotC, List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hIdx]
      exact hEqC
    have hOutNotRot : walk[hit]'hHitLt ∉ rotC := by
      intro hIn
      have hInC : walk[hit]'hHitLt ∈ c := (List.mem_rotate).mp hIn
      exact hHitNot (hEqSet.subset (List.mem_toFinset.mpr hInC))
    have hExtPath : PathInSubgraph G comp ((walk[hit]'hHitLt) :: rotC) := by
      refine ⟨isSimplePath_cons hRotPath hRotHead hAdjOut hOutNotRot, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hvR
      · exact hWalkSub.2 _ (List.getElem_mem hHitLt)
      · have hvB : v ∈ basePath.toFinset := hEqSet ▸ List.mem_toFinset.mpr ((List.mem_rotate).mp hvR)
        exact hBase.2 v (List.mem_toFinset.mp hvB)
    have hExtLen : ((walk[hit]'hHitLt) :: rotC).length = basePath.length + 1 := by
      have hCardEq : c.length = basePath.length := by
        rw [← List.toFinset_card_of_nodup hc.2.1, hEqSet, List.toFinset_card_of_nodup hBase.1.2.1]
      simp [rotC, List.length_rotate, hCardEq]
    have hLe := path_length_le_maxPathVertices hExtPath
    omega
  -- Now map neighbors of `headV` on `basePath` to their predecessors `j - 1 ∈ range (basePath.length - 1)`,
  -- and neighbors of `tailV` to their indices `j ∈ range (basePath.length - 1)`, and show disjointness!
  let setHead : Finset ℕ := (Finset.range (basePath.length - 1)).filter
    (fun k => ∃ hk : k + 1 < basePath.length, G.Adj headV (basePath[k + 1]'hk))
  let setTail : Finset ℕ := (Finset.range (basePath.length - 1)).filter
    (fun k => ∃ hk : k < basePath.length, G.Adj tailV (basePath[k]'hk))
  have hCardHead : setHead.card = degIn G basePath.toFinset headV := by
    unfold degIn
    refine Finset.card_bij (fun k hk => basePath[k + 1]'(by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega)) ?_ ?_ ?_
    · intro k hk
      obtain ⟨_, hAdj⟩ := (Finset.mem_filter.mp hk).2
      exact mem_neighborsIn.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), hAdj⟩
    · intro kA _ kB _ hEq
      have := (List.Nodup.getElem_inj_iff hBase.1.2.1).mp hEq
      omega
    · intro w hw
      rw [mem_neighborsIn] at hw
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw.1)
      have hjPos : 0 < j := by
        by_contra hLe
        have hjZ : j = 0 := by omega
        subst hjZ
        exact G.loopless.irrefl headV hw.2
      refine ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩, ?_⟩
      · have hS : j - 1 + 1 = j := by omega
        simpa only [hS] using hw.2
      · congr 1; omega
  have hCardTail : setTail.card = degIn G basePath.toFinset tailV := by
    unfold degIn
    refine Finset.card_bij (fun k hk => basePath[k]'(by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega)) ?_ ?_ ?_
    · intro k hk
      obtain ⟨_, hAdj⟩ := (Finset.mem_filter.mp hk).2
      exact mem_neighborsIn.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), hAdj⟩
    · intro kA _ kB _ hEq
      exact (List.Nodup.getElem_inj_iff hBase.1.2.1).mp hEq
    · intro w hw
      rw [mem_neighborsIn] at hw
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw.1)
      have hjLt : j < basePath.length - 1 := by
        by_contra hGe
        have hjEnd : j = basePath.length - 1 := by omega
        have hEq : basePath[j]'hj = tailV := by simp [tailV, hjEnd]
        rw [hEq] at hw
        exact G.loopless.irrefl tailV hw.2
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjLt, hj, hw.2⟩, rfl⟩
  have hDisj : Disjoint setHead setTail := by
    rw [Finset.disjoint_left]
    intro k hkH hkT
    have hkLt : k < basePath.length - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hkH).1
    obtain ⟨hkS, hAdjH⟩ := (Finset.mem_filter.mp hkH).2
    obtain ⟨hkL, hAdjT⟩ := (Finset.mem_filter.mp hkT).2
    -- Note `basePath.length ≥ 3` because if `k = 0` then `G.Adj tailV headV` (and if `length ≤ 2`,
    -- `comp` connectedness gives a 3-path? Wait: if `length = 2` then `k = 0`, `headV = basePath[0]`,
    -- `tailV = basePath[1]`, and `k ∈ setTail` means `G.Adj tailV headV`, which holds even for a 2-path!
    -- Wait: can `basePath.length ≤ 2` when `basePath.length < comp.card` and `comp` is connected?!
    -- NO!! If `comp` is connected and `comp.card ≥ 3`, ANY longest path has length `≥ 3`!
    -- Let's prove `3 ≤ basePath.length` directly from `hNonHam` + `hConn`!
    have hLenGe : 3 ≤ basePath.length := by
      by_contra hLt
      -- Either `basePath.length = 1` (impossible since `comp.card ≥ 2` and connected gives an edge!)
      -- or `basePath.length = 2` (since `comp.card ≥ 3` and connected, some third vertex attaches to `basePath[0]` or `basePath[1]`, giving a 3-path!)
      have hOutEx : ∃ w ∈ comp, w ∉ basePath.toFinset := by
        by_contra hAll
        push Not at hAll
        have hLe := Finset.card_le_card hAll
        rw [List.toFinset_card_of_nodup hBase.1.2.1] at hLe
        omega
      obtain ⟨w, hwComp, hwNot⟩ := hOutEx
      obtain ⟨walk, hWalkSub, hWalkH, hWalkE⟩ := hConn.2 headV (hBase.2 headV (List.getElem_mem hPos)) w hwComp
      have hWalkPos := isSimplePath_length_pos hWalkSub.1
      have hExitEx : ∃ m : ℕ, ∃ hm : m < walk.length, walk[m]'hm ∉ basePath.toFinset :=
        ⟨walk.length - 1, by omega, by
          rwa [isSimplePath_end_getElem ⟨hWalkSub.1, hWalkH, hWalkE⟩ hWalkPos]⟩
      let hit := Nat.find hExitEx
      obtain ⟨hHitLt, hHitNot⟩ := Nat.find_spec hExitEx
      have hHitPos : 0 < hit := by
        by_contra hLe
        have hEq : hit = 0 := by omega
        have hStart : walk[0]'hWalkPos = headV :=
          isSimplePath_head_getElem ⟨hWalkSub.1, hWalkH, hWalkE⟩ hWalkPos
        have hHeadNot : headV ∉ basePath.toFinset := by
          rw [← hStart]
          have hF : Nat.find hExitEx = 0 := hEq
          simpa only [hF] using hHitNot
        exact hHeadNot (List.mem_toFinset.mpr (List.getElem_mem hPos))
      have hBackIn : walk[hit - 1]'(by omega) ∈ basePath := by
        apply List.mem_toFinset.mp
        by_contra hNot
        exact Nat.find_min hExitEx (by omega) ⟨by omega, hNot⟩
      have hAdjOut : G.Adj (walk[hit]'hHitLt) (walk[hit - 1]'(by omega)) := by
        have hE := hWalkSub.1.2.2 (hit - 1) (by omega)
        have hS : hit - 1 + 1 = hit := by omega
        exact SimpleGraph.Adj.symm (by simpa only [hS] using hE)
      obtain ⟨idx, hIdx, hEqB⟩ := List.getElem_of_mem hBackIn
      have hIdxEnd : idx = 0 ∨ idx = basePath.length - 1 := by omega
      rcases hIdxEnd with hZ | hEnd
      · have hBaseHead : basePath.head? = some (walk[hit - 1]'(by omega)) := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hPos]
          congr 1; simpa [hZ] using hEqB
        have hExt : PathInSubgraph G comp ((walk[hit]'hHitLt) :: basePath) :=
          ⟨isSimplePath_cons hBase.1 hBaseHead hAdjOut (fun h => hHitNot (List.mem_toFinset.mpr h)),
            fun v hv => by
              rcases List.mem_cons.mp hv with rfl | hvB
              · exact hWalkSub.2 _ (List.getElem_mem hHitLt)
              · exact hBase.2 v hvB⟩
        have hLe := path_length_le_maxPathVertices hExt
        simp [hMax] at hLe
      · have hRevPath := isSimplePath_reverse hBase.1
        have hRevHead : basePath.reverse.head? = some (walk[hit - 1]'(by omega)) := by
          rw [List.head?_reverse, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
          congr 1; simpa [hEnd] using hEqB
        have hExt : PathInSubgraph G comp ((walk[hit]'hHitLt) :: basePath.reverse) :=
          ⟨isSimplePath_cons hRevPath hRevHead hAdjOut
              (fun h => hHitNot (List.mem_toFinset.mpr (List.mem_reverse.mp h))),
            fun v hv => by
              rcases List.mem_cons.mp hv with rfl | hvB
              · exact hWalkSub.2 _ (List.getElem_mem hHitLt)
              · exact hBase.2 v (List.mem_reverse.mp hvB)⟩
        have hLe := path_length_le_maxPathVertices hExt
        simp [hMax] at hLe
    -- Now close `basePath` into a cycle using `headV ~ basePath[k+1]` and `tailV ~ basePath[k]`!
    -- `cyc = subpath basePath 0 k ++ (subpath basePath (k + 1) (basePath.length - 1)).reverse`
    let leftSeg := subpath basePath 0 k
    let rightSeg := (subpath basePath (k + 1) (basePath.length - 1)).reverse
    have hLeftP := isSimplePathBetween_subpath hBase.1 (Nat.zero_le k) hkL
    have hRightP := isSimplePathBetween_reverse
      (isSimplePathBetween_subpath hBase.1 (by omega : k + 1 ≤ basePath.length - 1) (by omega))
    have hLeftLen : leftSeg.length = k + 1 := subpath_length (Nat.zero_le k) hkL
    have hRightLen : rightSeg.length = basePath.length - 1 - (k + 1) + 1 := by
      dsimp only [rightSeg]
      rw [List.length_reverse]
      exact subpath_length (by omega : k + 1 ≤ basePath.length - 1) (by omega)
    have hDisjLR : ∀ v ∈ leftSeg, v ∉ rightSeg := by
      intro v hvL hvR
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvL
      obtain ⟨j, hj, hEqR⟩ := List.getElem_of_mem (List.mem_reverse.mp hvR)
      rw [subpath_getElem hi] at hEqR
      rw [subpath_getElem hj] at hEqR
      have hIdxEq := (List.Nodup.getElem_inj_iff hBase.1.2.1).mp hEqR
      omega
    have hJoinP : IsSimplePathBetween G headV (basePath[k + 1]'hkS) (leftSeg ++ rightSeg) := by
      have hLeftPos : 0 < leftSeg.length := by omega
      have hRightPos : 0 < rightSeg.length := by omega
      have hLeftEnd := isSimplePath_end_getElem hLeftP hLeftPos
      have hRightStart := isSimplePath_head_getElem hRightP hRightPos
      have hBridgeAdj : G.Adj (basePath[k]'hkL) tailV := SimpleGraph.Adj.symm hAdjT
      have hFullNd : (leftSeg ++ rightSeg).Nodup :=
        List.nodup_append.mpr ⟨hLeftP.1.2.1, hRightP.1.2.1, fun a ha b hb hEq =>
          hDisjLR a ha (hEq ▸ hb)⟩
      have hFullAdj : ∀ (idx : ℕ) (hIdx : idx + 1 < (leftSeg ++ rightSeg).length),
          G.Adj ((leftSeg ++ rightSeg)[idx]'(by omega)) ((leftSeg ++ rightSeg)[idx + 1]'hIdx) := by
        intro idx hIdx
        rw [List.length_append] at hIdx
        by_cases hInL : idx + 1 < leftSeg.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hInL]
          exact hLeftP.1.2.2 idx hInL
        · by_cases hBr : idx + 1 = leftSeg.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have hEqA : idx = leftSeg.length - 1 := by omega
            have hEqB : idx + 1 - leftSeg.length = 0 := by omega
            have hLA : leftSeg[idx]'(by omega) = basePath[k]'hkL := by simpa only [hEqA] using hLeftEnd
            have hRB : rightSeg[idx + 1 - leftSeg.length]'(by omega) = tailV := by
              simpa only [hEqB] using hRightStart
            rw [hLA, hRB]
            exact hBridgeAdj
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hS : idx + 1 - leftSeg.length = (idx - leftSeg.length) + 1 := by omega
            have hIdxR : (idx - leftSeg.length) + 1 < rightSeg.length := by omega
            have hEdgeR := hRightP.1.2.2 (idx - leftSeg.length) hIdxR
            simpa only [hS] using hEdgeR
      refine ⟨⟨by intro hNil; have hL : leftSeg = [] := (List.append_eq_nil_iff.mp hNil).1; exact hLeftP.1.1 hL,
        hFullNd, hFullAdj⟩, ?_, ?_⟩
      · rw [List.head?_append_of_ne_nil _ hLeftP.1.1]; exact hLeftP.2.1
      · rw [List.getLast?_append_of_ne_nil _ hRightP.1.1]; exact hRightP.2.2
    have hJoinLen : (leftSeg ++ rightSeg).length = basePath.length := by
      simp [List.length_append, hLeftLen, hRightLen]; omega
    have hCyc : IsSimpleCycle G (leftSeg ++ rightSeg) :=
      isSimpleCycle_of_path_adj hJoinP (by omega) (SimpleGraph.Adj.symm hAdjH)
    have hSetEq : (leftSeg ++ rightSeg).toFinset = basePath.toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        rcases List.mem_append.mp (List.mem_toFinset.mp hv) with hvL | hvR
        · exact List.mem_toFinset.mpr (subpath_mem hvL)
        · exact List.mem_toFinset.mpr (subpath_mem (List.mem_reverse.mp hvR))
      · rw [List.toFinset_card_of_nodup hCyc.2.1, List.toFinset_card_of_nodup hBase.1.2.1, hJoinLen]
    exact hNoCycle (leftSeg ++ rightSeg) hCyc hSetEq
  have hUnionSub : setHead ∪ setTail ⊆ Finset.range (basePath.length - 1) :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hLe := Finset.card_le_card hUnionSub
  rw [Finset.card_union_of_disjoint hDisj, Finset.card_range, hCardHead, hCardTail] at hLe
  exact hLe

/-- Helper: if `z ∈ comp` has all its neighbors inside a simple path `p` in `comp` (all on one side
of `z`, or `z ∉ p`), and every simple cycle in `comp` has length at most `circBound`
(`2 ≤ circBound`), then `degIn G p.toFinset z ≤ circBound - 1`. -/
lemma degIn_path_le_circBound_sub_unit {G : SimpleGraph V} [DecidableRel G.Adj]
    {comp : Finset V} {path : List V} {z : V} {circBound : ℕ}
    (hPath : PathInSubgraph G comp path) (hzComp : z ∈ comp) (hzNot : z ∉ path)
    (hCircGe : 2 ≤ circBound)
    (hCirc : ∀ c : List V, IsSimpleCycle G c → (∀ v ∈ c, v ∈ comp) → c.length ≤ circBound) :
    degIn G path.toFinset z ≤ circBound - 1 := by
  by_cases hLe : degIn G path.toFinset z ≤ 1
  · omega
  · let idxs := (Finset.range path.length).filter (fun i => ∃ h : i < path.length, G.Adj z (path[i]'h))
    have hCard : idxs.card = degIn G path.toFinset z := by
      unfold degIn
      refine Finset.card_bij (fun i hi => path[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
        ?_ ?_ ?_
      · intro i hi
        exact mem_neighborsIn.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), (Finset.mem_filter.mp hi).2.2⟩
      · intro i _ j _ hEq; exact (List.Nodup.getElem_inj_iff hPath.1.2.1).mp hEq
      · intro w hw
        rw [mem_neighborsIn] at hw
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw.1)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hw.2⟩, rfl⟩
    have hNe : idxs.Nonempty := Finset.card_pos.mp (by omega)
    let lo := idxs.min' hNe
    let hi := idxs.max' hNe
    have hLoMem : lo ∈ idxs := Finset.min'_mem idxs hNe
    have hHiMem : hi ∈ idxs := Finset.max'_mem idxs hNe
    have hLoLeHi : lo ≤ hi := Finset.min'_le idxs hi hHiMem
    have hSub : idxs ⊆ Finset.Icc lo hi := fun i hiM =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le idxs i hiM, Finset.le_max' idxs i hiM⟩
    have hSpan : degIn G path.toFinset z ≤ hi - lo + 1 := by
      have := Finset.card_le_card hSub
      rw [Nat.card_Icc, hCard] at this; omega
    obtain ⟨hLoLt, hAdjLo⟩ := (Finset.mem_filter.mp hLoMem).2
    obtain ⟨hHiLt, hAdjHi⟩ := (Finset.mem_filter.mp hHiMem).2
    let seg := subpath path lo hi
    have hSeg := isSimplePathBetween_subpath hPath.1 hLoLeHi hHiLt
    have hSegLen : seg.length = hi - lo + 1 := subpath_length hLoLeHi hHiLt
    have hzNotSeg : z ∉ seg := fun h => hzNot (subpath_mem h)
    have hCons := isSimplePathBetween_cons hSeg hAdjLo hzNotSeg
    have hCyc : IsSimpleCycle G (z :: seg) :=
      isSimpleCycle_of_path_adj hCons (by simp [hSegLen]; omega) (SimpleGraph.Adj.symm hAdjHi)
    have hCycSub : ∀ v ∈ z :: seg, v ∈ comp := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hvS
      · exact hzComp
      · exact hPath.2 v (subpath_mem hvS)
    have hBound := hCirc (z :: seg) hCyc hCycSub
    simp only [List.length_cons, hSegLen] at hBound
    omega

/-- Helper estimate (a) of Ma–Ning–Zhao Lemma `lem:31`: non-Hamiltonian path degree sum on `stayIdx`. -/
private lemma dfs_estimate_stay_nonham {G : SimpleGraph V} [DecidableRel G.Adj]
    {comp : Finset V} {basePath : List V}
    (hConn : IsConnectedSubgraph G comp)
    (hBase : PathInSubgraph G comp basePath)
    (hMax : basePath.length = maxPathVertices G comp)
    (hNonHam : basePath.length < comp.card)
    (hEndNoOut : ∀ w ∈ comp, w ∉ basePath →
      ¬ G.Adj (basePath[0]'(isSimplePath_length_pos hBase.1)) w ∧
      ¬ G.Adj (basePath[basePath.length - 1]'(by have := isSimplePath_length_pos hBase.1; omega)) w)
    {stayIdx : Finset (Fin basePath.length)}
    (hEndpointsStay : (⟨0, isSimplePath_length_pos hBase.1⟩ : Fin basePath.length) ∈ stayIdx ∧
      (⟨basePath.length - 1, by have := isSimplePath_length_pos hBase.1; omega⟩ : Fin basePath.length) ∈ stayIdx)
    (hTripleLen : stayIdx.card = 3 → 4 ≤ basePath.length) :
    ∑ i ∈ stayIdx, degIn G basePath.toFinset basePath[i.val] ≤
      stayIdx.card * (basePath.length - 2) := by
  have hBasePos : 0 < basePath.length := isSimplePath_length_pos hBase.1
  let p := basePath.length
  let root := basePath[0]'hBasePos
  have hPosa := longest_path_endpoints_deg_sum_le hConn hBase hMax hNonHam
  have hLenGePair : 2 ≤ p := by
    by_contra hLt
    have hEq : p = 1 := by omega
    have hOutEx : ∃ w ∈ comp, w ≠ root := by
      by_contra hAll
      push Not at hAll
      have hSub : comp ⊆ {root} := fun w hw => Finset.mem_singleton.mpr (hAll w hw)
      have := Finset.card_le_card hSub; simp at this; omega
    obtain ⟨w, hwComp, hwNe⟩ := hOutEx
    obtain ⟨walk, hWalkSub, hWalkH, hWalkE⟩ := hConn.2 root (hBase.2 _ (List.getElem_mem hBasePos)) w hwComp
    have hLen := isSimplePathBetween_length_ge_pair ⟨hWalkSub.1, hWalkH, hWalkE⟩ hwNe.symm
    have hLe := path_length_le_maxPathVertices hWalkSub
    omega
  let iHead : Fin p := ⟨0, hBasePos⟩
  let iTail : Fin p := ⟨p - 1, by omega⟩
  have hiHeadNeTail : iHead ≠ iTail := fun h => by
    have := congrArg Fin.val h; dsimp only [iHead, iTail] at this; omega
  have hPairSub : ({iHead, iTail} : Finset (Fin p)) ⊆ stayIdx := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · exact hEndpointsStay.1
    · rw [Finset.mem_singleton.mp hxT]; exact hEndpointsStay.2
  let innerStay := stayIdx \ {iHead, iTail}
  have hInnerCard : innerStay.card + 2 = stayIdx.card := by
    have hC := Finset.card_sdiff_add_card_eq_card hPairSub
    rw [Finset.card_pair hiHeadNeTail] at hC
    exact hC
  have hSplitStay : ∑ i ∈ stayIdx, degIn G basePath.toFinset basePath[i.val] =
      degIn G basePath.toFinset basePath[0] +
      degIn G basePath.toFinset (basePath[p - 1]'(by omega)) +
      ∑ i ∈ innerStay, degIn G basePath.toFinset basePath[i.val] := by
    have hU : stayIdx = {iHead, iTail} ∪ innerStay := (Finset.union_sdiff_of_subset hPairSub).symm
    rw [hU, Finset.sum_union Finset.disjoint_sdiff, Finset.sum_pair hiHeadNeTail]
  have hLenGeTriple : 3 ≤ p := by
    by_contra hLt
    have hEq : p = 2 := by omega
    have hOutEx : ∃ w ∈ comp, w ∉ basePath.toFinset := by
      by_contra hAll; push Not at hAll
      have := Finset.card_le_card hAll
      rw [List.toFinset_card_of_nodup hBase.1.2.1] at this; omega
    obtain ⟨w, hwComp, hwNot⟩ := hOutEx
    obtain ⟨walk, hWalkSub, hWalkH, hWalkE⟩ := hConn.2 root (hBase.2 _ (List.getElem_mem hBasePos)) w hwComp
    have hWalkPos := isSimplePath_length_pos hWalkSub.1
    have hExitEx : ∃ k : ℕ, ∃ hk : k < walk.length, walk[k]'hk ∉ basePath.toFinset :=
      ⟨walk.length - 1, by omega, by
        rwa [isSimplePath_end_getElem ⟨hWalkSub.1, hWalkH, hWalkE⟩ hWalkPos]⟩
    let hit := Nat.find hExitEx
    obtain ⟨hHitLt, hHitNot⟩ := Nat.find_spec hExitEx
    have hHitPos : 0 < hit := by
      by_contra hLe
      have hEqZ : hit = 0 := by omega
      have hStart := isSimplePath_head_getElem ⟨hWalkSub.1, hWalkH, hWalkE⟩ hWalkPos
      have hF : Nat.find hExitEx = 0 := hEqZ
      exact (by simpa only [hF] using hHitNot : walk[0]'hWalkPos ∉ basePath.toFinset)
        (hStart ▸ List.mem_toFinset.mpr (List.getElem_mem hBasePos))
    have hBackIn : walk[hit - 1]'(by omega) ∈ basePath := by
      apply List.mem_toFinset.mp; by_contra hNot; exact Nat.find_min hExitEx (by omega) ⟨by omega, hNot⟩
    have hAdjOut : G.Adj (walk[hit - 1]'(by omega)) (walk[hit]'hHitLt) := by
      have hE := hWalkSub.1.2.2 (hit - 1) (by omega)
      have hS : hit - 1 + 1 = hit := by omega
      simpa only [hS] using hE
    obtain ⟨idx, hIdx, hEqB⟩ := List.getElem_of_mem hBackIn
    have hEndOr : idx = 0 ∨ idx = p - 1 := by omega
    rw [← hEqB] at hAdjOut
    rcases hEndOr with hZ | hEnd
    · subst hZ
      exact (hEndNoOut _ (hWalkSub.2 _ (List.getElem_mem hHitLt))
        (fun h => hHitNot (List.mem_toFinset.mpr h))).1 hAdjOut
    · have hAdjTail : G.Adj (basePath[basePath.length - 1]'(by omega)) (walk[hit]'hHitLt) := by
        have hEqIdx : idx = basePath.length - 1 := hEnd
        simpa only [hEqIdx] using hAdjOut
      exact (hEndNoOut _ (hWalkSub.2 _ (List.getElem_mem hHitLt))
        (fun h => hHitNot (List.mem_toFinset.mpr h))).2 hAdjTail
  have hPosa' : degIn G basePath.toFinset basePath[0] +
      degIn G basePath.toFinset (basePath[p - 1]'(by omega)) ≤ p - 1 := hPosa
  by_cases hStayPair : stayIdx.card = 2
  · have hInnerEmpty : innerStay = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hSplitStay, hInnerEmpty, Finset.sum_empty, Nat.add_zero]
    have hBound : degIn G basePath.toFinset basePath[0] +
        degIn G basePath.toFinset (basePath[p - 1]'(by omega)) ≤ stayIdx.card * (p - 2) := by
      rw [hStayPair]; omega
    exact hBound
  · by_cases hStayTriple : stayIdx.card = 3
    · have hLenGeFour : 4 ≤ p := hTripleLen hStayTriple
      have hInnerSumLe : ∑ i ∈ innerStay, degIn G basePath.toFinset basePath[i.val] ≤ p - 1 := by
        have hCardUnit : innerStay.card = 1 := by omega
        obtain ⟨x, hxEq⟩ := Finset.card_eq_one.mp hCardUnit
        rw [hxEq, Finset.sum_singleton]
        have hDegLe := degIn_le_card_erase G basePath.toFinset basePath[x.val]
        rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr (List.getElem_mem x.isLt)),
          List.toFinset_card_of_nodup hBase.1.2.1] at hDegLe
        exact hDegLe
      rw [hSplitStay]
      have hBound : degIn G basePath.toFinset basePath[0] +
          degIn G basePath.toFinset (basePath[p - 1]'(by omega)) +
          ∑ i ∈ innerStay, degIn G basePath.toFinset basePath[i.val] ≤ stayIdx.card * (p - 2) := by
        rw [hStayTriple]; omega
      exact hBound
    · have hStayGeFour : 4 ≤ stayIdx.card := by omega
      have hPerInner : ∀ i ∈ innerStay,
          degIn G basePath.toFinset basePath[i.val] ≤
            (p - 3) + (if G.Adj basePath[0] basePath[i.val] then 1 else 0) +
              (if G.Adj (basePath[p - 1]'(by omega)) basePath[i.val] then 1 else 0) := by
        intro i hi
        have hiNeH : basePath[i.val] ≠ basePath[0] := by
          intro hEq
          have hVal : i = iHead := Fin.ext ((List.Nodup.getElem_inj_iff hBase.1.2.1).mp hEq)
          exact (Finset.mem_sdiff.mp hi).2 (hVal ▸ Finset.mem_insert_self _ _)
        have hiNeT : basePath[i.val] ≠ basePath[p - 1]'(by omega) := by
          intro hEq
          have hVal : i = iTail := Fin.ext ((List.Nodup.getElem_inj_iff hBase.1.2.1).mp hEq)
          exact (Finset.mem_sdiff.mp hi).2 (hVal ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        let core := ((basePath.toFinset.erase basePath[i.val]).erase basePath[0]).erase (basePath[p - 1]'(by omega))
        have hCoreCard : core.card = p - 3 := by
          have hMemI : basePath[i.val] ∈ basePath.toFinset := List.mem_toFinset.mpr (List.getElem_mem i.isLt)
          have hMemH : basePath[0] ∈ basePath.toFinset.erase basePath[i.val] :=
            Finset.mem_erase.mpr ⟨hiNeH.symm, List.mem_toFinset.mpr (List.getElem_mem hBasePos)⟩
          have hHNeT : basePath[p - 1]'(by omega) ≠ basePath[0] := fun h =>
            hiHeadNeTail (Fin.ext ((List.Nodup.getElem_inj_iff hBase.1.2.1).mp h.symm))
          have hMemT : basePath[p - 1]'(by omega) ∈ (basePath.toFinset.erase basePath[i.val]).erase basePath[0] :=
            Finset.mem_erase.mpr ⟨hHNeT, Finset.mem_erase.mpr ⟨hiNeT.symm, List.mem_toFinset.mpr (List.getElem_mem (by omega))⟩⟩
          dsimp only [core]
          rw [Finset.card_erase_of_mem hMemT, Finset.card_erase_of_mem hMemH,
            Finset.card_erase_of_mem hMemI, List.toFinset_card_of_nodup hBase.1.2.1]
          omega
        have hSub : neighborsIn G basePath.toFinset basePath[i.val] ⊆
            core ∪ (if G.Adj basePath[0] basePath[i.val] then {basePath[0]} else ∅) ∪
              (if G.Adj (basePath[p - 1]'(by omega)) basePath[i.val] then {basePath[p - 1]'(by omega)} else ∅) := by
          intro w hw
          rw [mem_neighborsIn] at hw
          have hwNeI : w ≠ basePath[i.val] := (G.ne_of_adj hw.2).symm
          by_cases hwH : w = basePath[0]
          · rw [hwH] at hw ⊢
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (by simp [SimpleGraph.Adj.symm hw.2]))
          · by_cases hwT : w = basePath[p - 1]'(by omega)
            · rw [hwT] at hw ⊢
              exact Finset.mem_union_right _ (by simp [SimpleGraph.Adj.symm hw.2])
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_erase.mpr ⟨hwT, Finset.mem_erase.mpr ⟨hwH, Finset.mem_erase.mpr ⟨hwNeI, hw.1⟩⟩⟩))
        have hLe := Finset.card_le_card hSub
        have hUnA := Finset.card_union_le
          (core ∪ (if G.Adj basePath[0] basePath[i.val] then {basePath[0]} else ∅))
          (if G.Adj (basePath[p - 1]'(by omega)) basePath[i.val] then {basePath[p - 1]'(by omega)} else ∅)
        have hUnB := Finset.card_union_le core
          (if G.Adj basePath[0] basePath[i.val] then {basePath[0]} else ∅)
        have hIfH : (if G.Adj basePath[0] basePath[i.val] then ({basePath[0]} : Finset V) else ∅).card =
            if G.Adj basePath[0] basePath[i.val] then 1 else 0 := by split_ifs <;> simp
        have hIfT : (if G.Adj (basePath[p - 1]'(by omega)) basePath[i.val] then
              ({basePath[p - 1]'(by omega)} : Finset V) else ∅).card =
            if G.Adj (basePath[p - 1]'(by omega)) basePath[i.val] then 1 else 0 := by split_ifs <;> simp
        unfold degIn; omega
      have hSumIndH : ∑ i ∈ innerStay, (if G.Adj basePath[0] basePath[i.val] then 1 else 0) ≤
          degIn G basePath.toFinset basePath[0] := by
        rw [← Finset.card_filter]
        unfold degIn
        refine Finset.card_le_card_of_injOn (fun i => basePath[i.val]) ?_ ?_
        · intro i hi
          rw [Finset.mem_coe, Finset.mem_filter] at hi
          exact mem_neighborsIn.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem i.isLt), hi.2⟩
        · intro iA _ iB _ hEq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hBase.1.2.1).mp hEq)
      have hSumIndT : ∑ i ∈ innerStay, (if G.Adj (basePath[p - 1]'(by omega)) basePath[i.val] then 1 else 0) ≤
          degIn G basePath.toFinset (basePath[p - 1]'(by omega)) := by
        rw [← Finset.card_filter]
        unfold degIn
        refine Finset.card_le_card_of_injOn (fun i => basePath[i.val]) ?_ ?_
        · intro i hi
          rw [Finset.mem_coe, Finset.mem_filter] at hi
          exact mem_neighborsIn.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem i.isLt), hi.2⟩
        · intro iA _ iB _ hEq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hBase.1.2.1).mp hEq)
      have hInnerSum := Finset.sum_le_sum hPerInner
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hInnerSum
      rw [hSplitStay]
      have hMulA : innerStay.card * (p - 3) + 2 * (p - 1) ≤ stayIdx.card * (p - 2) := by
        have hPGeFour : 4 ≤ p := by
          have := Finset.card_le_card (Finset.subset_univ stayIdx)
          rw [Finset.card_univ, Fintype.card_fin] at this; omega
        have hEq : stayIdx.card * (p - 2) = stayIdx.card * (p - 3) + stayIdx.card := by
          have : p - 2 = (p - 3) + 1 := by omega
          rw [this, mul_add, mul_one]
        have hEqB : stayIdx.card * (p - 3) = innerStay.card * (p - 3) + 2 * (p - 3) := by
          rw [← hInnerCard, add_mul]
        omega
      change degIn G basePath.toFinset basePath[0] +
        degIn G basePath.toFinset (basePath[p - 1]'(by omega)) +
        ∑ i ∈ innerStay, degIn G basePath.toFinset basePath[i.val] ≤ stayIdx.card * (p - 2)
      omega

/-- Helper estimate (b) of Ma–Ning–Zhao Lemma `lem:31`: circumference path degree sum on `stayIdx`. -/
private lemma dfs_estimate_stay_circ {G : SimpleGraph V} [DecidableRel G.Adj]
    {comp : Finset V} {basePath : List V}
    (hBase : PathInSubgraph G comp basePath)
    {stayIdx : Finset (Fin basePath.length)}
    (hEndpointsStay : (⟨0, isSimplePath_length_pos hBase.1⟩ : Fin basePath.length) ∈ stayIdx ∧
      (⟨basePath.length - 1, by have := isSimplePath_length_pos hBase.1; omega⟩ : Fin basePath.length) ∈ stayIdx)
    {circBound : ℕ} (hCGe : 2 ≤ circBound)
    (hCirc : ∀ c : List V, IsSimpleCycle G c → (∀ v ∈ c, v ∈ comp) → c.length ≤ circBound) :
    ∑ i ∈ stayIdx, degIn G basePath.toFinset basePath[i.val] ≤
      (2 * stayIdx.card - 2) * (circBound - 1) := by
  have hBasePos : 0 < basePath.length := isSimplePath_length_pos hBase.1
  let p := basePath.length
  by_cases hPUnit : p = 1
  · have hDegZ : ∀ i ∈ stayIdx, degIn G basePath.toFinset basePath[i.val] = 0 := by
      intro i _
      have hLe := degIn_le_card_erase G basePath.toFinset basePath[i.val]
      rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr (List.getElem_mem i.isLt)),
        List.toFinset_card_of_nodup hBase.1.2.1] at hLe
      omega
    rw [Finset.sum_eq_zero hDegZ]; exact Nat.zero_le _
  · have hLenGePair : 2 ≤ p := by omega
    let iHead : Fin p := ⟨0, hBasePos⟩
    let iTail : Fin p := ⟨p - 1, by omega⟩
    have hiHeadNeTail : iHead ≠ iTail := fun h => by
      have := congrArg Fin.val h; dsimp only [iHead, iTail] at this; omega
    have hPairSub : ({iHead, iTail} : Finset (Fin p)) ⊆ stayIdx := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · exact hEndpointsStay.1
      · rw [Finset.mem_singleton.mp hxT]; exact hEndpointsStay.2
    let innerStay := stayIdx \ {iHead, iTail}
    have hInnerCard : innerStay.card + 2 = stayIdx.card := by
      have hC := Finset.card_sdiff_add_card_eq_card hPairSub
      rw [Finset.card_pair hiHeadNeTail] at hC; exact hC
    have hHeadDeg : degIn G basePath.toFinset basePath[0] ≤ circBound - 1 := by
      let rest := basePath.drop 1
      have hRestPath : PathInSubgraph G comp rest :=
        ⟨isSimplePath_drop hBase.1 (by omega), fun v hv => hBase.2 v (List.mem_of_mem_drop hv)⟩
      have hNotRest : basePath[0] ∉ rest := by
        intro hIn
        obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hIn
        rw [List.getElem_drop] at hEq
        have := (List.Nodup.getElem_inj_iff hBase.1.2.1).mp hEq
        omega
      have hSub : neighborsIn G basePath.toFinset basePath[0] ⊆ neighborsIn G rest.toFinset basePath[0] := by
        intro w hw
        rw [mem_neighborsIn] at hw ⊢
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw.1)
        have hkPos : 0 < k := by
          by_contra hLe; have hkZ : k = 0 := by omega
          subst hkZ; exact G.loopless.irrefl _ hw.2
        refine ⟨List.mem_toFinset.mpr ?_, hw.2⟩
        have hkDrop : k - 1 < rest.length := by simp [rest]; omega
        have hGet : rest[k - 1]'hkDrop = basePath[k]'hk := by
          simp only [rest, List.getElem_drop]; congr 1; omega
        rw [← hGet]; exact List.getElem_mem hkDrop
      exact le_trans (Finset.card_le_card hSub)
        (degIn_path_le_circBound_sub_unit hRestPath (hBase.2 _ (List.getElem_mem hBasePos)) hNotRest hCGe hCirc)
    have hTailDeg : degIn G basePath.toFinset (basePath[p - 1]'(by omega)) ≤ circBound - 1 := by
      let rest := basePath.take (p - 1)
      have hRestPath : PathInSubgraph G comp rest :=
        ⟨isSimplePath_take hBase.1 (by omega), fun v hv => hBase.2 v (List.mem_of_mem_take hv)⟩
      have hNotRest : basePath[p - 1]'(by omega) ∉ rest := by
        intro hIn
        obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hIn
        rw [List.getElem_take] at hEq
        have hkLt : k < p - 1 := by simp [rest] at hk; omega
        have := (List.Nodup.getElem_inj_iff hBase.1.2.1).mp hEq
        omega
      have hSub : neighborsIn G basePath.toFinset (basePath[p - 1]'(by omega)) ⊆
          neighborsIn G rest.toFinset (basePath[p - 1]'(by omega)) := by
        intro w hw
        rw [mem_neighborsIn] at hw ⊢
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw.1)
        have hkLt : k < p - 1 := by
          by_contra hGe; have hkE : k = p - 1 := by omega
          have hEq : basePath[k]'hk = basePath[p - 1]'(by omega) := by congr 1
          rw [hEq] at hw; exact G.loopless.irrefl _ hw.2
        refine ⟨List.mem_toFinset.mpr ?_, hw.2⟩
        have hkTake : k < rest.length := by simp [rest]; omega
        have hGet : rest[k]'hkTake = basePath[k]'hk := List.getElem_take
        rw [← hGet]; exact List.getElem_mem hkTake
      exact le_trans (Finset.card_le_card hSub)
        (degIn_path_le_circBound_sub_unit hRestPath (hBase.2 _ (List.getElem_mem (by omega))) hNotRest hCGe hCirc)
    have hInnerDeg : ∀ i ∈ innerStay, degIn G basePath.toFinset basePath[i.val] ≤ 2 * (circBound - 1) := by
      intro i hi
      have hiPos : 0 < i.val := by
        by_contra hLe; have hZ : i = iHead := Fin.ext (by dsimp only [iHead]; omega)
        exact (Finset.mem_sdiff.mp hi).2 (hZ ▸ Finset.mem_insert_self _ _)
      have hiLtEnd : i.val + 1 < p := by
        by_contra hGe; have hE : i = iTail := Fin.ext (by dsimp only [iTail]; omega)
        exact (Finset.mem_sdiff.mp hi).2 (hE ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      let leftP := basePath.take i.val
      let rightP := basePath.drop (i.val + 1)
      have hLeftPath : PathInSubgraph G comp leftP :=
        ⟨isSimplePath_take hBase.1 hiPos, fun v hv => hBase.2 v (List.mem_of_mem_take hv)⟩
      have hRightPath : PathInSubgraph G comp rightP :=
        ⟨isSimplePath_drop hBase.1 hiLtEnd, fun v hv => hBase.2 v (List.mem_of_mem_drop hv)⟩
      have hNotL : basePath[i.val] ∉ leftP := by
        intro hIn; obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hIn
        rw [List.getElem_take] at hEq
        have hkLt : k < i.val := by simp [leftP] at hk; omega
        have := (List.Nodup.getElem_inj_iff hBase.1.2.1).mp hEq; omega
      have hNotR : basePath[i.val] ∉ rightP := by
        intro hIn; obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hIn
        rw [List.getElem_drop] at hEq
        have := (List.Nodup.getElem_inj_iff hBase.1.2.1).mp hEq; omega
      have hSub : neighborsIn G basePath.toFinset basePath[i.val] ⊆
          neighborsIn G leftP.toFinset basePath[i.val] ∪ neighborsIn G rightP.toFinset basePath[i.val] := by
        intro w hw
        rw [mem_neighborsIn] at hw
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw.1)
        have hkNe : k ≠ i.val := fun h => G.loopless.irrefl basePath[i.val] (by simpa [h] using hw.2)
        by_cases hkLt : k < i.val
        · refine Finset.mem_union_left _ (mem_neighborsIn.mpr ⟨List.mem_toFinset.mpr ?_, hw.2⟩)
          have hkL : k < leftP.length := by simp [leftP]; omega
          have hGet : leftP[k]'hkL = basePath[k]'hk := List.getElem_take
          rw [← hGet]; exact List.getElem_mem hkL
        · refine Finset.mem_union_right _ (mem_neighborsIn.mpr ⟨List.mem_toFinset.mpr ?_, hw.2⟩)
          have hkR : k - (i.val + 1) < rightP.length := by simp [rightP]; omega
          have hGet : rightP[k - (i.val + 1)]'hkR = basePath[k]'hk := by
            simp only [rightP, List.getElem_drop]; congr 1; omega
          rw [← hGet]; exact List.getElem_mem hkR
      have hLe := le_trans (Finset.card_le_card hSub) (Finset.card_union_le _ _)
      have hL := degIn_path_le_circBound_sub_unit hLeftPath (hBase.2 _ (List.getElem_mem i.isLt)) hNotL hCGe hCirc
      have hR := degIn_path_le_circBound_sub_unit hRightPath (hBase.2 _ (List.getElem_mem i.isLt)) hNotR hCGe hCirc
      unfold degIn at hLe hL hR ⊢; omega
    have hU : stayIdx = {iHead, iTail} ∪ innerStay := (Finset.union_sdiff_of_subset hPairSub).symm
    have hSplitB : ∑ i ∈ stayIdx, degIn G basePath.toFinset basePath[i.val] =
        degIn G basePath.toFinset basePath[0] +
        degIn G basePath.toFinset (basePath[p - 1]'(by omega)) +
        ∑ i ∈ innerStay, degIn G basePath.toFinset basePath[i.val] := by
      conv_lhs => rw [hU]
      rw [Finset.sum_union Finset.disjoint_sdiff, Finset.sum_pair hiHeadNeTail]
    rw [hSplitB]
    have hSumIn := Finset.sum_le_sum hInnerDeg
    rw [Finset.sum_const, smul_eq_mul] at hSumIn
    have hEqMul : (2 * stayIdx.card - 2) * (circBound - 1) =
        2 * (circBound - 1) + innerStay.card * (2 * (circBound - 1)) := by
      have hEqA : 2 * stayIdx.card - 2 = 2 + 2 * innerStay.card := by omega
      rw [hEqA]; ring
    omega

/-- Helper estimate (c) of Ma–Ning–Zhao Lemma `lem:31`: per-branch degree + attachment sum bound. -/
private lemma dfs_estimate_branch {G : SimpleGraph V} [DecidableRel G.Adj]
    {comp : Finset V} {basePath : List V}
    (hBase : PathInSubgraph G comp basePath)
    (hMax : basePath.length = maxPathVertices G comp)
    (T : DfsTree G comp (basePath[0]'(isSimplePath_length_pos hBase.1)))
    (hTDep : ∀ (k : Fin basePath.length), T.depth (basePath[k.val]'k.isLt) = k.val)
    (hBaseClosed : ∀ {v : V} {k : Fin basePath.length}, v ∈ comp → T.IsAnc v (basePath[k.val]'k.isLt) →
      ∃ j : Fin basePath.length, j.val ≤ k.val ∧ v = (basePath[j.val]'j.isLt))
    (hEndNoOut : ∀ w ∈ comp, w ∉ basePath →
      ¬ G.Adj (basePath[0]'(isSimplePath_length_pos hBase.1)) w ∧
      ¬ G.Adj (basePath[basePath.length - 1]'(by have := isSimplePath_length_pos hBase.1; omega)) w)
    (hDepthLe : ∀ v ∈ comp, T.depth v ≤ basePath.length - 1)
    {stayIdx : Finset (Fin basePath.length)} {uJ : V} {ell : Fin basePath.length}
    (huJComp : uJ ∈ comp) (huJNotBase : uJ ∉ basePath)
    (huJLeaf : ∀ y ∈ comp, T.IsAnc uJ y → y = uJ)
    (hEllNotStay : ell ∉ stayIdx)
    (hEllAnc : T.IsAnc (basePath[ell.val]'ell.isLt) uJ)
    (hEllIff : ∀ k : Fin basePath.length, T.IsAnc (basePath[k.val]'k.isLt) uJ ↔ k.val ≤ ell.val) :
    let qHatSet := (T.treePath (basePath[ell.val]'ell.isLt) uJ).tail.toFinset
    (degIn G comp uJ + ∑ i ∈ stayIdx, degIn G qHatSet (basePath[i.val]'i.isLt) ≤ basePath.length - 2) ∧
    (∀ circBound : ℕ, 2 ≤ circBound →
      (∀ c : List V, IsSimpleCycle G c → (∀ v ∈ c, v ∈ comp) → c.length ≤ circBound) →
      degIn G comp uJ + ∑ i ∈ stayIdx, degIn G qHatSet (basePath[i.val]'i.isLt) ≤ 2 * circBound - 2) := by
  classical
  intro qHatSet
  have hBasePos : 0 < basePath.length := isSimplePath_length_pos hBase.1
  let p := basePath.length
  let root := basePath[0]'hBasePos
  let qHatList := (T.treePath (basePath[ell.val]'ell.isLt) uJ).tail
  have hQHatAvoidBase : ∀ {z : V}, z ∈ qHatSet → z ∉ basePath := by
    intro z hz hzBase
    obtain ⟨hAZ, hZL, hNeA⟩ := (T.mem_treePath_tail_iff huJComp hEllAnc).mp (List.mem_toFinset.mp hz)
    obtain ⟨k, hk, hEqZ⟩ := List.getElem_of_mem hzBase
    have hkLe : k ≤ ell.val := (hEllIff ⟨k, hk⟩).mp (hEqZ ▸ hZL)
    have hDepLe : T.depth (basePath[ell.val]'ell.isLt) ≤ T.depth z := hAZ.1
    rw [hTDep ell, ← hEqZ, hTDep ⟨k, hk⟩] at hDepLe
    dsimp only at hDepLe
    have hEqK : k = ell.val := by omega
    exact hNeA (by rw [← hEqZ]; congr 1)
  have hStayHitLt : ∀ i ∈ stayIdx, 0 < degIn G qHatSet (basePath[i.val]'i.isLt) → i.val < ell.val := by
    intro i hi hPosD
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hPosD
    rw [mem_neighborsIn] at hz
    obtain ⟨hAZ, hZU, _⟩ := (T.mem_treePath_tail_iff huJComp hEllAnc).mp (List.mem_toFinset.mp hz.1)
    have hzComp : z ∈ comp := (T.treePath_spec huJComp hEllAnc).1.2 z
      (List.mem_of_mem_tail (List.mem_toFinset.mp hz.1))
    have hzNotBase : z ∉ basePath := hQHatAvoidBase hz.1
    have hIAncZ : T.IsAnc (basePath[i.val]'i.isLt) z := by
      rcases T.comparable_of_adj (basePath[i.val]'i.isLt) (hBase.2 _ (List.getElem_mem i.isLt)) z hzComp hz.2 with hIZ | hZI
      · exact hIZ
      · exfalso
        obtain ⟨k, _, hEqZ⟩ := hBaseClosed hzComp hZI
        exact hzNotBase (hEqZ ▸ List.getElem_mem k.isLt)
    have hILe : i.val ≤ ell.val := (hEllIff i).mp (T.isAnc_trans hIAncZ hZU)
    have hINeEll : i ≠ ell := fun h => hEllNotStay (h ▸ hi)
    have : i.val ≠ ell.val := fun h => hINeEll (Fin.ext h)
    omega
  have huJNbrOnTree : ∀ w ∈ comp, G.Adj uJ w → T.IsAnc w uJ ∧ w ≠ uJ := by
    intro w hwComp hAdj
    have hNe : w ≠ uJ := (G.ne_of_adj hAdj).symm
    rcases T.comparable_of_adj uJ huJComp w hwComp hAdj with hUW | hWU
    · exact absurd (huJLeaf w hwComp hUW) hNe
    · exact ⟨hWU, hNe⟩
  have hLeafCirc : ∀ circBound : ℕ, 2 ≤ circBound →
      (∀ c : List V, IsSimpleCycle G c → (∀ v ∈ c, v ∈ comp) → c.length ≤ circBound) →
      degIn G comp uJ ≤ circBound - 1 := by
    intro circBound hCGe hCirc
    have hSpec := T.treePath_spec huJComp (T.isAnc_root huJComp)
    let stem := (T.treePath root uJ).dropLast
    have hTreeLen : (T.treePath root uJ).length = T.depth uJ + 1 := by
      rw [T.treePath_length]; dsimp only [root]; rw [T.depth_root]; omega
    have hTreePos : 0 < (T.treePath root uJ).length := by omega
    have hStemLen : stem.length = T.depth uJ := by
      dsimp only [stem]; rw [List.length_dropLast, hTreeLen]; omega
    have hStemPath : PathInSubgraph G comp stem := by
      have hDepPos : 0 < T.depth uJ := T.depth_pos uJ huJComp (fun h => huJNotBase (h ▸ List.getElem_mem hBasePos))
      have hSub : stem = (T.treePath root uJ).take (T.depth uJ) := by
        dsimp only [stem]; rw [List.dropLast_eq_take, hTreeLen]; simp
      rw [hSub]
      exact ⟨isSimplePath_take hSpec.1.1 hDepPos, fun v hv => hSpec.1.2 v (List.mem_of_mem_take hv)⟩
    have huJNotStem : uJ ∉ stem := by
      intro hIn
      obtain ⟨idx, hIdx, hEq⟩ := List.getElem_of_mem hIn
      have hGet : stem[idx]'hIdx = (T.treePath root uJ)[idx]'(by omega) := by
        dsimp only [stem]; exact List.getElem_dropLast hIdx
      have hEnd : (T.treePath root uJ)[(T.treePath root uJ).length - 1]'(by omega) = uJ :=
        isSimplePath_end_getElem ⟨hSpec.1.1, hSpec.2.1, hSpec.2.2⟩ hTreePos
      have hIdxEq := (List.Nodup.getElem_inj_iff hSpec.1.1.2.1).mp ((hGet.symm.trans hEq).trans hEnd.symm)
      omega
    have hNbrSubStem : neighborsIn G comp uJ ⊆ neighborsIn G stem.toFinset uJ := by
      intro w hw
      rw [mem_neighborsIn] at hw ⊢
      refine ⟨List.mem_toFinset.mpr ?_, hw.2⟩
      obtain ⟨hWU, hWNe⟩ := huJNbrOnTree w hw.1 hw.2
      have hInTree : w ∈ T.treePath root uJ :=
        (T.mem_treePath_iff huJComp (T.isAnc_root huJComp)).mpr ⟨T.isAnc_root hw.1, hWU⟩
      obtain ⟨idx, hIdx, hEq⟩ := List.getElem_of_mem hInTree
      have hIdxLt : idx < stem.length := by
        have hNeEnd : idx ≠ (T.treePath root uJ).length - 1 := by
          intro hE
          have hEnd := isSimplePath_end_getElem ⟨hSpec.1.1, hSpec.2.1, hSpec.2.2⟩ hTreePos
          exact hWNe (hEq.symm.trans (by simpa [hE] using hEnd))
        omega
      have hGet : stem[idx]'hIdxLt = (T.treePath root uJ)[idx]'hIdx := by
        dsimp only [stem]; exact List.getElem_dropLast hIdxLt
      rw [← hEq, ← hGet]
      exact List.getElem_mem hIdxLt
    exact le_trans (Finset.card_le_card hNbrSubStem)
      (degIn_path_le_circBound_sub_unit hStemPath huJComp huJNotStem hCGe hCirc)
  let hitIdx : Finset (Fin p) :=
    Finset.univ.filter (fun k => k.val < ell.val ∧ 0 < degIn G qHatSet (basePath[k.val]'k.isLt))
  have hStaySumLeHit :
      ∑ i ∈ stayIdx, degIn G qHatSet (basePath[i.val]'i.isLt) ≤
        ∑ k ∈ hitIdx, degIn G qHatSet (basePath[k.val]'k.isLt) := by
    have hEqPos : ∑ i ∈ stayIdx, degIn G qHatSet (basePath[i.val]'i.isLt) =
        ∑ i ∈ stayIdx.filter (fun k => 0 < degIn G qHatSet (basePath[k.val]'k.isLt)),
          degIn G qHatSet (basePath[i.val]'i.isLt) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hiNot
      rw [Finset.mem_filter] at hiNot
      push Not at hiNot
      have := hiNot hi; omega
    rw [hEqPos]
    apply Finset.sum_le_sum_of_subset
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, hStayHitLt i hi.1 hi.2, hi.2⟩
  by_cases hHitEmpty : hitIdx = ∅
  · have hStayNil : ∑ i ∈ stayIdx, degIn G qHatSet (basePath[i.val]'i.isLt) = 0 := by
      rw [hHitEmpty, Finset.sum_empty] at hStaySumLeHit; omega
    rw [hStayNil, Nat.add_zero]
    refine ⟨?_, fun c hcGe hCirc => le_trans (hLeafCirc c hcGe hCirc) (by omega)⟩
    have hSubTree : neighborsIn G comp uJ ⊆ ((T.treePath root uJ).toFinset.erase uJ).erase root := by
      intro w hw
      rw [mem_neighborsIn] at hw
      obtain ⟨hWU, hWNe⟩ := huJNbrOnTree w hw.1 hw.2
      have hwNeRoot : w ≠ root := by
        intro h
        rw [h] at hw
        exact (hEndNoOut uJ huJComp huJNotBase).1 (SimpleGraph.Adj.symm hw.2)
      refine Finset.mem_erase.mpr ⟨hwNeRoot, Finset.mem_erase.mpr ⟨hWNe, List.mem_toFinset.mpr ?_⟩⟩
      exact (T.mem_treePath_iff huJComp (T.isAnc_root huJComp)).mpr ⟨T.isAnc_root hw.1, hWU⟩
    have hSpec := T.treePath_spec huJComp (T.isAnc_root huJComp)
    have hRootInTree : root ∈ (T.treePath root uJ).toFinset.erase uJ :=
      Finset.mem_erase.mpr ⟨fun h => huJNotBase (h ▸ List.getElem_mem hBasePos),
        List.mem_toFinset.mpr (isSimplePathBetween_mem_src ⟨hSpec.1.1, hSpec.2.1, hSpec.2.2⟩)⟩
    have huJInTree : uJ ∈ (T.treePath root uJ).toFinset :=
      List.mem_toFinset.mpr (isSimplePathBetween_mem_dst ⟨hSpec.1.1, hSpec.2.1, hSpec.2.2⟩)
    have hCardLe := Finset.card_le_card hSubTree
    rw [Finset.card_erase_of_mem hRootInTree, Finset.card_erase_of_mem huJInTree,
      List.toFinset_card_of_nodup hSpec.1.1.2.1, T.treePath_length, T.depth_root] at hCardLe
    have hDepLe := hDepthLe uJ huJComp
    exact le_trans hCardLe (by omega)
  · let ys : List (Fin p) := hitIdx.sort (· ≤ ·)
    have hYsNd : ys.Nodup := Finset.sort_nodup hitIdx (· ≤ ·)
    have hYsLen : ys.length = hitIdx.card := Finset.length_sort (· ≤ ·)
    have hYsPos : 0 < ys.length := by
      rw [hYsLen]; exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hHitEmpty)
    have hYsMem : ∀ k : Fin p, k ∈ ys ↔ k ∈ hitIdx := fun k => Finset.mem_sort (· ≤ ·)
    have hYsMono : ∀ (a b : ℕ) (ha : a < ys.length) (hb : b < ys.length), a < b →
        (ys[a]'ha).val < (ys[b]'hb).val := by
      intro a b ha hb hLt
      have hPw := Finset.pairwise_sort hitIdx (· ≤ ·)
      have hLe : ys[a]'ha ≤ ys[b]'hb := (List.pairwise_iff_getElem.mp hPw) a b ha hb hLt
      have hNe : ys[a]'ha ≠ ys[b]'hb := fun h =>
        Nat.ne_of_lt hLt ((List.Nodup.getElem_inj_iff hYsNd).mp h)
      exact lt_of_le_of_ne hLe (fun h => hNe (Fin.ext h))
    have hQSpec := T.treePath_spec huJComp hEllAnc
    have hQHatLen : qHatList.length = T.depth uJ - ell.val := by
      simp [qHatList, T.treePath_length, hTDep ell]
    have hEllDepLt : ell.val < T.depth uJ := by
      have := hEllAnc.1; rw [hTDep ell] at this
      have hNe : ell.val ≠ T.depth uJ := by
        intro hEq
        have hZ : T.depth uJ - T.depth (basePath[ell.val]'ell.isLt) = 0 := by rw [hTDep ell]; omega
        have hIt := hEllAnc.2
        rw [hZ, Function.iterate_zero_apply] at hIt
        exact huJNotBase (hIt ▸ List.getElem_mem ell.isLt)
      omega
    have hQHatPath : PathInSubgraph G comp qHatList := by
      have hDrop : qHatList = (T.treePath (basePath[ell.val]'ell.isLt) uJ).drop 1 := by
        simp [qHatList, List.drop_one]
      rw [hDrop]
      exact ⟨isSimplePath_drop hQSpec.1.1 (by rw [T.treePath_length, hTDep ell]; omega),
        fun v hv => hQSpec.1.2 v (List.mem_of_mem_drop hv)⟩
    have hReplaceBound : ∀ (lo hi : ℕ) (hLoHi : lo < hi) (hHiLt : hi < p) (det : List V),
        PathInSubgraph G comp det →
        det.head? = some (basePath[lo]'(by omega)) →
        det.getLast? = some (basePath[hi]'hHiLt) →
        (∀ (m : ℕ) (_ : 0 < m) (hM : m + 1 < det.length), det[m]'(by omega) ∉ basePath) →
        det.length - 1 ≤ hi - lo := by
      intro lo hi hLoHi hHiLt det hDetSub hDetH hDetE hDetInt
      have hDetLen : 2 ≤ det.length :=
        isSimplePathBetween_length_ge_pair ⟨hDetSub.1, hDetH, hDetE⟩
          (fun h => Nat.ne_of_lt hLoHi ((List.Nodup.getElem_inj_iff hBase.1.2.1).mp h))
      let pref := subpath basePath 0 lo
      let suff := subpath basePath hi (p - 1)
      have hPref := isSimplePathBetween_subpath hBase.1 (Nat.zero_le lo) (by omega)
      have hSuff := isSimplePathBetween_subpath hBase.1 (by omega : hi ≤ p - 1) (by omega)
      have hPrefLen : pref.length = lo + 1 := subpath_length (Nat.zero_le lo) (by omega)
      have hSuffLen : suff.length = p - 1 - hi + 1 := subpath_length (by omega : hi ≤ p - 1) (by omega)
      have hDetStart : det[0]'(by omega) = basePath[lo]'(by omega) :=
        isSimplePath_head_getElem ⟨hDetSub.1, hDetH, hDetE⟩ (by omega)
      have hDetStop : det[det.length - 1]'(by omega) = basePath[hi]'hHiLt :=
        isSimplePath_end_getElem ⟨hDetSub.1, hDetH, hDetE⟩ (by omega)
      have hMeetL : ∀ v, v ∈ pref → v ∈ det → v = basePath[lo]'(by omega) := by
        intro v hvP hvD
        obtain ⟨m, hm, hvm⟩ := List.getElem_of_mem hvD
        by_cases hmZ : m = 0
        · exact hvm.symm.trans (by simpa [hmZ] using hDetStart)
        · by_cases hmEnd : m = det.length - 1
          · exfalso
            have hvEqHi : v = basePath[hi]'hHiLt := hvm.symm.trans (by simpa [hmEnd] using hDetStop)
            obtain ⟨r, hr, hvr⟩ := List.getElem_of_mem hvP
            rw [subpath_getElem hr] at hvr
            have hIdxEq := (List.Nodup.getElem_inj_iff hBase.1.2.1).mp (hvr.trans hvEqHi)
            omega
          · exact absurd (hvm ▸ subpath_mem hvP) (hDetInt m (by omega) (by omega))
      have hPD := isSimplePathBetween_append_tail hPref ⟨hDetSub.1, hDetH, hDetE⟩ hMeetL
      have hMeetR : ∀ v, v ∈ pref ++ det.tail → v ∈ suff → v = basePath[hi]'hHiLt := by
        intro v hvPD hvS
        rcases List.mem_append.mp hvPD with hvP | hvDT
        · exfalso
          obtain ⟨rP, hrP, hvP'⟩ := List.getElem_of_mem hvP
          obtain ⟨rS, hrS, hvS'⟩ := List.getElem_of_mem hvS
          rw [subpath_getElem hrP] at hvP'; rw [subpath_getElem hrS] at hvS'
          have hIdxEq := (List.Nodup.getElem_inj_iff hBase.1.2.1).mp (hvP'.trans hvS'.symm)
          omega
        · obtain ⟨m, hm, hvm⟩ := List.getElem_of_mem (List.mem_of_mem_tail hvDT)
          by_cases hmZ : m = 0
          · exfalso
            have hvEqLo : v = basePath[lo]'(by omega) := hvm.symm.trans (by simpa [hmZ] using hDetStart)
            obtain ⟨rS, hrS, hvS'⟩ := List.getElem_of_mem hvS
            rw [subpath_getElem hrS] at hvS'
            have hIdxEq := (List.Nodup.getElem_inj_iff hBase.1.2.1).mp (hvS'.trans hvEqLo)
            omega
          · by_cases hmEnd : m = det.length - 1
            · exact hvm.symm.trans (by simpa [hmEnd] using hDetStop)
            · exact absurd (hvm ▸ subpath_mem hvS) (hDetInt m (by omega) (by omega))
      have hAll := isSimplePathBetween_append_tail hPD hSuff hMeetR
      have hAllSub : PathInSubgraph G comp ((pref ++ det.tail) ++ suff.tail) := by
        refine ⟨hAll.1, fun v hv => ?_⟩
        rcases List.mem_append.mp hv with hvL | hvR
        · rcases List.mem_append.mp hvL with hvP | hvD
          · exact hBase.2 v (subpath_mem hvP)
          · exact hDetSub.2 v (List.mem_of_mem_tail hvD)
        · exact hBase.2 v (subpath_mem (List.mem_of_mem_tail hvR))
      have hLe := path_length_le_maxPathVertices hAllSub
      simp only [List.length_append, List.length_tail, hPrefLen, hSuffLen] at hLe
      rw [← hMax] at hLe
      omega
    have hAdjGap : ∀ (s : ℕ) (hs : s + 1 < ys.length),
        degIn G qHatSet basePath[(ys[s]'(by omega)).val] +
          degIn G qHatSet basePath[(ys[s + 1]'hs).val] + 2 ≤
        2 * ((ys[s + 1]'hs).val - (ys[s]'(by omega)).val) := by
      intro s hs
      let yA := ys[s]'(by omega)
      let yB := ys[s + 1]'hs
      have hyALt : yA.val < yB.val := hYsMono s (s + 1) (by omega) hs (by omega)
      have hPosA : 0 < degIn G qHatSet (basePath[yA.val]'yA.isLt) :=
        (Finset.mem_filter.mp ((hYsMem yA).mp (List.getElem_mem (by omega)))).2.2
      have hPosB : 0 < degIn G qHatSet (basePath[yB.val]'yB.isLt) :=
        (Finset.mem_filter.mp ((hYsMem yB).mp (List.getElem_mem hs))).2.2
      let nA := neighborsIn G qHatSet (basePath[yA.val]'yA.isLt)
      let nB := neighborsIn G qHatSet (basePath[yB.val]'yB.isLt)
      have hSubA : nA ⊆ qHatList.toFinset := fun z hz => (mem_neighborsIn.mp hz).1
      have hSubB : nB ⊆ qHatList.toFinset := fun z hz => (mem_neighborsIn.mp hz).1
      obtain ⟨zA, hzA, zB, hzB, seg, hSeg, hSegSub, hSegDist⟩ :=
        exists_long_subpath_between_sets hQHatPath.1 hSubA hSubB
          (Finset.card_pos.mp hPosA) (Finset.card_pos.mp hPosB)
      have hSegNotBase : ∀ v ∈ seg, v ∉ basePath := fun v hv =>
        hQHatAvoidBase (List.mem_toFinset.mpr (hSegSub v hv))
      have hCons := isSimplePathBetween_cons hSeg (mem_neighborsIn.mp hzA).2
        (fun h => hSegNotBase _ h (List.getElem_mem yA.isLt))
      have hDet := isSimplePathBetween_append_tail hCons
        (isSimplePathBetween_pair (SimpleGraph.Adj.symm (mem_neighborsIn.mp hzB).2)) (by
          intro v hvL hvR
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hvR
          rcases hvR with rfl | rfl
          · rfl
          · rcases List.mem_cons.mp hvL with hEq | hInS
            · exact absurd ((List.Nodup.getElem_inj_iff hBase.1.2.1).mp hEq.symm) (Nat.ne_of_lt hyALt)
            · exact absurd (List.getElem_mem yB.isLt) (hSegNotBase _ hInS))
      have hSegPos := isSimplePath_length_pos hSeg.1
      have hDetBound := hReplaceBound yA.val yB.val hyALt yB.isLt
        (((basePath[yA.val]'yA.isLt) :: seg) ++ [zB, (basePath[yB.val]'yB.isLt)].tail)
        ⟨hDet.1, fun v hv => by
          rcases List.mem_append.mp hv with hvL | hvR
          · rcases List.mem_cons.mp hvL with rfl | hvS
            · exact hBase.2 _ (List.getElem_mem yA.isLt)
            · exact hQHatPath.2 v (hSegSub v hvS)
          · rw [List.mem_singleton.mp hvR]; exact hBase.2 _ (List.getElem_mem yB.isLt)⟩
        hDet.2.1 hDet.2.2 (by
          intro m hmLo hmHi
          simp only [List.tail_cons, List.length_append, List.length_cons, List.length_nil] at hmHi
          rw [List.getElem_append_left (by simp; omega)]
          cases m with
          | zero => omega
          | succ k => simp only [List.getElem_cons_succ]; exact hSegNotBase _ (List.getElem_mem _))
      simp only [List.tail_cons, List.length_append, List.length_cons, List.length_nil] at hDetBound
      change nA.card + nB.card + 2 ≤ 2 * (yB.val - yA.val)
      omega
    have hDeepNbr : ∀ y ∈ hitIdx, ∃ zHi ∈ qHatSet,
        G.Adj (basePath[y.val]'y.isLt) zHi ∧
        ell.val + degIn G qHatSet (basePath[y.val]'y.isLt) ≤ T.depth zHi := by
      intro y hy
      have hPosD := (Finset.mem_filter.mp hy).2.2
      let nbrs := neighborsIn G qHatSet (basePath[y.val]'y.isLt)
      obtain ⟨zHi, hzHiMem, hzHiMax⟩ := Finset.exists_max_image nbrs T.depth (Finset.card_pos.mp hPosD)
      have hInjDep : Set.InjOn T.depth nbrs := by
        intro a ha b hb hEqD
        have haQ := (T.mem_treePath_tail_iff huJComp hEllAnc).mp (List.mem_toFinset.mp (mem_neighborsIn.mp ha).1)
        have hbQ := (T.mem_treePath_tail_iff huJComp hEllAnc).mp (List.mem_toFinset.mp (mem_neighborsIn.mp hb).1)
        have hEq := (T.isAnc_of_depth_le huJComp haQ.2.1 hbQ.2.1 (le_of_eq hEqD)).2
        rw [hEqD, Nat.sub_self, Function.iterate_zero_apply] at hEq
        exact hEq.symm
      have hSubIcc : nbrs.image T.depth ⊆ Finset.Icc (ell.val + 1) (T.depth zHi) := by
        intro d hd
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hd
        have hzQ := (T.mem_treePath_tail_iff huJComp hEllAnc).mp (List.mem_toFinset.mp (mem_neighborsIn.mp hz).1)
        have hDepGt : ell.val < T.depth z := by
          have := hzQ.1.1; rw [hTDep ell] at this
          have hNe : ell.val ≠ T.depth z := by
            intro hEq
            have hZ : T.depth z - T.depth (basePath[ell.val]'ell.isLt) = 0 := by rw [hTDep ell]; omega
            have hIt := hzQ.1.2
            rw [hZ, Function.iterate_zero_apply] at hIt
            exact hzQ.2.2 hIt
          omega
        exact Finset.mem_Icc.mpr ⟨by omega, hzHiMax z hz⟩
      have hCardLe := Finset.card_le_card hSubIcc
      rw [Finset.card_image_of_injOn hInjDep, Nat.card_Icc] at hCardLe
      have hzHiIn : T.depth zHi ∈ Finset.Icc (ell.val + 1) (T.depth zHi) :=
        hSubIcc (Finset.mem_image_of_mem _ hzHiMem)
      have hzHiGe : ell.val + 1 ≤ T.depth zHi := (Finset.mem_Icc.mp hzHiIn).1
      exact ⟨zHi, (mem_neighborsIn.mp hzHiMem).1, (mem_neighborsIn.mp hzHiMem).2, by
        change ell.val + nbrs.card ≤ T.depth zHi; omega⟩
    have hShallowNbr : ∀ y ∈ hitIdx, ∃ zLo ∈ qHatSet,
        G.Adj (basePath[y.val]'y.isLt) zLo ∧
        T.depth zLo + degIn G qHatSet (basePath[y.val]'y.isLt) ≤ T.depth uJ + 1 := by
      intro y hy
      have hPosD := (Finset.mem_filter.mp hy).2.2
      let nbrs := neighborsIn G qHatSet (basePath[y.val]'y.isLt)
      obtain ⟨zLo, hzLoMem, hzLoMin⟩ := Finset.exists_min_image nbrs T.depth (Finset.card_pos.mp hPosD)
      have hInjDep : Set.InjOn T.depth nbrs := by
        intro a ha b hb hEqD
        have haQ := (T.mem_treePath_tail_iff huJComp hEllAnc).mp (List.mem_toFinset.mp (mem_neighborsIn.mp ha).1)
        have hbQ := (T.mem_treePath_tail_iff huJComp hEllAnc).mp (List.mem_toFinset.mp (mem_neighborsIn.mp hb).1)
        have hEq := (T.isAnc_of_depth_le huJComp haQ.2.1 hbQ.2.1 (le_of_eq hEqD)).2
        rw [hEqD, Nat.sub_self, Function.iterate_zero_apply] at hEq
        exact hEq.symm
      have hSubIcc : nbrs.image T.depth ⊆ Finset.Icc (T.depth zLo) (T.depth uJ) := by
        intro d hd
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hd
        have hzQ := (T.mem_treePath_tail_iff huJComp hEllAnc).mp (List.mem_toFinset.mp (mem_neighborsIn.mp hz).1)
        exact Finset.mem_Icc.mpr ⟨hzLoMin z hz, hzQ.2.1.1⟩
      have hCardLe := Finset.card_le_card hSubIcc
      rw [Finset.card_image_of_injOn hInjDep, Nat.card_Icc] at hCardLe
      have hzLoLe : T.depth zLo ≤ T.depth uJ :=
        (Finset.mem_Icc.mp (hSubIcc (Finset.mem_image_of_mem _ hzLoMem))).2
      exact ⟨zLo, (mem_neighborsIn.mp hzLoMem).1, (mem_neighborsIn.mp hzLoMem).2, by
        change T.depth zLo + nbrs.card ≤ T.depth uJ + 1; omega⟩
    let yInit := ys[0]'hYsPos
    let yEnd := ys[ys.length - 1]'(by omega)
    have hyInitMem : yInit ∈ hitIdx := (hYsMem yInit).mp (List.getElem_mem hYsPos)
    have hyEndMem : yEnd ∈ hitIdx := (hYsMem yEnd).mp (List.getElem_mem (by omega))
    have hTailGap : degIn G qHatSet (basePath[yEnd.val]'yEnd.isLt) + 1 ≤ ell.val - yEnd.val := by
      obtain ⟨zHi, hzHiQ, hAdjHi, hDepHi⟩ := hDeepNbr yEnd hyEndMem
      obtain ⟨hEllZ, hZU, _⟩ := (T.mem_treePath_tail_iff huJComp hEllAnc).mp (List.mem_toFinset.mp hzHiQ)
      have hzHiComp : zHi ∈ comp := (T.treePath_spec huJComp hEllAnc).1.2 zHi
        (List.mem_of_mem_tail (List.mem_toFinset.mp hzHiQ))
      obtain ⟨hSegP, hSegH, hSegE⟩ := T.treePathUp_spec hzHiComp hEllZ
      have hSegIntNotBase : ∀ v ∈ T.treePathUp (basePath[ell.val]'ell.isLt) zHi, v ≠ (basePath[ell.val]'ell.isLt) → v ∉ basePath := by
        intro v hv hvNe
        have hvTail : v ∈ qHatSet := List.mem_toFinset.mpr
          ((T.mem_treePath_tail_iff huJComp hEllAnc).mpr <| by
            obtain ⟨hA, hB⟩ := (T.mem_treePath_iff hzHiComp hEllZ).mp (List.mem_reverse.mpr hv)
            exact ⟨hA, T.isAnc_trans hB hZU, hvNe⟩)
        exact hQHatAvoidBase hvTail
      have hyEndLt : yEnd.val < ell.val := (Finset.mem_filter.mp hyEndMem).2.1
      have hyEndNotSeg : (basePath[yEnd.val]'yEnd.isLt) ∉ T.treePathUp (basePath[ell.val]'ell.isLt) zHi := by
        intro hIn
        have hNe : (basePath[yEnd.val]'yEnd.isLt) ≠ (basePath[ell.val]'ell.isLt) := fun h =>
          Nat.ne_of_lt hyEndLt ((List.Nodup.getElem_inj_iff hBase.1.2.1).mp h)
        exact hSegIntNotBase _ hIn hNe (List.getElem_mem yEnd.isLt)
      have hDet := isSimplePathBetween_cons ⟨hSegP.1, hSegH, hSegE⟩ hAdjHi hyEndNotSeg
      have hBound := hReplaceBound yEnd.val ell.val hyEndLt ell.isLt
        ((basePath[yEnd.val]'yEnd.isLt) :: T.treePathUp (basePath[ell.val]'ell.isLt) zHi)
        ⟨hDet.1, fun v hv => by
          rcases List.mem_cons.mp hv with rfl | hvS
          · exact hBase.2 _ (List.getElem_mem yEnd.isLt)
          · exact hSegP.2 v hvS⟩
        hDet.2.1 hDet.2.2 (by
          intro m hmLo hmHi
          cases m with
          | zero => omega
          | succ k =>
            simp only [List.getElem_cons_succ]
            have hkLt : k < (T.treePathUp (basePath[ell.val]'ell.isLt) zHi).length := by simp at hmHi; omega
            have hNe : (T.treePathUp (basePath[ell.val]'ell.isLt) zHi)[k]'hkLt ≠ (basePath[ell.val]'ell.isLt) := by
              intro hEq
              have hEnd := isSimplePath_end_getElem ⟨hSegP.1, hSegH, hSegE⟩ (by omega)
              have hIdxEq := (List.Nodup.getElem_inj_iff hSegP.1.2.1).mp (hEq.trans hEnd.symm)
              simp at hmHi; omega
            exact hSegIntNotBase _ (List.getElem_mem hkLt) hNe)
      simp only [List.length_cons, T.treePathUp_length, hTDep ell] at hBound
      omega
    let prefSet : Finset V := (subpath basePath 0 ell.val).toFinset
    have hDegPrefLe : degIn G prefSet uJ ≤ ys.length + 1 := by
      have hSub : neighborsIn G prefSet uJ ⊆
          insert (basePath[ell.val]'ell.isLt) (hitIdx.image (fun k => basePath[k.val]'k.isLt)) := by
        intro w hw
        rw [mem_neighborsIn] at hw
        obtain ⟨m, hm, hEqW⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw.1)
        rw [subpath_getElem hm] at hEqW
        have hSubLen : (subpath basePath 0 ell.val).length = ell.val + 1 :=
          subpath_length (Nat.zero_le _) ell.isLt
        have hmLe : m ≤ ell.val := by omega
        by_cases hmEq : m = ell.val
        · exact Finset.mem_insert.mpr (Or.inl (hEqW.symm.trans (by simp [hmEq])))
        · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨m, by omega⟩, ?_, by simpa using hEqW⟩)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_le_of_ne hmLe hmEq, Finset.card_pos.mpr ⟨uJ, ?_⟩⟩
          exact mem_neighborsIn.mpr ⟨List.mem_toFinset.mpr
            ((T.mem_treePath_tail_iff huJComp hEllAnc).mpr
              ⟨hEllAnc, T.isAnc_refl _, fun h => huJNotBase (h ▸ List.getElem_mem ell.isLt)⟩),
            SimpleGraph.Adj.symm (by simpa [← hEqW] using hw.2)⟩
      have hLe := Finset.card_le_card hSub
      have hIns := Finset.card_insert_le (basePath[ell.val]'ell.isLt)
        (hitIdx.image (fun k => basePath[k.val]'k.isLt))
      have hImg := Finset.card_image_le (s := hitIdx) (f := fun k : Fin p => basePath[k.val]'k.isLt)
      rw [← hYsLen] at hImg
      unfold degIn; omega
    let degAt : ℕ → ℕ := fun idx =>
      if h : idx < ys.length then degIn G qHatSet (basePath[(ys[idx]'h).val]'(ys[idx]'h).isLt) else 0
    have hTel : ∀ (m : ℕ) (hm : m < ys.length),
        2 * (∑ idx ∈ Finset.range (m + 1), degAt idx) + 2 * (m + 1) ≤
        degIn G qHatSet (basePath[yInit.val]'yInit.isLt) +
          degIn G qHatSet (basePath[(ys[m]'hm).val]'(ys[m]'hm).isLt) +
          2 * ((ys[m]'hm).val - yInit.val) + 2 := by
      intro m
      induction m with
      | zero =>
        intro _
        simp [degAt, yInit, hYsPos]; omega
      | succ r ihM =>
        intro hr
        have hIH := ihM (by omega)
        have hGap := hAdjGap r hr
        have hLtA : yInit.val ≤ (ys[r]'(by omega)).val := by
          by_cases hrZ : r = 0
          · simp [yInit, hrZ]
          · exact le_of_lt (hYsMono 0 r hYsPos (by omega) (by omega))
        have hLtB : (ys[r]'(by omega)).val < (ys[r + 1]'hr).val :=
          hYsMono r (r + 1) (by omega) hr (by omega)
        rw [Finset.sum_range_succ]
        have hDegSucc : degAt (r + 1) = degIn G qHatSet (basePath[(ys[r + 1]'hr).val]'(ys[r + 1]'hr).isLt) := by
          simp [degAt, hr]
        rw [hDegSucc]
        omega
    have hHitEqRange : ∑ k ∈ hitIdx, degIn G qHatSet (basePath[k.val]'k.isLt) =
        ∑ idx ∈ Finset.range ys.length, degAt idx := by
      symm
      refine Finset.sum_bij (fun idx hIdx => ys[idx]'(Finset.mem_range.mp hIdx)) ?_ ?_ ?_ ?_
      · intro idx hIdx
        exact (hYsMem _).mp (List.getElem_mem (Finset.mem_range.mp hIdx))
      · intro iA hiA iB hiB hEq
        exact (List.Nodup.getElem_inj_iff hYsNd).mp hEq
      · intro k hk
        obtain ⟨idx, hIdx, rfl⟩ := List.getElem_of_mem ((hYsMem k).mpr hk)
        exact ⟨idx, Finset.mem_range.mpr hIdx, rfl⟩
      · intro idx hIdx
        have hLt : idx < ys.length := Finset.mem_range.mp hIdx
        simp [degAt, hLt]
    have hKeySum :
        ∑ k ∈ hitIdx, degIn G qHatSet (basePath[k.val]'k.isLt) + degIn G prefSet uJ ≤
          degIn G qHatSet (basePath[yInit.val]'yInit.isLt) + (ell.val - yInit.val) := by
      have hTelEnd := hTel (ys.length - 1) (by omega)
      have hSubEq : ys.length - 1 + 1 = ys.length := by omega
      rw [hSubEq, ← hHitEqRange] at hTelEnd
      have hyInitPos : 1 ≤ degIn G qHatSet (basePath[yInit.val]'yInit.isLt) :=
        (Finset.mem_filter.mp hyInitMem).2.2
      have hyEndPos : 1 ≤ degIn G qHatSet (basePath[yEnd.val]'yEnd.isLt) :=
        (Finset.mem_filter.mp hyEndMem).2.2
      have hyInitLeEnd : yInit.val ≤ yEnd.val := by
        by_cases hLenEq : ys.length = 1
        · simp [yInit, yEnd, hLenEq]
        · exact le_of_lt (hYsMono 0 (ys.length - 1) hYsPos (by omega) (by omega))
      have hyEndLtEll : yEnd.val < ell.val := (Finset.mem_filter.mp hyEndMem).2.1
      change 2 * (∑ k ∈ hitIdx, degIn G qHatSet (basePath[k.val]'k.isLt)) + 2 * ys.length ≤
        degIn G qHatSet (basePath[yInit.val]'yInit.isLt) +
          degIn G qHatSet (basePath[yEnd.val]'yEnd.isLt) +
          2 * (yEnd.val - yInit.val) + 2 at hTelEnd
      omega
    refine ⟨?_, ?_⟩
    · obtain ⟨zLo, hzLoQ, hAdjLo, hDepLo⟩ := hShallowNbr yInit hyInitMem
      obtain ⟨hEllZ, hZU, _⟩ := (T.mem_treePath_tail_iff huJComp hEllAnc).mp (List.mem_toFinset.mp hzLoQ)
      obtain ⟨hTailP, hTailH, hTailE⟩ := T.treePathUp_spec huJComp hZU
      have hTailNotBase : ∀ v ∈ T.treePathUp zLo uJ, v ∉ basePath := by
        intro v hv
        have hvTail : v ∈ qHatSet := List.mem_toFinset.mpr
          ((T.mem_treePath_tail_iff huJComp hEllAnc).mpr <| by
            obtain ⟨hZA, hAU⟩ := (T.mem_treePath_iff huJComp hZU).mp (List.mem_reverse.mpr hv)
            have hEllV : T.IsAnc (basePath[ell.val]'ell.isLt) v := T.isAnc_trans hEllZ hZA
            have hNeEll : v ≠ (basePath[ell.val]'ell.isLt) := by
              intro hEq
              have hDepV : T.depth v = ell.val := hEq ▸ hTDep ell
              have hDepZ := hEllZ.1; rw [hTDep ell] at hDepZ
              have hDepLe := hZA.1
              have hEqD : T.depth zLo = ell.val := by omega
              have hZ : T.depth zLo - T.depth (basePath[ell.val]'ell.isLt) = 0 := by rw [hTDep ell]; omega
              have hIt := hEllZ.2
              rw [hZ, Function.iterate_zero_apply] at hIt
              exact hQHatAvoidBase hzLoQ (hIt ▸ List.getElem_mem ell.isLt)
            exact ⟨hEllV, hAU, hNeEll⟩)
        exact hQHatAvoidBase hvTail
      let suff := subpath basePath yInit.val (p - 1)
      have hSuff := isSimplePathBetween_subpath hBase.1 (by omega : yInit.val ≤ p - 1) (by omega)
      have hSuffLen : suff.length = p - 1 - yInit.val + 1 := subpath_length (by omega) (by omega)
      have hApp := isSimplePathBetween_append_tail ⟨hTailP.1, hTailH, hTailE⟩
        (isSimplePathBetween_cons hSuff (SimpleGraph.Adj.symm hAdjLo) (fun h => hTailNotBase zLo
          (isSimplePathBetween_mem_dst ⟨hTailP.1, hTailH, hTailE⟩) (subpath_mem h))) (by
          intro v hvL hvR
          rcases List.mem_cons.mp hvR with rfl | hvS
          · rfl
          · exact absurd (subpath_mem hvS) (hTailNotBase v hvL))
      have hAltSub : PathInSubgraph G comp (T.treePathUp zLo uJ ++ (zLo :: suff).tail) := by
        refine ⟨hApp.1, fun v hv => ?_⟩
        rcases List.mem_append.mp hv with hvL | hvR
        · exact hTailP.2 v hvL
        · exact hBase.2 v (subpath_mem hvR)
      have hMaxLe := path_length_le_maxPathVertices hAltSub
      simp only [List.length_append, List.tail_cons, T.treePathUp_length, hSuffLen] at hMaxLe
      have hInitBound : degIn G qHatSet (basePath[yInit.val]'yInit.isLt) ≤ yInit.val := by omega
      have hSplitNbrs : degIn G comp uJ ≤ degIn G prefSet uJ + (T.depth uJ - ell.val - 1) := by
        have hSubU : neighborsIn G comp uJ ⊆
            neighborsIn G prefSet uJ ∪ (qHatSet.erase uJ) := by
          intro w hw
          rw [mem_neighborsIn] at hw
          obtain ⟨hWU, hWNe⟩ := huJNbrOnTree w hw.1 hw.2
          by_cases hDepLe : T.depth w ≤ ell.val
          · refine Finset.mem_union_left _ ?_
            have hWAncEll : T.IsAnc w (basePath[ell.val]'ell.isLt) :=
              T.isAnc_of_depth_le huJComp hWU hEllAnc (by rw [hTDep ell]; exact hDepLe)
            obtain ⟨k, hkLe, rfl⟩ := hBaseClosed hw.1 hWAncEll
            refine mem_neighborsIn.mpr ⟨List.mem_toFinset.mpr ?_, hw.2⟩
            have hSubLen : (subpath basePath 0 ell.val).length = ell.val + 1 :=
              subpath_length (Nat.zero_le _) ell.isLt
            have hGet : (subpath basePath 0 ell.val)[k.val]'(by omega) = (basePath[k.val]'k.isLt) := by
              simpa using subpath_getElem (path := basePath) (lo := 0) (hi := ell.val) (idx := k.val) (by omega)
            rw [← hGet]
            exact List.getElem_mem (by omega)
          · refine Finset.mem_union_right _ ?_
            have hEllW : T.IsAnc (basePath[ell.val]'ell.isLt) w :=
              T.isAnc_of_depth_le huJComp hEllAnc hWU (by rw [hTDep ell]; omega)
            have hwNeEll : w ≠ (basePath[ell.val]'ell.isLt) := fun h => by
              have := h ▸ hTDep ell; omega
            exact Finset.mem_erase.mpr ⟨hWNe, List.mem_toFinset.mpr
              ((T.mem_treePath_tail_iff huJComp hEllAnc).mpr ⟨hEllW, hWU, hwNeEll⟩)⟩
        have huJInQ : uJ ∈ qHatSet := List.mem_toFinset.mpr
          ((T.mem_treePath_tail_iff huJComp hEllAnc).mpr
            ⟨hEllAnc, T.isAnc_refl _, fun h => huJNotBase (h ▸ List.getElem_mem ell.isLt)⟩)
        have hQCard : qHatSet.card = T.depth uJ - ell.val := by
          dsimp only [qHatSet]
          rw [List.toFinset_card_of_nodup hQHatPath.1.2.1, hQHatLen]
        have hLe := Finset.card_le_card hSubU
        have hUn := Finset.card_union_le (neighborsIn G prefSet uJ) (qHatSet.erase uJ)
        rw [Finset.card_erase_of_mem huJInQ, hQCard] at hUn
        unfold degIn; omega
      have hDepLe := hDepthLe uJ huJComp
      have hyInitLtEll : yInit.val < ell.val := (Finset.mem_filter.mp hyInitMem).2.1
      omega
    · intro circBound hCGe hCirc
      obtain ⟨zHi, hzHiQ, hAdjHi, hDepHi⟩ := hDeepNbr yInit hyInitMem
      obtain ⟨hEllZ, hZU, _⟩ := (T.mem_treePath_tail_iff huJComp hEllAnc).mp (List.mem_toFinset.mp hzHiQ)
      have hzHiComp : zHi ∈ comp := (T.treePath_spec huJComp hEllAnc).1.2 zHi
        (List.mem_of_mem_tail (List.mem_toFinset.mp hzHiQ))
      obtain ⟨hUpP, hUpH, hUpE⟩ := T.treePathUp_spec hzHiComp hEllZ
      have hyInitLtEll : yInit.val < ell.val := (Finset.mem_filter.mp hyInitMem).2.1
      let backSeg := (subpath basePath yInit.val ell.val).reverse
      have hBackP := isSimplePathBetween_reverse
        (isSimplePathBetween_subpath hBase.1 (le_of_lt hyInitLtEll) ell.isLt)
      have hBackLen : backSeg.length = ell.val - yInit.val + 1 := by
        dsimp only [backSeg]; rw [List.length_reverse]
        exact subpath_length (le_of_lt hyInitLtEll) ell.isLt
      have hUpIntNotBase : ∀ v ∈ T.treePathUp (basePath[ell.val]'ell.isLt) zHi, v ≠ (basePath[ell.val]'ell.isLt) → v ∉ basePath := by
        intro v hv hvNe
        have hvTail : v ∈ qHatSet := List.mem_toFinset.mpr
          ((T.mem_treePath_tail_iff huJComp hEllAnc).mpr <| by
            obtain ⟨hA, hB⟩ := (T.mem_treePath_iff hzHiComp hEllZ).mp (List.mem_reverse.mpr hv)
            exact ⟨hA, T.isAnc_trans hB hZU, hvNe⟩)
        exact hQHatAvoidBase hvTail
      have hCycPath := isSimplePathBetween_append_tail ⟨hUpP.1, hUpH, hUpE⟩ hBackP (by
        intro v hvL hvR
        by_contra hNeEll
        exact hUpIntNotBase v hvL hNeEll (subpath_mem (List.mem_reverse.mp hvR)))
      have hCycLen : (T.treePathUp (basePath[ell.val]'ell.isLt) zHi ++ backSeg.tail).length =
          (T.depth zHi - ell.val) + 1 + (ell.val - yInit.val) := by
        simp only [List.length_append, List.length_tail, T.treePathUp_length, hTDep ell, hBackLen]
        omega
      have hDepPos : 1 ≤ T.depth zHi - ell.val := by
        have := (Finset.mem_filter.mp hyInitMem).2.2; omega
      have hCycle : IsSimpleCycle G (T.treePathUp (basePath[ell.val]'ell.isLt) zHi ++ backSeg.tail) :=
        isSimpleCycle_of_path_adj hCycPath (by omega) hAdjHi
      have hCycleSub : ∀ v ∈ T.treePathUp (basePath[ell.val]'ell.isLt) zHi ++ backSeg.tail, v ∈ comp := by
        intro v hv
        rcases List.mem_append.mp hv with hvL | hvR
        · exact hUpP.2 v hvL
        · exact hBase.2 v (subpath_mem (List.mem_reverse.mp (List.mem_of_mem_tail hvR)))
      have hCycLe := hCirc _ hCycle hCycleSub
      have hLeafLe := hLeafCirc circBound hCGe hCirc
      omega

/-- **Ma–Ning–Zhao Lemma `lem:31` (combined non-Hamiltonian and circumference degree bounds)**:
given a longest path `basePath` of length `p` in a connected induced subgraph `comp`, there exist
an injective map `linkEnd : Fin p → V` and pairwise vertex-disjoint simple paths `linkPath i` in
`comp` from `linkEnd i` to `basePath[i]` meeting `basePath` only at `basePath[i]`, satisfying:
1. If `p < comp.card` (`basePath` is not Hamiltonian), then
   `∑ i, degIn G comp (linkEnd i) ≤ p * (p - 2)`.
2. For any `circBound ≥ 2` bounding every simple cycle length in `comp`,
   `∑ i, degIn G comp (linkEnd i) ≤ (2 * circBound - 2) * (p - 1)`. -/
theorem exists_linked_set_degree_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    {comp : Finset V} {basePath : List V}
    (hConn : IsConnectedSubgraph G comp)
    (hBase : PathInSubgraph G comp basePath)
    (hMax : basePath.length = maxPathVertices G comp) :
    ∃ (linkEnd : Fin basePath.length → V) (linkPath : Fin basePath.length → List V),
      Function.Injective linkEnd ∧
      (∀ i : Fin basePath.length,
        PathInSubgraph G comp (linkPath i) ∧
        (linkPath i).head? = some (linkEnd i) ∧
        (linkPath i).getLast? = some (basePath[i.val]'i.isLt) ∧
        ∀ v ∈ linkPath i, v ∈ basePath → v = (basePath[i.val]'i.isLt)) ∧
      (∀ i j : Fin basePath.length, i ≠ j → ∀ v ∈ linkPath i, v ∉ linkPath j) ∧
      (basePath.length < comp.card →
        ∑ i : Fin basePath.length, degIn G comp (linkEnd i) ≤
          basePath.length * (basePath.length - 2)) ∧
      (∀ circBound : ℕ, 2 ≤ circBound →
        (∀ c : List V, IsSimpleCycle G c → (∀ v ∈ c, v ∈ comp) → c.length ≤ circBound) →
        ∑ i : Fin basePath.length, degIn G comp (linkEnd i) ≤
          (2 * circBound - 2) * (basePath.length - 1)) := by
  classical
  have hBasePos : 0 < basePath.length := isSimplePath_length_pos hBase.1
  let p := basePath.length
  let root := basePath[0]'hBasePos
  obtain ⟨T, hTDep, hTPar⟩ := exists_dfsTree_extending_path hConn hBase
  -- Basic properties of `basePath` inside `T`
  have hBaseAncOfLe : ∀ (a b : Fin p), a.val ≤ b.val →
      T.IsAnc (basePath[a.val]'a.isLt) (basePath[b.val]'b.isLt) := by
    intro a b hLe
    have hIter : ∀ (d : ℕ) (k : ℕ) (hk : k < p), d ≤ k →
        T.parent^[d] (basePath[k]'hk) = basePath[k - d]'(by omega) := by
      intro d
      induction d with
      | zero => intro k hk _; simp
      | succ m ihD =>
        intro k hk hLeD
        rw [Function.iterate_succ_apply]
        have hLink : T.parent (basePath[k]'hk) = basePath[k - 1]'(by omega) := by
          have hEq : k - 1 + 1 = k := by omega
          simpa only [hEq] using hTPar (k - 1) (by omega)
        rw [hLink, ihD (k - 1) (by omega) (by omega)]
        congr 1; omega
    refine ⟨by rw [hTDep a, hTDep b]; exact hLe, ?_⟩
    rw [hTDep a, hTDep b, hIter (b.val - a.val) b.val b.isLt (by omega)]
    congr 1; omega
  have hBaseClosed : ∀ {v : V} {k : Fin p}, v ∈ comp → T.IsAnc v (basePath[k.val]'k.isLt) →
      ∃ j : Fin p, j.val ≤ k.val ∧ v = (basePath[j.val]'j.isLt) := by
    intro v k _ hAnc
    have hLe : T.depth v ≤ k.val := by rw [← hTDep k]; exact hAnc.1
    have hBack := hBaseAncOfLe ⟨T.depth v, by omega⟩ k hLe
    have hD : T.depth (basePath[T.depth v]'(by omega)) = T.depth v := hTDep ⟨T.depth v, by omega⟩
    have hH : T.parent^[T.depth (basePath[k.val]'k.isLt) - T.depth v] (basePath[k.val]'k.isLt) = basePath[T.depth v]'(by omega) := by
      have hBackEq := hBack.2; rwa [hD] at hBackEq
    exact ⟨⟨T.depth v, by omega⟩, hLe, hAnc.2.symm.trans hH⟩
  -- Endpoints `basePath[0]` and `basePath[p - 1]` have NO neighbors outside `basePath`!
  have hEndNoOut : ∀ w ∈ comp, w ∉ basePath →
      ¬ G.Adj basePath[0] w ∧ ¬ G.Adj (basePath[p - 1]'(by omega)) w := by
    intro w hwComp hwNot
    refine ⟨fun hAdj => ?_, fun hAdj => ?_⟩
    · have hBaseHead : basePath.head? = some basePath[0] := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hBasePos]
      have hExt : PathInSubgraph G comp (w :: basePath) :=
        ⟨isSimplePath_cons hBase.1 hBaseHead (SimpleGraph.Adj.symm hAdj) hwNot, fun v hv => by
          rcases List.mem_cons.mp hv with rfl | hvB
          · exact hwComp
          · exact hBase.2 v hvB⟩
      have hLe := path_length_le_maxPathVertices hExt
      simp [hMax] at hLe
    · have hRevHead : basePath.reverse.head? = some (basePath[p - 1]'(by omega)) := by
        rw [List.head?_reverse, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      have hExt : PathInSubgraph G comp (w :: basePath.reverse) :=
        ⟨isSimplePath_cons (isSimplePath_reverse hBase.1) hRevHead (SimpleGraph.Adj.symm hAdj)
            (fun h => hwNot (List.mem_reverse.mp h)), fun v hv => by
          rcases List.mem_cons.mp hv with rfl | hvB
          · exact hwComp
          · exact hBase.2 v (List.mem_reverse.mp hvB)⟩
      have hLe := path_length_le_maxPathVertices hExt
      simp [hMax] at hLe
  -- Every vertex `x ∈ comp \ basePath` has a unique deepest `basePath` ancestor `baseAnchor x : Fin p`
  -- whose child along the path to `x` lies outside `basePath`!
  have hBaseAnchorEx : ∀ x ∈ comp, x ∉ basePath →
      ∃ idx : Fin p, ∃ ch ∈ comp, ch ∉ basePath ∧ T.parent ch = (basePath[idx.val]'idx.isLt) ∧
        T.IsAnc ch x ∧
        ∀ k : Fin p, T.IsAnc (basePath[k.val]'k.isLt) x ↔ k.val ≤ idx.val := by
    intro x hxComp hxNot
    let ancIdxs := (Finset.univ : Finset (Fin p)).filter (fun k => T.IsAnc (basePath[k.val]'k.isLt) x)
    have hRootIn : (⟨0, hBasePos⟩ : Fin p) ∈ ancIdxs :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.isAnc_root hxComp⟩
    let idx := ancIdxs.max' ⟨⟨0, hBasePos⟩, hRootIn⟩
    have hIdxMem : idx ∈ ancIdxs := Finset.max'_mem ancIdxs ⟨⟨0, hBasePos⟩, hRootIn⟩
    have hIdxAnc : T.IsAnc (basePath[idx.val]'idx.isLt) x := (Finset.mem_filter.mp hIdxMem).2
    have hDepLt : T.depth (basePath[idx.val]'idx.isLt) < T.depth x := by
      have hLe := hIdxAnc.1
      have hNe : T.depth (basePath[idx.val]'idx.isLt) ≠ T.depth x := by
        intro hEq
        have hSub : T.depth x - T.depth (basePath[idx.val]'idx.isLt) = 0 := by omega
        have hXEq := hIdxAnc.2
        rw [hSub, Function.iterate_zero_apply] at hXEq
        exact hxNot (hXEq ▸ List.getElem_mem idx.isLt)
      omega
    let ascDist := T.depth x - T.depth (basePath[idx.val]'idx.isLt) - 1
    let ch := T.parent^[ascDist] x
    have hAscDef : ascDist = T.depth x - T.depth (basePath[idx.val]'idx.isLt) - 1 := rfl
    obtain ⟨hChComp, hChDep⟩ := T.iterate_parent_spec ascDist hxComp (by omega)
    have hChPar : T.parent ch = (basePath[idx.val]'idx.isLt) := by
      dsimp only [ch]
      rw [← Function.iterate_succ_apply' T.parent ascDist x, Nat.succ_eq_add_one]
      have hEqS : ascDist + 1 = T.depth x - T.depth (basePath[idx.val]'idx.isLt) := by omega
      rw [hEqS]
      exact hIdxAnc.2
    have hChDep' : T.depth ch = T.depth x - ascDist := hChDep
    have hChDepEq : T.depth ch = T.depth (basePath[idx.val]'idx.isLt) + 1 := by omega
    have hChAncX : T.IsAnc ch x := by
      refine ⟨by omega, ?_⟩
      have hEqS : T.depth x - T.depth ch = ascDist := by omega
      rw [hEqS]
    have hChNotBase : ch ∉ basePath := by
      intro hIn
      obtain ⟨j, hj, hEqJ⟩ := List.getElem_of_mem hIn
      have hjAnc : T.IsAnc basePath[j] x := hEqJ ▸ hChAncX
      have hjLe : j ≤ idx.val := Finset.le_max' ancIdxs ⟨j, hj⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjAnc⟩)
      have hjDep : T.depth ch = j := by rw [← hEqJ]; exact hTDep ⟨j, hj⟩
      have hIdxDep := hTDep idx
      omega
    refine ⟨idx, ch, hChComp, hChNotBase, hChPar, hChAncX, fun k => ?_⟩
    constructor
    · intro hkAnc
      exact Finset.le_max' ancIdxs k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkAnc⟩)
    · intro hkLe
      exact T.isAnc_trans (hBaseAncOfLe k idx hkLe) hIdxAnc
  -- Every vertex `v ∈ comp` satisfies `T.depth v ≤ p - 1` (since `T.treePath root v` is a path in `comp`!)
  have hDepthLe : ∀ v ∈ comp, T.depth v ≤ p - 1 := by
    intro v hv
    have hSpec := T.treePath_spec hv (T.isAnc_root hv)
    have hLe := path_length_le_maxPathVertices hSpec.1
    rw [T.treePath_length, T.depth_root] at hLe
    omega
  -- **Branch set (R1):** `branchIdx` = `{i : Fin p | ∃ ch ∈ comp, ch ∉ basePath ∧ T.parent ch = basePath[i]}`
  let branchIdx : Finset (Fin p) :=
    Finset.univ.filter (fun i => ∃ ch ∈ comp, ch ∉ basePath ∧ T.parent ch = (basePath[i.val]'i.isLt))
  have hBranchEx : ∀ i : Fin p, i ∈ branchIdx →
      ∃ ch ∈ comp, ∃ leaf ∈ comp,
        ch ∉ basePath ∧ T.parent ch = (basePath[i.val]'i.isLt) ∧
        T.IsAnc ch leaf ∧ (∀ y ∈ comp, T.IsAnc leaf y → y = leaf) ∧ leaf ∉ basePath := by
    intro i hi
    obtain ⟨ch, hChComp, hChNot, hChPar⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨leaf, hLeafComp, hChAncL, hLeafMax⟩ := T.exists_leaf_descendant hChComp
    have hLeafNot : leaf ∉ basePath := by
      intro hIn
      obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hIn
      obtain ⟨j, _, hChEq⟩ := hBaseClosed (k := ⟨k, hk⟩) hChComp (hEq ▸ hChAncL)
      exact hChNot (hChEq ▸ List.getElem_mem j.isLt)
    exact ⟨ch, hChComp, leaf, hLeafComp, hChNot, hChPar, hChAncL, hLeafMax, hLeafNot⟩
  choose childOf hChildComp leafOf hLeafComp hChildNot hChildPar hChildAnc hLeafMax hLeafNot using hBranchEx
  have hChildLeafSpec : ∀ (i : Fin p) (hi : i ∈ branchIdx),
      childOf i hi ∈ comp ∧ leafOf i hi ∈ comp ∧
      childOf i hi ∉ basePath ∧ T.parent (childOf i hi) = (basePath[i.val]'i.isLt) ∧
      T.IsAnc (childOf i hi) (leafOf i hi) ∧
      (∀ y ∈ comp, T.IsAnc (leafOf i hi) y → y = leafOf i hi) ∧
      leafOf i hi ∉ basePath :=
    fun i hi => ⟨hChildComp i hi, hLeafComp i hi, hChildNot i hi, hChildPar i hi,
      hChildAnc i hi, hLeafMax i hi, hLeafNot i hi⟩
  -- Distinct `branchIdx` children are incomparable, hence their leaves are incomparable!
  have hBranchIncomp : ∀ (i j : Fin p) (hi : i ∈ branchIdx) (hj : j ∈ branchIdx),
      i ≠ j → ¬ T.Comparable (childOf i hi) (childOf j hj) := by
    intro i j hi hj hNe hCompIJ
    have hSi := hChildLeafSpec i hi
    have hSj := hChildLeafSpec j hj
    have hDepI : T.depth (childOf i hi) = i.val + 1 := by
      have hNeR : childOf i hi ≠ root := fun h => hSi.2.2.1 (h ▸ List.getElem_mem hBasePos)
      rw [T.depth_succ _ hSi.1 hNeR, hSi.2.2.2.1, hTDep i]
    have hDepJ : T.depth (childOf j hj) = j.val + 1 := by
      have hNeR : childOf j hj ≠ root := fun h => hSj.2.2.1 (h ▸ List.getElem_mem hBasePos)
      rw [T.depth_succ _ hSj.1 hNeR, hSj.2.2.2.1, hTDep j]
    rcases hCompIJ with hIJ | hJI
    · have hLt : i.val < j.val := by
        have := hIJ.1
        have : i.val ≠ j.val := fun h => hNe (Fin.ext h)
        omega
      have hParAnc : T.IsAnc (childOf i hi) (basePath[j.val]'j.isLt) := by
        have hSub : T.depth (childOf j hj) - T.depth (childOf i hi) =
            (T.depth (basePath[j.val]'j.isLt) - T.depth (childOf i hi)) + 1 := by rw [hTDep j]; omega
        refine ⟨by rw [hTDep j]; omega, ?_⟩
        have hIt := hIJ.2
        rw [hSub, Function.iterate_succ_apply, hSj.2.2.2.1] at hIt
        exact hIt
      obtain ⟨k, _, hEq⟩ := hBaseClosed hSi.1 hParAnc
      exact hSi.2.2.1 (hEq ▸ List.getElem_mem k.isLt)
    · have hLt : j.val < i.val := by
        have := hJI.1
        have : i.val ≠ j.val := fun h => hNe (Fin.ext h)
        omega
      have hParAnc : T.IsAnc (childOf j hj) (basePath[i.val]'i.isLt) := by
        have hSub : T.depth (childOf i hi) - T.depth (childOf j hj) =
            (T.depth (basePath[i.val]'i.isLt) - T.depth (childOf j hj)) + 1 := by rw [hTDep i]; omega
        refine ⟨by rw [hTDep i]; omega, ?_⟩
        have hIt := hJI.2
        rw [hSub, Function.iterate_succ_apply, hSi.2.2.2.1] at hIt
        exact hIt
      obtain ⟨k, _, hEq⟩ := hBaseClosed hSj.1 hParAnc
      exact hSj.2.2.1 (hEq ▸ List.getElem_mem k.isLt)
  let leafSetA : Finset V := branchIdx.attach.image (fun x => leafOf x.val x.property)
  have hLeafAIncomp : ∀ a ∈ leafSetA, ∀ b ∈ leafSetA, a ≠ b → ¬ T.Comparable a b := by
    intro a ha b hb hNe
    obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp hb
    have hNeIJ : i ≠ j := fun h => hNe (by subst h; rfl)
    have hIncompC := hBranchIncomp i j hi hj hNeIJ
    have hSi := hChildLeafSpec i hi
    have hSj := hChildLeafSpec j hj
    have hIncompA : ¬ T.Comparable (leafOf i hi) (childOf j hj) :=
      T.incomparable_of_anc hSi.2.1 hSi.2.2.2.2.1 hIncompC
    have hIncompB : ¬ T.Comparable (leafOf j hj) (leafOf i hi) :=
      T.incomparable_of_anc hSj.2.1 hSj.2.2.2.2.1 (fun h => hIncompA h.symm)
    exact fun h => hIncompB h.symm
  -- **Match set (R2):** choose a valid pairing `(matchIdx, witness)` maximizing
  -- `matchIdx.card * (comp.card * p + 1) + ∑ i ∈ matchIdx, T.depth (witness i)`!
  -- Represent a valid pairing as a `Finset (Fin p × V)` (its graph!).
  let validPairs : Finset (Finset (Fin p × V)) :=
    ((Finset.univ : Finset (Fin p)) ×ˢ comp).powerset.filter (fun pairs =>
      (∀ e ∈ pairs, e.1 ∉ branchIdx ∧ e.2 ∉ basePath ∧ e.2 ∉ leafSetA ∧
        G.Adj basePath[e.1.val] e.2) ∧
      (∀ eA ∈ pairs, ∀ eB ∈ pairs, eA.1 = eB.1 → eA = eB) ∧
      (∀ eA ∈ pairs, ∀ eB ∈ pairs, eA.2 = eB.2 → eA = eB) ∧
      (∀ a ∈ leafSetA ∪ pairs.image Prod.snd, ∀ b ∈ leafSetA ∪ pairs.image Prod.snd,
        a ≠ b → ¬ T.Comparable a b))
  have hEmptyValid : (∅ : Finset (Fin p × V)) ∈ validPairs := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.empty_subset _, by simp, by simp, by simp, ?_⟩
    simpa using hLeafAIncomp
  let pairScore : Finset (Fin p × V) → ℕ :=
    fun pairs => pairs.card * (comp.card * p + 1) + ∑ e ∈ pairs, T.depth e.2
  obtain ⟨bestPairs, hBestMem, hBestMax⟩ :=
    Finset.exists_max_image validPairs pairScore ⟨∅, hEmptyValid⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hBestMem
  obtain ⟨hBestSub, hBestEdge, hBestFunc, hBestInj, hBestIncomp⟩ := hBestMem
  let matchIdx : Finset (Fin p) := bestPairs.image Prod.fst
  have hDisjBranchMatch : Disjoint branchIdx matchIdx := by
    rw [Finset.disjoint_right]
    intro i hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    exact (hBestEdge e he).1
  have hMatchEx : ∀ i : Fin p, i ∈ matchIdx →
      ∃ w ∈ comp, (i, w) ∈ bestPairs ∧
        ∃ u ∈ comp, T.IsAnc w u ∧ (∀ y ∈ comp, T.IsAnc u y → y = u) ∧ u ∉ basePath := by
    intro i hi
    obtain ⟨⟨i', w⟩, hMem, hEq⟩ := Finset.mem_image.mp hi
    dsimp only at hEq
    subst hEq
    have hwComp : w ∈ comp := (Finset.mem_product.mp (hBestSub hMem)).2
    have hwNotBase : w ∉ basePath := (hBestEdge (i', w) hMem).2.1
    obtain ⟨u, huComp, hwAncU, huLeaf⟩ := T.exists_leaf_descendant hwComp
    have huNotBase : u ∉ basePath := by
      intro hIn
      obtain ⟨k, hk, hEqU⟩ := List.getElem_of_mem hIn
      obtain ⟨j, _, hwEq⟩ := hBaseClosed (k := ⟨k, hk⟩) hwComp (hEqU ▸ hwAncU)
      exact hwNotBase (hwEq ▸ List.getElem_mem j.isLt)
    exact ⟨w, hwComp, hMem, u, huComp, hwAncU, huLeaf, huNotBase⟩
  choose witOf hWitComp hWitMem leafMatchOf hLMComp hWitAnc hLMLeaf hLMNot using hMatchEx
  have hMatchSpec : ∀ (i : Fin p) (hi : i ∈ matchIdx),
      witOf i hi ∈ comp ∧ (i, witOf i hi) ∈ bestPairs ∧
      leafMatchOf i hi ∈ comp ∧ T.IsAnc (witOf i hi) (leafMatchOf i hi) ∧
      (∀ y ∈ comp, T.IsAnc (leafMatchOf i hi) y → y = leafMatchOf i hi) ∧
      leafMatchOf i hi ∉ basePath :=
    fun i hi => ⟨hWitComp i hi, hWitMem i hi, hLMComp i hi, hWitAnc i hi, hLMLeaf i hi, hLMNot i hi⟩
  -- Define `stayIdx` (I_3) = `univ \ (branchIdx ∪ matchIdx)`
  let stayIdx : Finset (Fin p) := Finset.univ \ (branchIdx ∪ matchIdx)
  -- Define `linkEnd : Fin p → V`
  let linkEnd : Fin p → V := fun i =>
    if hi : i ∈ branchIdx then leafOf i hi
    else if hm : i ∈ matchIdx then leafMatchOf i hm
    else (basePath[i.val]'i.isLt)
  -- Define `linkPath : Fin p → List V` (Proposition `prop:32`)
  let linkPath : Fin p → List V := fun i =>
    if hi : i ∈ branchIdx then (T.treePath (basePath[i.val]'i.isLt) (leafOf i hi)).reverse
    else if hm : i ∈ matchIdx then
      (T.treePath (witOf i hm) (leafMatchOf i hm)).reverse ++ [(basePath[i.val]'i.isLt)]
    else [(basePath[i.val]'i.isLt)]
  -- Helper: for `i ∈ branchIdx`, `T.IsAnc basePath[i] (leafOf i hi)` and the non-`basePath` part of `linkPath i`
  -- is `(T.treePath (childOf i hi) (leafOf i hi)).reverse`!
  have hLinkEndComp : ∀ i : Fin p, linkEnd i ∈ comp := by
    intro i
    dsimp only [linkEnd]
    split_ifs with hi hm
    · exact (hChildLeafSpec i hi).2.1
    · exact (hMatchSpec i hm).2.2.1
    · exact hBase.2 _ (List.getElem_mem i.isLt)
  -- Helper: for `i ∈ branchIdx ∪ matchIdx`, every vertex `v ∈ linkPath i` with `v ≠ basePath[i]` is a
  -- descendant of `childOf i hi` (if `i ∈ branchIdx`) or `witOf i hm` (if `i ∈ matchIdx`), and `∉ basePath`!
  have hLinkPathSpec : ∀ i : Fin p,
      PathInSubgraph G comp (linkPath i) ∧
      (linkPath i).head? = some (linkEnd i) ∧
      (linkPath i).getLast? = some (basePath[i.val]'i.isLt) ∧
      ∀ v ∈ linkPath i, v ∈ basePath → v = (basePath[i.val]'i.isLt) := by
    intro i
    dsimp only [linkPath, linkEnd]
    split_ifs with hi hm
    · have hS := hChildLeafSpec i hi
      have hChNeRoot : childOf i hi ≠ root := fun h => hS.2.2.1 (h ▸ List.getElem_mem hBasePos)
      have hBaseAncCh : T.IsAnc (basePath[i.val]'i.isLt) (childOf i hi) :=
        hS.2.2.2.1 ▸ T.isAnc_parent hS.1 hChNeRoot
      have hBaseAncL : T.IsAnc (basePath[i.val]'i.isLt) (leafOf i hi) :=
        T.isAnc_trans hBaseAncCh hS.2.2.2.2.1
      obtain ⟨hTP, hTPH, hTPE⟩ := T.treePath_spec hS.2.1 hBaseAncL
      have hRev := isSimplePathBetween_reverse ⟨hTP.1, hTPH, hTPE⟩
      refine ⟨⟨hRev.1, fun v hv => hTP.2 v (List.mem_reverse.mp hv)⟩, hRev.2.1, hRev.2.2, ?_⟩
      intro v hv hvBase
      obtain ⟨hAncA, hAncB⟩ := (T.mem_treePath_iff hS.2.1 hBaseAncL).mp (List.mem_reverse.mp hv)
      obtain ⟨k, hk, hEqV⟩ := List.getElem_of_mem hvBase
      -- Either `v = basePath[i]` or `T.depth basePath[i] < T.depth v`, in which case `childOf i hi`
      -- is an ancestor of `v` (since both are ancestors of `leafOf i hi` and `depth ch = depth basePath[i] + 1 ≤ depth v`)!
      by_cases hEq : v = (basePath[i.val]'i.isLt)
      · exact hEq
      · exfalso
        have hDepCh : T.depth (childOf i hi) = T.depth (basePath[i.val]'i.isLt) + 1 := by
          rw [T.depth_succ _ hS.1 hChNeRoot, hS.2.2.2.1]
        have hDepLt : T.depth (basePath[i.val]'i.isLt) < T.depth v := by
          have := hAncA.1
          have hNeDep : T.depth (basePath[i.val]'i.isLt) ≠ T.depth v := by
            intro hD
            have hZ : T.depth v - T.depth (basePath[i.val]'i.isLt) = 0 := by omega
            have hIt := hAncA.2
            rw [hZ, Function.iterate_zero_apply] at hIt
            exact hEq hIt
          omega
        have hChAncV : T.IsAnc (childOf i hi) v :=
          T.isAnc_of_depth_le hS.2.1 hS.2.2.2.2.1 hAncB (by omega)
        obtain ⟨j, _, hChEq⟩ := hBaseClosed (k := ⟨k, hk⟩) hS.1 (hEqV ▸ hChAncV)
        exact hS.2.2.1 (hChEq ▸ List.getElem_mem j.isLt)
    · have hS := hMatchSpec i hm
      have hEdge := hBestEdge (i, witOf i hm) hS.2.1
      obtain ⟨hTP, hTPH, hTPE⟩ := T.treePath_spec hS.2.2.1 hS.2.2.2.1
      have hRev := isSimplePathBetween_reverse ⟨hTP.1, hTPH, hTPE⟩
      have hAvoidBase : ∀ v ∈ (T.treePath (witOf i hm) (leafMatchOf i hm)).reverse, v ∉ basePath := by
        intro v hv hvBase
        obtain ⟨hWAncV, _⟩ := (T.mem_treePath_iff hS.2.2.1 hS.2.2.2.1).mp (List.mem_reverse.mp hv)
        obtain ⟨k, hk, hEqV⟩ := List.getElem_of_mem hvBase
        obtain ⟨j, _, hwEq⟩ := hBaseClosed (k := ⟨k, hk⟩) hS.1 (hEqV ▸ hWAncV)
        exact hEdge.2.1 (hwEq ▸ List.getElem_mem j.isLt)
      have hApp := isSimplePathBetween_append_tail hRev
        (isSimplePathBetween_pair (SimpleGraph.Adj.symm hEdge.2.2.2)) (by
          intro v hvL hvR
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hvR
          rcases hvR with rfl | rfl
          · rfl
          · exact absurd (List.getElem_mem i.isLt) (hAvoidBase _ hvL))
      refine ⟨⟨hApp.1, fun v hv => ?_⟩, hApp.2.1, hApp.2.2, ?_⟩
      · rcases List.mem_append.mp hv with hvL | hvR
        · exact hTP.2 v (List.mem_reverse.mp hvL)
        · rw [List.mem_singleton.mp hvR]; exact hBase.2 _ (List.getElem_mem i.isLt)
      · intro v hv hvBase
        rcases List.mem_append.mp hv with hvL | hvR
        · exact absurd hvBase (hAvoidBase v hvL)
        · exact List.mem_singleton.mp hvR
    · refine ⟨⟨isSimplePath_singleton G _, fun v hv => by
        rw [List.mem_singleton.mp hv]; exact hBase.2 _ (List.getElem_mem i.isLt)⟩, rfl, rfl,
        fun v hv _ => List.mem_singleton.mp hv⟩
  -- Pairwise disjointness of `linkPath i` (and injectivity of `linkEnd`)!
  have hLinkDisj : ∀ i j : Fin p, i ≠ j → ∀ v ∈ linkPath i, v ∉ linkPath j := by
    intro i j hNe v hvI hvJ
    -- If `v ∈ basePath`, then `v = basePath[i]` and `v = basePath[j]`, contradicting `i ≠ j`!
    by_cases hvBase : v ∈ basePath
    · have hEqI := (hLinkPathSpec i).2.2.2 v hvI hvBase
      have hEqJ := (hLinkPathSpec j).2.2.2 v hvJ hvBase
      exact hNe (Fin.ext ((List.Nodup.getElem_inj_iff hBase.1.2.1).mp (hEqI.symm.trans hEqJ)))
    · -- Otherwise `v ∉ basePath`, so BOTH `i, j ∈ branchIdx ∪ matchIdx`, and we extract incomparable
      -- ancestors of `v`!
      have hvComp : v ∈ comp := (hLinkPathSpec i).1.2 v hvI
      have hTag : ∀ (k : Fin p), v ∈ linkPath k →
          (∃ hk : k ∈ branchIdx, T.IsAnc (childOf k hk) v ∧ T.IsAnc v (leafOf k hk)) ∨
          (∃ hk : k ∈ matchIdx, T.IsAnc (witOf k hk) v) := by
        intro k hvK
        dsimp only [linkPath] at hvK
        split_ifs at hvK with hk hm
        · have hS := hChildLeafSpec k hk
          have hChNeRoot : childOf k hk ≠ root := fun h => hS.2.2.1 (h ▸ List.getElem_mem hBasePos)
          have hBaseAncCh : T.IsAnc (basePath[k.val]'k.isLt) (childOf k hk) :=
            hS.2.2.2.1 ▸ T.isAnc_parent hS.1 hChNeRoot
          have hBaseAncL : T.IsAnc (basePath[k.val]'k.isLt) (leafOf k hk) :=
            T.isAnc_trans hBaseAncCh hS.2.2.2.2.1
          obtain ⟨hAncA, hAncB⟩ := (T.mem_treePath_iff hS.2.1 hBaseAncL).mp (List.mem_reverse.mp hvK)
          have hvNeBase : v ≠ (basePath[k.val]'k.isLt) := fun h => hvBase (h ▸ List.getElem_mem k.isLt)
          have hDepCh : T.depth (childOf k hk) = T.depth (basePath[k.val]'k.isLt) + 1 := by
            rw [T.depth_succ _ hS.1 hChNeRoot, hS.2.2.2.1]
          have hDepLt : T.depth (basePath[k.val]'k.isLt) < T.depth v := by
            have := hAncA.1
            have hNeD : T.depth (basePath[k.val]'k.isLt) ≠ T.depth v := by
              intro hD
              have hZ : T.depth v - T.depth (basePath[k.val]'k.isLt) = 0 := by omega
              have hIt := hAncA.2
              rw [hZ, Function.iterate_zero_apply] at hIt
              exact hvNeBase hIt
            omega
          exact Or.inl ⟨hk, T.isAnc_of_depth_le hS.2.1 hS.2.2.2.2.1 hAncB (by omega), hAncB⟩
        · have hS := hMatchSpec k hm
          rcases List.mem_append.mp hvK with hvL | hvR
          · obtain ⟨hWAnc, _⟩ := (T.mem_treePath_iff hS.2.2.1 hS.2.2.2.1).mp (List.mem_reverse.mp hvL)
            exact Or.inr ⟨hm, hWAnc⟩
          · exact absurd ((List.mem_singleton.mp hvR) ▸ List.getElem_mem k.isLt) hvBase
        · exact absurd ((List.mem_singleton.mp hvK) ▸ List.getElem_mem k.isLt) hvBase
      rcases hTag i hvI with ⟨hi, hChI, hLeafI⟩ | ⟨hi, hWitI⟩ <;>
      rcases hTag j hvJ with ⟨hj, hChJ, hLeafJ⟩ | ⟨hj, hWitJ⟩
      · exact hBranchIncomp i j hi hj hNe (T.comparable_of_common_descendant hvComp hChI hChJ)
      · have hSi := hChildLeafSpec i hi
        have hSj := hMatchSpec j hj
        have hLeafIn : leafOf i hi ∈ leafSetA ∪ bestPairs.image Prod.snd :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)
        have hWitIn : witOf j hj ∈ leafSetA ∪ bestPairs.image Prod.snd :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, witOf j hj), hSj.2.1, rfl⟩)
        have hNeLW : leafOf i hi ≠ witOf j hj := fun h =>
          (hBestEdge (j, witOf j hj) hSj.2.1).2.2.1 (h ▸ Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)
        have hCompLW : T.Comparable (leafOf i hi) (witOf j hj) :=
          Or.inr (T.isAnc_trans hWitJ hLeafI)
        exact hBestIncomp _ hLeafIn _ hWitIn hNeLW hCompLW
      · have hSj := hChildLeafSpec j hj
        have hSi := hMatchSpec i hi
        have hLeafIn : leafOf j hj ∈ leafSetA ∪ bestPairs.image Prod.snd :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩)
        have hWitIn : witOf i hi ∈ leafSetA ∪ bestPairs.image Prod.snd :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, witOf i hi), hSi.2.1, rfl⟩)
        have hNeLW : leafOf j hj ≠ witOf i hi := fun h =>
          (hBestEdge (i, witOf i hi) hSi.2.1).2.2.1 (h ▸ Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩)
        have hCompLW : T.Comparable (leafOf j hj) (witOf i hi) :=
          Or.inr (T.isAnc_trans hWitI hLeafJ)
        exact hBestIncomp _ hLeafIn _ hWitIn hNeLW hCompLW
      · have hSi := hMatchSpec i hi
        have hSj := hMatchSpec j hj
        have hWiIn : witOf i hi ∈ leafSetA ∪ bestPairs.image Prod.snd :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, witOf i hi), hSi.2.1, rfl⟩)
        have hWjIn : witOf j hj ∈ leafSetA ∪ bestPairs.image Prod.snd :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, witOf j hj), hSj.2.1, rfl⟩)
        have hNeW : witOf i hi ≠ witOf j hj := fun hEq => by
          have hPairEq := hBestInj _ hSi.2.1 _ hSj.2.1 hEq
          exact hNe (congrArg Prod.fst hPairEq)
        exact hBestIncomp _ hWiIn _ hWjIn hNeW (T.comparable_of_common_descendant hvComp hWitI hWitJ)
  have hLinkInj : Function.Injective linkEnd := by
    intro i j hEq
    by_contra hNe
    have hMemI : linkEnd i ∈ linkPath i :=
      isSimplePathBetween_mem_src ⟨(hLinkPathSpec i).1.1, (hLinkPathSpec i).2.1, (hLinkPathSpec i).2.2.1⟩
    have hMemJ : linkEnd j ∈ linkPath j :=
      isSimplePathBetween_mem_src ⟨(hLinkPathSpec j).1.1, (hLinkPathSpec j).2.1, (hLinkPathSpec j).2.2.1⟩
    exact hLinkDisj i j hNe (linkEnd i) hMemI (hEq ▸ hMemJ)
  -- **Anchor `anchorOf j` and branch path `QHat j`** for every `j ∈ branchIdx ∪ matchIdx`!
  let activeIdx : Finset (Fin p) := branchIdx ∪ matchIdx
  have hActiveEndSpec : ∀ j ∈ activeIdx,
      linkEnd j ∈ comp ∧ linkEnd j ∉ basePath ∧
      (∀ y ∈ comp, T.IsAnc (linkEnd j) y → y = linkEnd j) := by
    intro j hj
    dsimp only [linkEnd]
    rcases Finset.mem_union.mp hj with hjB | hjM
    · simp only [hjB, dite_true]
      have hS := hChildLeafSpec j hjB
      exact ⟨hS.2.1, hS.2.2.2.2.2.2, hS.2.2.2.2.2.1⟩
    · have hjNotB : j ∉ branchIdx := Finset.disjoint_right.mp hDisjBranchMatch hjM
      simp only [hjNotB, dite_false, hjM, dite_true]
      have hS := hMatchSpec j hjM
      exact ⟨hS.2.2.1, hS.2.2.2.2.2, hS.2.2.2.2.1⟩
  have hAnchorEx : ∀ (j : Fin p), j ∈ activeIdx →
      ∃ ell : Fin p, ell ∈ branchIdx ∧
        T.IsAnc (basePath[ell.val]'ell.isLt) (linkEnd j) ∧
        (∀ k : Fin p, T.IsAnc (basePath[k.val]'k.isLt) (linkEnd j) ↔ k.val ≤ ell.val) := by
    intro j hj
    obtain ⟨ell, ch, hChComp, hChNot, hChPar, _, hIff⟩ :=
      hBaseAnchorEx (linkEnd j) (hActiveEndSpec j hj).1 (hActiveEndSpec j hj).2.1
    exact ⟨ell, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ch, hChComp, hChNot, hChPar⟩,
      (hIff ell).mpr (le_refl _), hIff⟩
  choose anchorOf hAnchorBr hAnchorAnc hAnchorIff using hAnchorEx
  have hAnchorSpec : ∀ (j : Fin p) (hj : j ∈ activeIdx),
      anchorOf j hj ∈ branchIdx ∧
      T.IsAnc (basePath[(anchorOf j hj).val]'(anchorOf j hj).isLt) (linkEnd j) ∧
      (∀ k : Fin p, T.IsAnc (basePath[k.val]'k.isLt) (linkEnd j) ↔ k.val ≤ (anchorOf j hj).val) :=
    fun j hj => ⟨hAnchorBr j hj, hAnchorAnc j hj, hAnchorIff j hj⟩
  -- Define `qHat j hj : Finset V := (T.treePath basePath[(anchorOf j hj).val] (linkEnd j)).tail.toFinset`
  let qHatList : ∀ j : Fin p, j ∈ activeIdx → List V := fun j hj =>
    (T.treePath (basePath[(anchorOf j hj).val]'(anchorOf j hj).isLt) (linkEnd j)).tail
  let qHatSet : ∀ j : Fin p, j ∈ activeIdx → Finset V := fun j hj => (qHatList j hj).toFinset
  have hQHatAvoidBase : ∀ (j : Fin p) (hj : j ∈ activeIdx) {z : V},
      z ∈ qHatSet j hj → z ∉ basePath := by
    intro j hj z hz hzBase
    obtain ⟨hAZ, hZL, hNeA⟩ := (T.mem_treePath_tail_iff (hActiveEndSpec j hj).1
      (hAnchorSpec j hj).2.1).mp (List.mem_toFinset.mp hz)
    obtain ⟨k, hk, hEqZ⟩ := List.getElem_of_mem hzBase
    have hkLe : k ≤ (anchorOf j hj).val :=
      ((hAnchorSpec j hj).2.2 ⟨k, hk⟩).mp (hEqZ ▸ hZL)
    have hDepLe : T.depth (basePath[(anchorOf j hj).val]'(anchorOf j hj).isLt) ≤ T.depth z := hAZ.1
    rw [hTDep (anchorOf j hj), ← hEqZ, hTDep ⟨k, hk⟩] at hDepLe
    dsimp only at hDepLe
    have hEqK : k = (anchorOf j hj).val := by omega
    exact hNeA (by rw [← hEqZ]; congr 1)
  -- **Proposition `prop:33`**: for every `i ∈ stayIdx`, every `comp`-neighbor of `basePath[i]` lies
  -- in `basePath.toFinset ∪ ⋃_{j ∈ activeIdx} qHatSet j hj`!
  have hPropStay : ∀ i ∈ stayIdx, ∀ x ∈ comp, G.Adj (basePath[i.val]'i.isLt) x →
      x ∈ basePath ∨ ∃ (j : Fin p) (hj : j ∈ activeIdx), x ∈ qHatSet j hj := by
    intro i hi x hxComp hAdj
    by_contra hNot
    push Not at hNot
    obtain ⟨hxNotBase, hxNotQ⟩ := hNot
    have hiNotB : i ∉ branchIdx := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)
    have hiNotM : i ∉ matchIdx := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h)
    -- `basePath[i]` and `x` are comparable, and since `x ∉ basePath`, `basePath[i] <_T x`!
    have hIAncX : T.IsAnc (basePath[i.val]'i.isLt) x := by
      rcases T.comparable_of_adj (basePath[i.val]'i.isLt) (hBase.2 _ (List.getElem_mem i.isLt)) x hxComp hAdj with hIX | hXI
      · exact hIX
      · exfalso
        obtain ⟨k, _, hEqX⟩ := hBaseClosed hxComp hXI
        exact hxNotBase (hEqX ▸ List.getElem_mem k.isLt)
    -- `x` is NOT in `leafSetA` and NOT in `bestPairs.image Prod.snd`, and NOT an ancestor of any vertex there!
    have hxNotAncAny : ∀ (j : Fin p) (hj : j ∈ activeIdx), ∀ y ∈ qHatSet j hj, ¬ T.IsAnc x y := by
      intro j hj y hy hXY
      obtain ⟨hAncA, hAncL, _⟩ := (T.mem_treePath_tail_iff (hActiveEndSpec j hj).1
        (hAnchorSpec j hj).2.1).mp (List.mem_toFinset.mp hy)
      have hXL : T.IsAnc x (linkEnd j) := T.isAnc_trans hXY hAncL
      have hDepLt : T.depth (basePath[(anchorOf j hj).val]'(anchorOf j hj).isLt) < T.depth x := by
        by_contra hLe
        have hXAncA : T.IsAnc x (basePath[(anchorOf j hj).val]'(anchorOf j hj).isLt) :=
          T.isAnc_of_depth_le (hActiveEndSpec j hj).1 hXL (hAnchorSpec j hj).2.1 (by omega)
        obtain ⟨k, _, hEqX⟩ := hBaseClosed hxComp hXAncA
        exact hxNotBase (hEqX ▸ List.getElem_mem k.isLt)
      have hAX : T.IsAnc (basePath[(anchorOf j hj).val]'(anchorOf j hj).isLt) x :=
        T.isAnc_of_depth_le (hActiveEndSpec j hj).1 (hAnchorSpec j hj).2.1 hXL (by omega)
      have hxNeA : x ≠ (basePath[(anchorOf j hj).val]'(anchorOf j hj).isLt) := fun h =>
        hxNotBase (h ▸ List.getElem_mem (anchorOf j hj).isLt)
      exact hxNotQ j hj (List.mem_toFinset.mpr
        ((T.mem_treePath_tail_iff (hActiveEndSpec j hj).1 (hAnchorSpec j hj).2.1).mpr
          ⟨hAX, hXL, hxNeA⟩))
    have hLeafInQ : ∀ (j : Fin p) (hj : j ∈ activeIdx), linkEnd j ∈ qHatSet j hj := by
      intro j hj
      exact List.mem_toFinset.mpr
        ((T.mem_treePath_tail_iff (hActiveEndSpec j hj).1 (hAnchorSpec j hj).2.1).mpr
          ⟨(hAnchorSpec j hj).2.1, T.isAnc_refl _, fun h =>
            (hActiveEndSpec j hj).2.1 (h ▸ List.getElem_mem (anchorOf j hj).isLt)⟩)
    have hWitInQ : ∀ (j : Fin p) (hj : j ∈ matchIdx),
        witOf j hj ∈ qHatSet j (Finset.mem_union_right _ hj) := by
      intro j hj
      have hjA : j ∈ activeIdx := Finset.mem_union_right _ hj
      have hS := hMatchSpec j hj
      have hEdge := hBestEdge (j, witOf j hj) hS.2.1
      have hEndEq : linkEnd j = leafMatchOf j hj := by
        have hjNotB : j ∉ branchIdx := Finset.disjoint_right.mp hDisjBranchMatch hj
        simp [linkEnd, hjNotB, hj]
      have hAncLeaf : T.IsAnc (basePath[(anchorOf j hjA).val]'(anchorOf j hjA).isLt) (leafMatchOf j hj) :=
        hEndEq ▸ (hAnchorSpec j hjA).2.1
      have hDepLt : T.depth (basePath[(anchorOf j hjA).val]'(anchorOf j hjA).isLt) < T.depth (witOf j hj) := by
        by_contra hLe
        have hWAncA : T.IsAnc (witOf j hj) (basePath[(anchorOf j hjA).val]'(anchorOf j hjA).isLt) :=
          T.isAnc_of_depth_le hS.2.2.1 hS.2.2.2.1 hAncLeaf (by omega)
        obtain ⟨k, _, hEqW⟩ := hBaseClosed hS.1 hWAncA
        exact hEdge.2.1 (hEqW ▸ List.getElem_mem k.isLt)
      have hAW : T.IsAnc (basePath[(anchorOf j hjA).val]'(anchorOf j hjA).isLt) (witOf j hj) :=
        T.isAnc_of_depth_le hS.2.2.1 hAncLeaf hS.2.2.2.1 (by omega)
      have hwNeA : witOf j hj ≠ (basePath[(anchorOf j hjA).val]'(anchorOf j hjA).isLt) := fun h =>
        hEdge.2.1 (h ▸ List.getElem_mem (anchorOf j hjA).isLt)
      exact List.mem_toFinset.mpr
        ((T.mem_treePath_tail_iff (hActiveEndSpec j hjA).1 (hAnchorSpec j hjA).2.1).mpr
          ⟨hAW, hEndEq ▸ hS.2.2.2.1, hwNeA⟩)
    have hxNotLeafA : x ∉ leafSetA := by
      intro hIn
      obtain ⟨⟨j, hj⟩, _, hEq⟩ := Finset.mem_image.mp hIn
      have hjA : j ∈ activeIdx := Finset.mem_union_left _ hj
      have hEndEq : linkEnd j = leafOf j hj := by simp [linkEnd, hj]
      exact hxNotQ j hjA (hEq ▸ hEndEq ▸ hLeafInQ j hjA)
    have hxNotW : x ∉ bestPairs.image Prod.snd := by
      intro hIn
      obtain ⟨⟨j, w⟩, hMem, rfl⟩ := Finset.mem_image.mp hIn
      have hjM : j ∈ matchIdx := Finset.mem_image.mpr ⟨(j, w), hMem, rfl⟩
      have hS := hMatchSpec j hjM
      have hEqW : witOf j hjM = w := congrArg Prod.snd (hBestFunc _ hS.2.1 _ hMem rfl)
      exact hxNotQ j (Finset.mem_union_right _ hjM) (hEqW ▸ hWitInQ j hjM)
    -- Check whether `x` is comparable with any element of `leafSetA ∪ bestPairs.image Prod.snd`!
    by_cases hCompEx : ∃ z ∈ leafSetA ∪ bestPairs.image Prod.snd, T.Comparable x z
    · obtain ⟨z, hzU, hCompXZ⟩ := hCompEx
      -- `z` cannot be in `leafSetA` (since every element of `leafSetA` is a leaf and `¬ T.IsAnc x z`!)
      have hzNotLeafA : z ∉ leafSetA := by
        intro hIn
        obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp hIn
        have hjA : j ∈ activeIdx := Finset.mem_union_left _ hj
        have hEndEq : linkEnd j = leafOf j hj := by simp [linkEnd, hj]
        rcases hCompXZ with hXZ | hZX
        · exact hxNotAncAny j hjA _ (hEndEq ▸ hLeafInQ j hjA) hXZ
        · have hEq := (hChildLeafSpec j hj).2.2.2.2.2.1 x hxComp hZX
          exact hxNotLeafA (hEq ▸ hIn)
      have hzW : z ∈ bestPairs.image Prod.snd := (Finset.mem_union.mp hzU).resolve_left hzNotLeafA
      obtain ⟨⟨j, w⟩, hjwMem, rfl⟩ := Finset.mem_image.mp hzW
      have hjM : j ∈ matchIdx := Finset.mem_image.mpr ⟨(j, w), hjwMem, rfl⟩
      have hS := hMatchSpec j hjM
      have hEqW : witOf j hjM = w := congrArg Prod.snd (hBestFunc _ hS.2.1 _ hjwMem rfl)
      -- Must have `T.IsAnc w x` and `w ≠ x` (so `T.depth w < T.depth x`)!
      have hwAncX : T.IsAnc w x := by
        rcases hCompXZ with hXW | hWX
        · exact absurd hXW (hxNotAncAny j (Finset.mem_union_right _ hjM) w (hEqW ▸ hWitInQ j hjM))
        · exact hWX
      have hwNeX : w ≠ x := fun h => hxNotW (h ▸ hzW)
      have hDepLt : T.depth w < T.depth x := by
        have := hwAncX.1
        have hNeD : T.depth w ≠ T.depth x := by
          intro hD
          have hZ : T.depth x - T.depth w = 0 := by omega
          have hIt := hwAncX.2
          rw [hZ, Function.iterate_zero_apply] at hIt
          exact hwNeX hIt.symm
        omega
      -- Swap `(j, w)` out of `bestPairs` and insert `(i, x)`!
      let altPairs : Finset (Fin p × V) := insert (i, x) (bestPairs.erase (j, w))
      have hIXNotErase : (i, x) ∉ bestPairs.erase (j, w) := fun hIn =>
        hiNotM (Finset.mem_image.mpr ⟨(i, x), Finset.mem_of_mem_erase hIn, rfl⟩)
      have hAltValid : altPairs ∈ validPairs := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | heOld
          · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hxComp⟩
          · exact hBestSub (Finset.mem_of_mem_erase heOld)
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | heOld
          · exact ⟨hiNotB, hxNotBase, hxNotLeafA, hAdj⟩
          · exact hBestEdge e (Finset.mem_of_mem_erase heOld)
        · intro eA heA eB heB hFst
          rcases Finset.mem_insert.mp heA with rfl | hA <;>
          rcases Finset.mem_insert.mp heB with rfl | hB
          · rfl
          · exfalso; exact hiNotM (Finset.mem_image.mpr ⟨eB, Finset.mem_of_mem_erase hB, hFst.symm⟩)
          · exfalso; exact hiNotM (Finset.mem_image.mpr ⟨eA, Finset.mem_of_mem_erase hA, hFst⟩)
          · exact hBestFunc eA (Finset.mem_of_mem_erase hA) eB (Finset.mem_of_mem_erase hB) hFst
        · intro eA heA eB heB hSnd
          rcases Finset.mem_insert.mp heA with rfl | hA <;>
          rcases Finset.mem_insert.mp heB with rfl | hB
          · rfl
          · exfalso; exact hxNotW (Finset.mem_image.mpr ⟨eB, Finset.mem_of_mem_erase hB, hSnd.symm⟩)
          · exfalso; exact hxNotW (Finset.mem_image.mpr ⟨eA, Finset.mem_of_mem_erase hA, hSnd⟩)
          · exact hBestInj eA (Finset.mem_of_mem_erase hA) eB (Finset.mem_of_mem_erase hB) hSnd
        · intro a ha b hb hNeAB
          have hSubOld : ∀ y ∈ leafSetA ∪ altPairs.image Prod.snd,
              y = x ∨ (y ∈ leafSetA ∪ bestPairs.image Prod.snd ∧ y ≠ w) := by
            intro y hy
            rcases Finset.mem_union.mp hy with hyL | hyImg
            · exact Or.inr ⟨Finset.mem_union_left _ hyL, fun h =>
                (hBestEdge (j, w) hjwMem).2.2.1 (h ▸ hyL)⟩
            · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hyImg
              rcases Finset.mem_insert.mp he with rfl | heOld
              · exact Or.inl rfl
              · have heMem := Finset.mem_of_mem_erase heOld
                have heNe : e ≠ (j, w) := (Finset.mem_erase.mp heOld).1
                have heSndNe : e.2 ≠ w := fun hEq => heNe (hBestInj e heMem (j, w) hjwMem hEq)
                exact Or.inr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, heMem, rfl⟩), heSndNe⟩
          rcases hSubOld a ha with rfl | ⟨haOld, haNeW⟩ <;>
          rcases hSubOld b hb with rfl | ⟨hbOld, hbNeW⟩
          · exact absurd rfl hNeAB
          · exact T.incomparable_of_anc hxComp hwAncX
              (hBestIncomp w (Finset.mem_union_right _ hzW) b hbOld hbNeW.symm)
          · exact fun h => T.incomparable_of_anc hxComp hwAncX
              (hBestIncomp w (Finset.mem_union_right _ hzW) a haOld haNeW.symm) h.symm
          · exact hBestIncomp a haOld b hbOld hNeAB
      have hAltCard : altPairs.card = bestPairs.card := by
        rw [Finset.card_insert_of_notMem hIXNotErase, Finset.card_erase_of_mem hjwMem]
        have := Finset.card_pos.mpr ⟨(j, w), hjwMem⟩
        omega
      have hAltSum : ∑ e ∈ altPairs, T.depth e.2 + T.depth w =
          (∑ e ∈ bestPairs, T.depth e.2) + T.depth x := by
        rw [Finset.sum_insert hIXNotErase]
        have hEr := Finset.add_sum_erase bestPairs (fun e : Fin p × V => T.depth e.2) hjwMem
        dsimp only at hEr ⊢
        omega
      have hScoreLt : pairScore bestPairs < pairScore altPairs := by
        dsimp only [pairScore]
        rw [hAltCard]
        omega
      have hMaxLe := hBestMax altPairs hAltValid
      omega
    · -- `x` is incomparable with EVERY vertex in `leafSetA ∪ bestPairs.image Prod.snd`: insert `(i, x)`!
      push Not at hCompEx
      let altPairs : Finset (Fin p × V) := insert (i, x) bestPairs
      have hIXNotBest : (i, x) ∉ bestPairs := fun hIn =>
        hiNotM (Finset.mem_image.mpr ⟨(i, x), hIn, rfl⟩)
      have hAltValid : altPairs ∈ validPairs := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | heOld
          · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hxComp⟩
          · exact hBestSub heOld
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | heOld
          · exact ⟨hiNotB, hxNotBase, hxNotLeafA, hAdj⟩
          · exact hBestEdge e heOld
        · intro eA heA eB heB hFst
          rcases Finset.mem_insert.mp heA with rfl | hA <;>
          rcases Finset.mem_insert.mp heB with rfl | hB
          · rfl
          · exfalso; exact hiNotM (Finset.mem_image.mpr ⟨eB, hB, hFst.symm⟩)
          · exfalso; exact hiNotM (Finset.mem_image.mpr ⟨eA, hA, hFst⟩)
          · exact hBestFunc eA hA eB hB hFst
        · intro eA heA eB heB hSnd
          rcases Finset.mem_insert.mp heA with rfl | hA <;>
          rcases Finset.mem_insert.mp heB with rfl | hB
          · rfl
          · exfalso; exact hxNotW (Finset.mem_image.mpr ⟨eB, hB, hSnd.symm⟩)
          · exfalso; exact hxNotW (Finset.mem_image.mpr ⟨eA, hA, hSnd⟩)
          · exact hBestInj eA hA eB hB hSnd
        · intro a ha b hb hNeAB
          have hSplit : ∀ y ∈ leafSetA ∪ altPairs.image Prod.snd,
              y = x ∨ y ∈ leafSetA ∪ bestPairs.image Prod.snd := by
            intro y hy
            rcases Finset.mem_union.mp hy with hyL | hyImg
            · exact Or.inr (Finset.mem_union_left _ hyL)
            · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hyImg
              rcases Finset.mem_insert.mp he with rfl | heOld
              · exact Or.inl rfl
              · exact Or.inr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, heOld, rfl⟩))
          rcases hSplit a ha with rfl | haOld <;> rcases hSplit b hb with rfl | hbOld
          · exact absurd rfl hNeAB
          · exact hCompEx b hbOld
          · exact fun h => hCompEx a haOld h.symm
          · exact hBestIncomp a haOld b hbOld hNeAB
      have hAltCard : altPairs.card = bestPairs.card + 1 := Finset.card_insert_of_notMem hIXNotBest
      have hSumLe : ∑ e ∈ bestPairs, T.depth e.2 ≤ comp.card * p := by
        calc
          ∑ e ∈ bestPairs, T.depth e.2 ≤ ∑ _e ∈ bestPairs, comp.card := by
            refine Finset.sum_le_sum fun e he => ?_
            have hEComp := (Finset.mem_product.mp (hBestSub he)).2
            have hD := hDepthLe e.2 hEComp
            have hP := maxPathVertices_le_card G comp
            omega
          _ = bestPairs.card * comp.card := by simp
          _ ≤ p * comp.card := by
            apply Nat.mul_le_mul_right
            have hCardEq : bestPairs.card = matchIdx.card := by
              symm
              refine Finset.card_image_of_injOn (fun eA hA eB hB hEq => hBestFunc eA hA eB hB hEq)
            rw [hCardEq]
            calc
              matchIdx.card ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_le_card (Finset.subset_univ _)
              _ = p := Finset.card_fin p
          _ = comp.card * p := Nat.mul_comm _ _
      have hScoreLt : pairScore bestPairs < pairScore altPairs := by
        dsimp only [pairScore]
        rw [hAltCard, Finset.sum_insert hIXNotBest]
        have : (bestPairs.card + 1) * (comp.card * p + 1) =
            bestPairs.card * (comp.card * p + 1) + (comp.card * p + 1) := by ring
        omega
      have hMaxLe := hBestMax altPairs hAltValid
      omega
  -- Now establish the sum decomposition of `∑ i : Fin p, degIn G comp (linkEnd i)`!
  have hEndpointsStay : (⟨0, hBasePos⟩ : Fin p) ∈ stayIdx ∧ (⟨p - 1, by omega⟩ : Fin p) ∈ stayIdx := by
    have hNotActive : ∀ (idx : Fin p), (idx.val = 0 ∨ idx.val = p - 1) → idx ∉ activeIdx := by
      intro idx hEnd hAct
      rcases Finset.mem_union.mp hAct with hB | hM
      · obtain ⟨ch, hChComp, hChNot, hChPar⟩ := (Finset.mem_filter.mp hB).2
        have hChNeRoot : ch ≠ root := fun h => hChNot (h ▸ List.getElem_mem hBasePos)
        have hAdj := SimpleGraph.Adj.symm (hChPar ▸ T.parent_adj ch hChComp hChNeRoot)
        rcases hEnd with hZ | hHi
        · exact (hEndNoOut ch hChComp hChNot).1 (by simpa [hZ] using hAdj)
        · exact (hEndNoOut ch hChComp hChNot).2 (by simpa [hHi] using hAdj)
      · have hS := hMatchSpec idx hM
        have hEdge := hBestEdge (idx, witOf idx hM) hS.2.1
        rcases hEnd with hZ | hHi
        · exact (hEndNoOut _ hS.1 hEdge.2.1).1 (by simpa [hZ] using hEdge.2.2.2)
        · exact (hEndNoOut _ hS.1 hEdge.2.1).2 (by simpa [hHi] using hEdge.2.2.2)
    exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNotActive _ (Or.inl rfl)⟩,
           Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNotActive _ (Or.inr rfl)⟩⟩
  -- For every `i ∈ stayIdx`, `degIn G comp basePath[i] ≤ degIn G basePath.toFinset basePath[i] + ∑ j ∈ activeIdx, degIn G (qHatSet j hj) basePath[i]`!
  have hStayDegLe : ∀ i ∈ stayIdx,
      degIn G comp (linkEnd i) ≤
        degIn G basePath.toFinset (basePath[i.val]'i.isLt) +
        ∑ j ∈ activeIdx.attach, degIn G (qHatSet j.val j.property) (basePath[i.val]'i.isLt) := by
    intro i hi
    have hiNotB : i ∉ branchIdx := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)
    have hiNotM : i ∉ matchIdx := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h)
    have hEndEq : linkEnd i = (basePath[i.val]'i.isLt) := by simp [linkEnd, hiNotB, hiNotM]
    rw [hEndEq]
    have hSubUnion : neighborsIn G comp (basePath[i.val]'i.isLt) ⊆
        neighborsIn G basePath.toFinset (basePath[i.val]'i.isLt) ∪
        activeIdx.attach.biUnion (fun j => neighborsIn G (qHatSet j.val j.property) (basePath[i.val]'i.isLt)) := by
      intro x hx
      rw [mem_neighborsIn] at hx
      rcases hPropStay i hi x hx.1 hx.2 with hxB | ⟨j, hj, hxQ⟩
      · exact Finset.mem_union_left _ (mem_neighborsIn.mpr ⟨List.mem_toFinset.mpr hxB, hx.2⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, mem_neighborsIn.mpr ⟨hxQ, hx.2⟩⟩)
    calc
      degIn G comp (basePath[i.val]'i.isLt)
        ≤ (neighborsIn G basePath.toFinset (basePath[i.val]'i.isLt) ∪
            activeIdx.attach.biUnion (fun j => neighborsIn G (qHatSet j.val j.property) (basePath[i.val]'i.isLt))).card :=
          Finset.card_le_card hSubUnion
      _ ≤ degIn G basePath.toFinset (basePath[i.val]'i.isLt) +
          (activeIdx.attach.biUnion (fun j => neighborsIn G (qHatSet j.val j.property) (basePath[i.val]'i.isLt))).card :=
          Finset.card_union_le _ _
      _ ≤ degIn G basePath.toFinset (basePath[i.val]'i.isLt) +
          ∑ j ∈ activeIdx.attach, degIn G (qHatSet j.val j.property) (basePath[i.val]'i.isLt) :=
          Nat.add_le_add_left Finset.card_biUnion_le _
  -- Master sum inequality (lines 912-916 of the paper):
  have hMasterSum :
      ∑ i : Fin p, degIn G comp (linkEnd i) ≤
        (∑ i ∈ stayIdx, degIn G basePath.toFinset (basePath[i.val]'i.isLt)) +
        ∑ j ∈ activeIdx.attach,
          (degIn G comp (linkEnd j.val) +
            ∑ i ∈ stayIdx, degIn G (qHatSet j.val j.property) (basePath[i.val]'i.isLt)) := by
    have hPart : (Finset.univ : Finset (Fin p)) = stayIdx ∪ activeIdx := by
      ext i; simp [stayIdx, activeIdx]
    have hDisjSA : Disjoint stayIdx activeIdx := Finset.sdiff_disjoint
    calc
      ∑ i : Fin p, degIn G comp (linkEnd i)
        = (∑ i ∈ stayIdx, degIn G comp (linkEnd i)) + ∑ j ∈ activeIdx, degIn G comp (linkEnd j) := by
          rw [hPart, Finset.sum_union hDisjSA]
      _ ≤ (∑ i ∈ stayIdx, (degIn G basePath.toFinset (basePath[i.val]'i.isLt) +
            ∑ j ∈ activeIdx.attach, degIn G (qHatSet j.val j.property) (basePath[i.val]'i.isLt))) +
          ∑ j ∈ activeIdx.attach, degIn G comp (linkEnd j.val) := by
          refine Nat.add_le_add (Finset.sum_le_sum hStayDegLe) ?_
          rw [Finset.sum_attach activeIdx (fun j => degIn G comp (linkEnd j))]
      _ = (∑ i ∈ stayIdx, degIn G basePath.toFinset (basePath[i.val]'i.isLt)) +
          ((∑ i ∈ stayIdx, ∑ j ∈ activeIdx.attach, degIn G (qHatSet j.val j.property) (basePath[i.val]'i.isLt)) +
            ∑ j ∈ activeIdx.attach, degIn G comp (linkEnd j.val)) := by
          rw [Finset.sum_add_distrib, add_assoc]
      _ = (∑ i ∈ stayIdx, degIn G basePath.toFinset (basePath[i.val]'i.isLt)) +
          ∑ j ∈ activeIdx.attach,
            (degIn G comp (linkEnd j.val) +
              ∑ i ∈ stayIdx, degIn G (qHatSet j.val j.property) (basePath[i.val]'i.isLt)) := by
          congr 1
          rw [Finset.sum_comm, add_comm, ← Finset.sum_add_distrib]
  -- Apply the three factored estimates `dfs_estimate_branch`, `dfs_estimate_stay_nonham`, `dfs_estimate_stay_circ`!
  have hEstC : ∀ (j : Fin p) (hj : j ∈ activeIdx),
      (degIn G comp (linkEnd j) + ∑ i ∈ stayIdx, degIn G (qHatSet j hj) (basePath[i.val]'i.isLt) ≤ p - 2) ∧
      (∀ circBound : ℕ, 2 ≤ circBound →
        (∀ c : List V, IsSimpleCycle G c → (∀ v ∈ c, v ∈ comp) → c.length ≤ circBound) →
        degIn G comp (linkEnd j) + ∑ i ∈ stayIdx, degIn G (qHatSet j hj) (basePath[i.val]'i.isLt) ≤
          2 * circBound - 2) := by
    intro j hj
    exact dfs_estimate_branch hBase hMax T hTDep hBaseClosed hEndNoOut hDepthLe
      (hActiveEndSpec j hj).1 (hActiveEndSpec j hj).2.1 (hActiveEndSpec j hj).2.2
      (fun hIn => (Finset.mem_sdiff.mp hIn).2 (Finset.mem_union_left _ (hAnchorSpec j hj).1))
      (hAnchorSpec j hj).2.1 (hAnchorSpec j hj).2.2
  have hEstA : basePath.length < comp.card →
      ∑ i ∈ stayIdx, degIn G basePath.toFinset (basePath[i.val]'i.isLt) ≤ stayIdx.card * (p - 2) := by
    intro hNonHam
    refine dfs_estimate_stay_nonham hConn hBase hMax hNonHam hEndNoOut hEndpointsStay ?_
    intro hTriple
    have hBranchNe : branchIdx.Nonempty := by
      have hOutEx : ∃ w ∈ comp, w ∉ basePath := by
        by_contra hAll; push Not at hAll
        have hSub : comp ⊆ basePath.toFinset := fun w hw => List.mem_toFinset.mpr (hAll w hw)
        have := Finset.card_le_card hSub
        rw [List.toFinset_card_of_nodup hBase.1.2.1] at this; omega
      obtain ⟨w, hwComp, hwNot⟩ := hOutEx
      obtain ⟨idx, ch, hChComp, hChNot, hChPar, _, _⟩ := hBaseAnchorEx w hwComp hwNot
      exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ch, hChComp, hChNot, hChPar⟩⟩
    have hDisjSB : Disjoint stayIdx branchIdx :=
      Finset.disjoint_of_subset_right Finset.subset_union_left Finset.sdiff_disjoint
    have hLe := Finset.card_le_card (Finset.subset_univ (stayIdx ∪ branchIdx))
    rw [Finset.card_union_of_disjoint hDisjSB, Finset.card_univ, Fintype.card_fin] at hLe
    have := Finset.card_pos.mpr hBranchNe
    omega
  have hEstB : ∀ circBound : ℕ, 2 ≤ circBound →
      (∀ c : List V, IsSimpleCycle G c → (∀ v ∈ c, v ∈ comp) → c.length ≤ circBound) →
      ∑ i ∈ stayIdx, degIn G basePath.toFinset (basePath[i.val]'i.isLt) ≤
        (2 * stayIdx.card - 2) * (circBound - 1) :=
    fun _ hCGe hCirc => dfs_estimate_stay_circ hBase hEndpointsStay hCGe hCirc
  -- Partition cardinality: `stayIdx.card + activeIdx.card = p`
  have hCardPart : stayIdx.card + activeIdx.card = p := by
    have hPart : (Finset.univ : Finset (Fin p)) = stayIdx ∪ activeIdx := by
      ext i; simp [stayIdx, activeIdx]
    have hC := Finset.card_union_of_disjoint (Finset.sdiff_disjoint : Disjoint stayIdx activeIdx)
    rw [← hPart, Finset.card_univ, Fintype.card_fin] at hC
    exact hC.symm
  refine ⟨linkEnd, linkPath, hLinkInj, hLinkPathSpec, hLinkDisj, ?_, ?_⟩
  · -- Part (i): non-Hamiltonian bound `p * (p - 2)`
    intro hNonHam
    have hA := hEstA hNonHam
    have hActSum :
        ∑ j ∈ activeIdx.attach,
          (degIn G comp (linkEnd j.val) +
            ∑ i ∈ stayIdx, degIn G (qHatSet j.val j.property) (basePath[i.val]'i.isLt)) ≤
        activeIdx.card * (p - 2) := by
      calc
        _ ≤ ∑ _j ∈ activeIdx.attach, (p - 2) :=
          Finset.sum_le_sum fun j _ => (hEstC j.val j.property).1
        _ = activeIdx.card * (p - 2) := by simp
    have hComb := le_trans hMasterSum (Nat.add_le_add hA hActSum)
    rw [← add_mul, hCardPart] at hComb
    exact hComb
  · -- Part (ii): circumference bound `(2 * circBound - 2) * (p - 1)`
    intro circBound hCGe hCirc
    have hB := hEstB circBound hCGe hCirc
    have hActSum :
        ∑ j ∈ activeIdx.attach,
          (degIn G comp (linkEnd j.val) +
            ∑ i ∈ stayIdx, degIn G (qHatSet j.val j.property) (basePath[i.val]'i.isLt)) ≤
        activeIdx.card * (2 * circBound - 2) := by
      calc
        _ ≤ ∑ _j ∈ activeIdx.attach, (2 * circBound - 2) :=
          Finset.sum_le_sum fun j _ => (hEstC j.val j.property).2 circBound hCGe hCirc
        _ = activeIdx.card * (2 * circBound - 2) := by simp
    have hStayPos : 1 ≤ stayIdx.card := Finset.card_pos.mpr ⟨⟨0, hBasePos⟩, hEndpointsStay.1⟩
    have hEqB : (2 * stayIdx.card - 2) * (circBound - 1) = (stayIdx.card - 1) * (2 * circBound - 2) := by
      have hA : 2 * stayIdx.card - 2 = 2 * (stayIdx.card - 1) := by omega
      have hC : 2 * circBound - 2 = 2 * (circBound - 1) := by omega
      rw [hA, hC]; ring
    have hEqTot : (stayIdx.card - 1) * (2 * circBound - 2) + activeIdx.card * (2 * circBound - 2) =
        (2 * circBound - 2) * (p - 1) := by
      rw [← add_mul, mul_comm]
      congr 1; omega
    have hComb := le_trans hMasterSum (Nat.add_le_add hB hActSum)
    rw [hEqB, hEqTot] at hComb
    exact hComb

end DegreeSumLemma

section ShortPathCycleBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a vertex `u` in a component `comp` of `G - V(cyc)`, every `G`-neighbor of `u` lies either
in `comp` or in `cyc.toFinset` (which are disjoint), so `G.degree u = degIn G comp u + degIn G cyc.toFinset u`. -/
lemma degree_eq_degIn_comp_add_degIn_cyc {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {comp : Finset V}
    (hComp : IsComponentOf G (Finset.univ \ cyc.toFinset) comp) {u : V} (hu : u ∈ comp) :
    G.degree u = degIn G comp u + degIn G cyc.toFinset u := by
  have hDisj : Disjoint comp cyc.toFinset :=
    Finset.disjoint_of_subset_left hComp.1 Finset.sdiff_disjoint
  rw [← degIn_union_of_disjoint G hDisj, ← degIn_univ]
  unfold degIn
  congr 1
  ext w
  simp only [mem_neighborsIn, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · intro hAdj
    by_cases hwC : w ∈ cyc.toFinset
    · exact ⟨Or.inr hwC, hAdj⟩
    · exact ⟨Or.inl (hComp.2.2 u hu w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwC⟩) hAdj), hAdj⟩
  · exact fun h => h.2

/-- **Ma–Ning–Zhao Theorem `thm:41` (short-path cycle lower bound)**:
if `cyc` is locally longest with respect to a component `comp` of `G - V(cyc)`, every vertex of
`comp` has `G`-degree at least `degBound`, `2 ≤ width`, and
`width - 1 ≤ maxPathVertices G comp ≤ degBound - width + 1`, then
`width * degBound + 2 * width ≤ cyc.length + width * width` (i.e., `|C| ≥ width * (δ - width + 2)`). -/
theorem short_path_cycle_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {comp : Finset V} {width degBound : ℕ}
    (hLocal : IsLocallyLongestCycle G cyc comp)
    (hWidth : 2 ≤ width)
    (hDeg : ∀ v ∈ comp, degBound ≤ G.degree v)
    (hPLo : width - 1 ≤ maxPathVertices G comp)
    (hPHi : maxPathVertices G comp + width ≤ degBound + 1) :
    width * degBound + 2 * width ≤ cyc.length + width * width := by
  obtain ⟨basePath, hBase, hBaseMax⟩ := exists_longest_path_in_subgraph (G := G) hLocal.2.1.2.1.1
  let p := basePath.length
  have hpLo : width - 1 ≤ p := by omega
  have hpHi : p + width ≤ degBound + 1 := by omega
  have hpLeCard : p ≤ comp.card := pathInSubgraph_length_le_card hBase
  -- Concavity inequality: for `width ≤ p + 1 ≤ degBound + 2 - width`,
  -- `width * degBound + 2 * width ≤ (p + 1) * (degBound + 1 - p) + width * width`
  have hQuad : width * degBound + 2 * width ≤ (p + 1) * (degBound + 1 - p) + width * width := by
    have hA : width ≤ p + 1 := by omega
    have hB : width ≤ degBound + 1 - p := by omega
    have hNonneg : 0 ≤ ((p + 1 : ℤ) - (width : ℤ)) * ((degBound + 1 - p : ℤ) - (width : ℤ)) :=
      mul_nonneg (by omega) (by omega)
    have hCast : (width : ℤ) * (degBound : ℤ) + 2 * (width : ℤ) ≤
        ((p + 1 : ℤ) * (degBound + 1 - p : ℤ)) + (width : ℤ) * (width : ℤ) := by
      have hSub : ((degBound + 1 - p : ℕ) : ℤ) = (degBound : ℤ) + 1 - (p : ℤ) := by omega
      nlinarith
    have hCastNat : ((degBound + 1 - p : ℕ) : ℤ) = (degBound : ℤ) + 1 - (p : ℤ) := by omega
    zify [hA, hB] at *
    nlinarith
  by_cases hHam : p < comp.card
  · -- Non-Hamiltonian case: use `exists_linked_set_degree_bounds` Part (i)!
    obtain ⟨linkEnd, linkPath, hInj, hLP, hDisj, hDegSum, _⟩ :=
      exists_linked_set_degree_bounds hLocal.2.1.2.1 hBase hBaseMax
    have hIntSum := hDegSum hHam
    let attachSet : Finset V := Finset.univ.image linkEnd
    have hAttachCard : attachSet.card = p := by
      rw [Finset.card_image_of_injective _ hInj, Finset.card_fin]
    have hAttachSub : attachSet ⊆ comp := by
      intro u hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      exact (hLP i).1.2 _ (isSimplePathBetween_mem_src ⟨(hLP i).1.1, (hLP i).2.1, (hLP i).2.2.1⟩)
    -- `edgesBetween G attachSet cyc.toFinset + ∑ i, degIn G comp (linkEnd i) = ∑ i, G.degree (linkEnd i)`
    have hEdgeEq : edgesBetween G attachSet cyc.toFinset +
        ∑ i : Fin p, degIn G comp (linkEnd i) = ∑ i : Fin p, G.degree (linkEnd i) := by
      have hEB : edgesBetween G attachSet cyc.toFinset =
          ∑ i : Fin p, degIn G cyc.toFinset (linkEnd i) := by
        unfold edgesBetween
        dsimp only [attachSet]
        rw [Finset.sum_image (fun a _ b _ h => hInj h)]
      rw [hEB, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hMem := (hLP i).1.2 _ (isSimplePathBetween_mem_src ⟨(hLP i).1.1, (hLP i).2.1, (hLP i).2.2.1⟩)
      rw [degree_eq_degIn_comp_add_degIn_cyc hLocal.2.1 hMem, add_comm]
    have hDegTot : p * degBound ≤ ∑ i : Fin p, G.degree (linkEnd i) := by
      calc
        p * degBound = ∑ _i : Fin p, degBound := by simp
        _ ≤ ∑ i : Fin p, G.degree (linkEnd i) := Finset.sum_le_sum fun i _ =>
          hDeg _ ((hLP i).1.2 _ (isSimplePathBetween_mem_src ⟨(hLP i).1.1, (hLP i).2.1, (hLP i).2.2.1⟩))
    have hEdgesGe : p * (degBound + 2 - p) ≤ edgesBetween G attachSet cyc.toFinset := by
      have hMul : p * degBound = p * (degBound + 2 - p) + p * (p - 2) := by
        have hPGe : 2 ≤ p := by
          -- If `p = 1`, `1 < comp.card` is impossible for a longest path in a connected graph!
          by_contra hLt
          have hPEq : p = 1 := by have := isSimplePath_length_pos hBase.1; omega
          have hOut : ∃ w ∈ comp, w ≠ basePath[0]'(isSimplePath_length_pos hBase.1) := by
            by_contra hAll; push Not at hAll
            have hS : comp ⊆ {basePath[0]'(isSimplePath_length_pos hBase.1)} :=
              fun w hw => Finset.mem_singleton.mpr (hAll w hw)
            have := Finset.card_le_card hS; simp at this; omega
          obtain ⟨w, hwC, hwNe⟩ := hOut
          obtain ⟨walk, hWS, hWH, hWE⟩ := hLocal.2.1.2.1.2 _ (hBase.2 _ (List.getElem_mem (isSimplePath_length_pos hBase.1))) w hwC
          have hLen := isSimplePathBetween_length_ge_pair ⟨hWS.1, hWH, hWE⟩ hwNe.symm
          have hLe := path_length_le_maxPathVertices hWS
          omega
        rw [← mul_add]; congr 1; omega
      have hIntSum' : ∑ i : Fin p, degIn G comp (linkEnd i) ≤ p * (p - 2) := hIntSum
      omega
    have hEdgesLe : edgesBetween G attachSet cyc.toFinset ≤
        (openNeighborhood G attachSet cyc.toFinset).card * p := by
      rw [edgesBetween_eq_sum_openNeighborhood]
      calc
        ∑ w ∈ openNeighborhood G attachSet cyc.toFinset, degIn G attachSet w
          ≤ ∑ _w ∈ openNeighborhood G attachSet cyc.toFinset, p :=
            Finset.sum_le_sum fun w _ => by rw [← hAttachCard]; exact degIn_le_card G attachSet w
        _ = (openNeighborhood G attachSet cyc.toFinset).card * p := by simp
    have hNbrGe : degBound + 2 - p ≤ (openNeighborhood G attachSet cyc.toFinset).card := by
      have hpPos : 0 < p := isSimplePath_length_pos hBase.1
      nlinarith
    have hCycBound := cycle_len_ge_edges_add_neighbors_of_linked (attachSet := attachSet)
      hLocal hBase hInj rfl hLP hDisj (by omega)
    have hMono : (p + 1) * (degBound + 1 - p) ≤ p * (degBound + 2 - p) + (degBound + 2 - p) := by
      have : p * (degBound + 2 - p) + (degBound + 2 - p) = (p + 1) * (degBound + 2 - p) := by ring
      rw [this]
      exact Nat.mul_le_mul_left (p + 1) (by omega)
    omega
  · -- Hamiltonian case (`p = comp.card`): take `linkEnd i = basePath[i]`, `linkPath i = [basePath[i]]`!
    have hpEq : p = comp.card := by omega
    let linkEnd : Fin p → V := fun i => basePath[i.val]
    let linkPath : Fin p → List V := fun i => [basePath[i.val]]
    have hInj : Function.Injective linkEnd := fun i j hEq =>
      Fin.ext ((List.Nodup.getElem_inj_iff hBase.1.2.1).mp hEq)
    have hImg : Finset.univ.image linkEnd = comp := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        exact hBase.2 _ (List.getElem_mem i.isLt)
      · rw [Finset.card_image_of_injective _ hInj, Finset.card_fin, hpEq]
    have hLP : ∀ i : Fin p,
        PathInSubgraph G comp (linkPath i) ∧
        (linkPath i).head? = some (linkEnd i) ∧
        (linkPath i).getLast? = some basePath[i.val] ∧
        ∀ v ∈ linkPath i, v ∈ basePath → v = basePath[i.val] := fun i =>
      ⟨⟨isSimplePath_singleton G _, fun v hv => by
        rw [List.mem_singleton.mp hv]; exact hBase.2 _ (List.getElem_mem i.isLt)⟩,
        rfl, rfl, fun v hv _ => List.mem_singleton.mp hv⟩
    have hDisj : ∀ i j : Fin p, i ≠ j → ∀ v ∈ linkPath i, v ∉ linkPath j := by
      intro i j hNe v hvI hvJ
      rw [List.mem_singleton.mp hvI] at hvJ
      exact hNe (hInj (List.mem_singleton.mp hvJ))
    have hDegCyc : ∀ u ∈ comp, degBound + 1 - p ≤ degIn G cyc.toFinset u := by
      intro u hu
      have hDegU := hDeg u hu
      have hSplit := degree_eq_degIn_comp_add_degIn_cyc hLocal.2.1 hu
      have hInLe := degIn_le_card_erase G comp u
      rw [Finset.card_erase_of_mem hu] at hInLe
      omega
    have hEdgesGe : p * (degBound + 1 - p) ≤ edgesBetween G comp cyc.toFinset := by
      unfold edgesBetween
      calc
        p * (degBound + 1 - p) = ∑ _u ∈ comp, (degBound + 1 - p) := by simp [hpEq]
        _ ≤ ∑ u ∈ comp, degIn G cyc.toFinset u := Finset.sum_le_sum hDegCyc
    have hNbrGe : degBound + 1 - p ≤ (openNeighborhood G comp cyc.toFinset).card := by
      obtain ⟨u, hu⟩ := hLocal.2.1.2.1.1
      have hSub : neighborsIn G cyc.toFinset u ⊆ openNeighborhood G comp cyc.toFinset := by
        intro w hw
        rw [mem_neighborsIn] at hw
        exact mem_openNeighborhood.mpr ⟨hw.1, u, hu, hw.2⟩
      exact le_trans (hDegCyc u hu) (Finset.card_le_card hSub)
    have hCycBound := cycle_len_ge_edges_add_neighbors_of_linked hLocal hBase hInj hImg hLP hDisj
      (by omega)
    have hEqSum : p * (degBound + 1 - p) + (degBound + 1 - p) = (p + 1) * (degBound + 1 - p) := by ring
    omega

end ShortPathCycleBound

end BondyLongestCycle

