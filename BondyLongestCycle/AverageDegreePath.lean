module

public import BondyLongestCycle.GraphBasics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Zify

/-!
# Average-Degree Path Theorems and End-Block Cycle Bounds

This module proves, completely self-contained from `GraphBasics.lean` with zero axioms or external
theorems:
1. Mutual strong induction on `Fintype.card V` establishing simultaneously:
   - `avg_deg_path_except` (Ma–Ning–Zhao `thm:24`): in a biconnected graph on `m ≥ 4` vertices
     with distinct `x, y, z`, there is an `(x, y)`-path of edge-length `L` satisfying
     `∑_{v ∉ {x, y, z}} d(v) ≤ (m - 3) * L`;
   - `fan_avg_deg_path` (Fan's average-degree theorem): in a biconnected graph on `m ≥ 3`
     vertices with distinct `x, y`, there is an `(x, y)`-path of edge-length `L` satisfying
     `∑_{v ∉ {x, y}} d(v) ≤ (m - 2) * L`.
2. `strong_pair_through_path_except` (Ma–Ning–Zhao `thm:25`): lower bound on through-path length
   across a biconnected component `H` with one exception vertex `exc ∈ H`.
3. `endblock_avg_deg_cycle_bound` (`lem:43`) and `endblock_cycle_bound_four` (Case 2.2 for `k = 4`):
   if `(G, cyc, comp)` is a `4`-triple system and `comp` is biconnected of order `≥ 4` or has an
   end-block of order `≥ 4`, then `4 * (degBound - 2) ≤ cyc.length`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

namespace BondyLongestCycle

open SimpleGraph Finset

section AuxiliaryGraphs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Graph obtained from `G` by adding the single undirected edge `{u, v}` (for `u ≠ v`). -/
def addEdgeGraph (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (a ≠ b ∧ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)))
  symm := ⟨fun _ _ h => by
    rcases h with hG | ⟨hNe, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl (SimpleGraph.Adj.symm hG)
    · exact Or.inr ⟨hNe.symm, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨hNe.symm, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun a h => by
    rcases h with hG | ⟨hNe, _⟩
    · exact G.loopless.irrefl a hG
    · exact hNe rfl⟩

lemma isVertexConnected_addEdgeGraph {G : SimpleGraph V} {conn : ℕ} {u v : V}
    (hConn : IsVertexConnected G conn) :
    IsVertexConnected (addEdgeGraph G u v) conn := by
  refine ⟨hConn.1, fun cut hCut => ?_⟩
  have hSub := hConn.2 cut hCut
  refine ⟨hSub.1, fun a ha b hb => ?_⟩
  obtain ⟨path, hPath, hH, hE⟩ := hSub.2 a ha b hb
  exact ⟨path, ⟨⟨hPath.1.1, hPath.1.2.1, fun idx hIdx => Or.inl (hPath.1.2.2 idx hIdx)⟩,
    hPath.2⟩, hH, hE⟩

lemma degree_addEdgeGraph_of_ne {G : SimpleGraph V} [DecidableRel G.Adj] {u v w : V}
    [DecidableRel (addEdgeGraph G u v).Adj] (hwU : w ≠ u) (hwV : w ≠ v) :
    (addEdgeGraph G u v).degree w = G.degree w := by
  rw [← (addEdgeGraph G u v).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext x
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
  change (G.Adj w x ∨ (w ≠ x ∧ ((w = u ∧ x = v) ∨ (w = v ∧ x = u)))) ↔ G.Adj w x
  constructor
  · rintro (hG | ⟨_, ⟨hEq, _⟩ | ⟨hEq, _⟩⟩)
    · exact hG
    · exact absurd hEq hwU
    · exact absurd hEq hwV
  · exact Or.inl

lemma isSimplePathBetween_of_addEdgeGraph_ge_three {G : SimpleGraph V} {u v : V} {path : List V}
    (hPath : IsSimplePathBetween (addEdgeGraph G u v) u v path) (hLen : 3 ≤ path.length) :
    IsSimplePathBetween G u v path := by
  have hStart : path[0]'(by omega) = u := isSimplePath_head_getElem hPath (by omega)
  have hStop : path[path.length - 1]'(by omega) = v := isSimplePath_end_getElem hPath (by omega)
  refine ⟨⟨hPath.1.1, hPath.1.2.1, fun idx hIdx => ?_⟩, hPath.2.1, hPath.2.2⟩
  rcases hPath.1.2.2 idx hIdx with hG | ⟨_, ⟨hA, hB⟩ | ⟨hA, hB⟩⟩
  · exact hG
  · exfalso
    have hIdxA : idx = 0 := (List.Nodup.getElem_inj_iff hPath.1.2.1).mp (hA.trans hStart.symm)
    have hIdxB : idx + 1 = path.length - 1 :=
      (List.Nodup.getElem_inj_iff hPath.1.2.1).mp (hB.trans hStop.symm)
    omega
  · exfalso
    have hIdxA : idx = path.length - 1 :=
      (List.Nodup.getElem_inj_iff hPath.1.2.1).mp (hA.trans hStop.symm)
    omega

/-- A simple cycle anchored linearly from `anchorA` (`cyc[0]`) to `anchorB` (`cyc[cyc.length - 1]`),
so that the wrap-around edge `(cyc.length - 1) → 0` is `{anchorB, anchorA}`. -/
def IsAnchoredCycle (G : SimpleGraph V) (anchorA anchorB : V) (cyc : List V) : Prop :=
  IsSimpleCycle G cyc ∧ cyc.head? = some anchorA ∧ cyc.getLast? = some anchorB

lemma isAnchoredCycle_reverse {G : SimpleGraph V} {anchorA anchorB : V} {cyc : List V}
    (hAnc : IsAnchoredCycle G anchorA anchorB cyc) :
    IsAnchoredCycle G anchorB anchorA cyc.reverse := by
  refine ⟨isSimpleCycle_reverse hAnc.1, ?_, ?_⟩
  · rw [List.head?_reverse]; exact hAnc.2.2
  · rw [List.getLast?_reverse]; exact hAnc.2.1

lemma isSimplePathBetween_of_isAnchoredCycle {G : SimpleGraph V} {anchorA anchorB : V}
    {cyc : List V} (hAnc : IsAnchoredCycle (addEdgeGraph G anchorA anchorB) anchorA anchorB cyc) :
    IsSimplePathBetween G anchorA anchorB cyc :=
  isSimplePathBetween_of_addEdgeGraph_ge_three
    ⟨isSimpleCycle_to_path hAnc.1, hAnc.2.1, hAnc.2.2⟩ hAnc.1.1

lemma exists_longest_anchoredCycle {G : SimpleGraph V} [DecidableRel G.Adj]
    {anchorA anchorB : V} (hConn : IsVertexConnected G 2) (hNe : anchorA ≠ anchorB) :
    ∃ cyc : List V, IsAnchoredCycle (addEdgeGraph G anchorA anchorB) anchorA anchorB cyc ∧
      ∀ other : List V, IsAnchoredCycle (addEdgeGraph G anchorA anchorB) anchorA anchorB other →
        other.length ≤ cyc.length := by
  classical
  obtain ⟨seed, hSeedP, hSeedLen⟩ := exists_detour_path_of_biconnected hConn hNe
  have hSeedAnc : IsAnchoredCycle (addEdgeGraph G anchorA anchorB) anchorA anchorB seed := by
    have hPAdd : IsSimplePathBetween (addEdgeGraph G anchorA anchorB) anchorA anchorB seed :=
      ⟨⟨hSeedP.1.1, hSeedP.1.2.1, fun idx hIdx => Or.inl (hSeedP.1.2.2 idx hIdx)⟩,
        hSeedP.2.1, hSeedP.2.2⟩
    exact ⟨isSimpleCycle_of_path_adj hPAdd hSeedLen
      (Or.inr ⟨hNe.symm, Or.inr ⟨rfl, rfl⟩⟩), hSeedP.2.1, hSeedP.2.2⟩
  let lens := (Finset.range (Fintype.card V + 1)).filter
    (fun len => ∃ c : List V,
      IsAnchoredCycle (addEdgeGraph G anchorA anchorB) anchorA anchorB c ∧ c.length = len)
  have hLeCard : ∀ c : List V, IsSimpleCycle (addEdgeGraph G anchorA anchorB) c →
      c.length ≤ Fintype.card V := by
    intro c hc
    calc
      c.length = c.toFinset.card := (List.toFinset_card_of_nodup hc.2.1).symm
      _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card V := Finset.card_univ
  have hSeedMem : seed.length ∈ lens := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hLeCard seed hSeedAnc.1), seed, hSeedAnc, rfl⟩
  let maxLen := lens.max' ⟨seed.length, hSeedMem⟩
  have hMaxMem := Finset.max'_mem lens ⟨seed.length, hSeedMem⟩
  rw [Finset.mem_filter] at hMaxMem
  obtain ⟨cyc, hCyc, hCycEq⟩ := hMaxMem.2
  refine ⟨cyc, hCyc, fun other hOther => ?_⟩
  have hOMem : other.length ∈ lens := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hLeCard other hOther.1), other, hOther, rfl⟩
  rw [hCycEq]
  exact Finset.le_max' lens other.length hOMem

/-- Linear arc replacement on an anchored cycle: replacing `cyc[posA..posB]` (`posA < posB`)
by an externally-disjoint simple `(cyc[posA], cyc[posB])`-path `detour` (`3 ≤ detour.length`)
produces a new anchored cycle with the SAME anchors `anchorA, anchorB` and length
`cyc.length - (posB - posA) + (detour.length - 1)`. -/
lemma exists_anchoredCycle_replace_linear {G : SimpleGraph V} {anchorA anchorB : V} {cyc : List V}
    (hAnc : IsAnchoredCycle G anchorA anchorB cyc)
    {posA posB : ℕ} (hLt : posA < posB) (hBLt : posB < cyc.length)
    {detour : List V} (hDet : IsSimplePathBetween G cyc[posA] cyc[posB] detour)
    (hDetLen : 3 ≤ detour.length)
    (hDisj : ∀ (idx : ℕ) (_ : 0 < idx) (hHi : idx + 1 < detour.length), detour[idx] ∉ cyc) :
    ∃ cycAlt : List V, IsAnchoredCycle G anchorA anchorB cycAlt ∧
      cycAlt.length = cyc.length - (posB - posA) + (detour.length - 1) := by
  have hCycGe := hAnc.1.1
  have hCycPath : IsSimplePathBetween G anchorA anchorB cyc :=
    ⟨isSimpleCycle_to_path hAnc.1, hAnc.2.1, hAnc.2.2⟩
  have hStart : cyc[0]'(by omega) = anchorA := isSimplePath_head_getElem hCycPath (by omega)
  have hStop : cyc[cyc.length - 1]'(by omega) = anchorB :=
    isSimplePath_end_getElem hCycPath (by omega)
  have hWrapAdj : G.Adj anchorB anchorA := by
    have hAdj := hAnc.1.2.2 ⟨cyc.length - 1, by omega⟩
    have hMod : (cyc.length - 1 + 1) % cyc.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have hEqEnd : cyc[(cyc.length - 1 + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) =
        cyc[0]'(by omega) := by congr 1
    rw [hEqEnd, hStart, hStop] at hAdj
    exact hAdj
  let leftP := subpath cyc 0 posA
  let rightP := subpath cyc posB (cyc.length - 1)
  have hLeftP : IsSimplePathBetween G anchorA cyc[posA] leftP := by
    simpa [hStart] using isSimplePathBetween_subpath hCycPath.1 (Nat.zero_le posA) (by omega)
  have hRightP : IsSimplePathBetween G cyc[posB] anchorB rightP := by
    simpa [hStop] using isSimplePathBetween_subpath hCycPath.1 (by omega : posB ≤ cyc.length - 1) (by omega)
  have hLeftLen : leftP.length = posA + 1 := by
    simpa [leftP] using subpath_length (Nat.zero_le posA) (by omega : posA < cyc.length)
  have hRightLen : rightP.length = cyc.length - 1 - posB + 1 := by
    simpa [rightP] using subpath_length (by omega : posB ≤ cyc.length - 1) (by omega : cyc.length - 1 < cyc.length)
  have hDetStart : detour[0]'(by omega) = cyc[posA] := isSimplePath_head_getElem hDet (by omega)
  have hDetEnd : detour[detour.length - 1]'(by omega) = cyc[posB] :=
    isSimplePath_end_getElem hDet (by omega)
  have hMeetL : ∀ v, v ∈ leftP → v ∈ detour → v = cyc[posA] := by
    intro v hvL hvD
    obtain ⟨j, hj, hvj⟩ := List.getElem_of_mem hvD
    by_cases hjInit : j = 0
    · exact hvj.symm.trans (by simpa [hjInit] using hDetStart)
    · by_cases hjEnd : j = detour.length - 1
      · exfalso
        have hvEqB : v = cyc[posB] := hvj.symm.trans (by simpa [hjEnd] using hDetEnd)
        obtain ⟨m, hm, hvm⟩ := List.getElem_of_mem hvL
        have hGet : leftP[m]'hm = cyc[m]'(by omega) := by
          simpa [leftP] using subpath_getElem (path := cyc) (lo := 0) (hi := posA) (idx := m)
            (by simpa [leftP] using hm)
        rw [hGet] at hvm
        have hIdxEq := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp (hvm.trans hvEqB)
        omega
      · exact absurd (hvj ▸ subpath_mem hvL) (hDisj j (by omega) (by omega))
  have hLD := isSimplePathBetween_append_tail hLeftP hDet hMeetL
  have hMeetR : ∀ v, v ∈ leftP ++ detour.tail → v ∈ rightP → v = cyc[posB] := by
    intro v hvLD hvR
    rcases List.mem_append.mp hvLD with hvL | hvDT
    · exfalso
      obtain ⟨mL, hmL, hvL'⟩ := List.getElem_of_mem hvL
      obtain ⟨mR, hmR, hvR'⟩ := List.getElem_of_mem hvR
      have hGetL : leftP[mL]'hmL = cyc[mL]'(by omega) := by
        simpa [leftP] using subpath_getElem (path := cyc) (lo := 0) (hi := posA) (idx := mL)
          (by simpa [leftP] using hmL)
      have hGetR : rightP[mR]'hmR = cyc[posB + mR]'(by omega) := by
        simpa [rightP] using subpath_getElem (path := cyc) (lo := posB) (hi := cyc.length - 1)
          (idx := mR) (by simpa [rightP] using hmR)
      rw [hGetL] at hvL'; rw [hGetR] at hvR'
      have hIdxEq := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp (hvL'.trans hvR'.symm)
      omega
    · have hvD : v ∈ detour := List.mem_of_mem_tail hvDT
      obtain ⟨j, hj, hvj⟩ := List.getElem_of_mem hvD
      by_cases hjInit : j = 0
      · exfalso
        have hEqA : v = cyc[posA] := hvj.symm.trans (by simpa [hjInit] using hDetStart)
        obtain ⟨mR, hmR, hvR'⟩ := List.getElem_of_mem hvR
        have hGetR : rightP[mR]'hmR = cyc[posB + mR]'(by omega) := by
          simpa [rightP] using subpath_getElem (path := cyc) (lo := posB) (hi := cyc.length - 1)
            (idx := mR) (by simpa [rightP] using hmR)
        rw [hGetR] at hvR'
        have hIdxEq := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp (hvR'.trans hEqA)
        omega
      · by_cases hjEnd : j = detour.length - 1
        · exact hvj.symm.trans (by simpa [hjEnd] using hDetEnd)
        · exact absurd (hvj ▸ subpath_mem hvR) (hDisj j (by omega) (by omega))
  let cycAlt := (leftP ++ detour.tail) ++ rightP.tail
  have hAltP := isSimplePathBetween_append_tail hLD hRightP hMeetR
  have hAltLen : cycAlt.length = cyc.length - (posB - posA) + (detour.length - 1) := by
    simp only [cycAlt, List.length_append, List.length_tail, hLeftLen, hRightLen]
    omega
  refine ⟨cycAlt, ⟨isSimpleCycle_of_path_adj hAltP (by omega) hWrapAdj, hAltP.2.1, hAltP.2.2⟩,
    hAltLen⟩

/-- On a longest anchored cycle `cyc`, every linear segment `posA < posB` is at least the
edge-length of any through-path across any component `comp` of `G - cyc`. -/
lemma linear_dist_ge_through_of_longest_anchored {G : SimpleGraph V} {anchorA anchorB : V}
    {cyc : List V} {comp : Finset V}
    (hAnc : IsAnchoredCycle G anchorA anchorB cyc)
    (hMax : ∀ other : List V, IsAnchoredCycle G anchorA anchorB other → other.length ≤ cyc.length)
    (hDisj : Disjoint comp cyc.toFinset)
    {posA posB : Fin cyc.length} (hLt : posA.val < posB.val)
    {path : List V} (hThrough : IsThroughPath G comp cyc[posA.val] cyc[posB.val] path) :
    path.length - 1 ≤ posB.val - posA.val := by
  have hExt : ∀ (idx : ℕ) (_ : 0 < idx) (hHi : idx + 1 < path.length), path[idx] ∉ cyc := by
    intro idx hLo hHi hIn
    exact Finset.disjoint_left.mp hDisj (hThrough.2.2.2 idx hLo hHi) (List.mem_toFinset.mpr hIn)
  obtain ⟨cycAlt, hAltAnc, hAltLen⟩ :=
    exists_anchoredCycle_replace_linear hAnc hLt posB.isLt hThrough.1 hThrough.2.2.1 hExt
  have hLe := hMax cycAlt hAltAnc
  have := posB.isLt
  omega

local instance (m lo hi idx : ℕ) : Decidable (inOpenCycleArc m lo hi idx) := by
  unfold inOpenCycleArc; infer_instance

/-- Wrap-around segment bound on a longest anchored cycle (`eq:24-case1-short-seg`):
given `idxs = sortedCycleIndices cyc strongSet` with `2 ≤ strongSet.card` (`strongSet ⊆ N_C(comp)`),
and `weakSet ⊆ N_C(comp) \ strongSet`, let `weakWrap` be the vertices of `weakSet` lying in the
wrap-around open segment `(idxs[end], idxs[0])`, `thetaAnc = |{anchorA, anchorB} ∩ strongSet|`,
`phiWrap = |{anchorA, anchorB} ∩ weakWrap|`. Then
`3 + 2 * weakWrap.card ≤ cycleDist cyc.length idxs[end] idxs[0] + thetaAnc + phiWrap`. -/
lemma wrap_segment_bound_of_longest_anchored {G : SimpleGraph V} [DecidableRel G.Adj]
    {anchorA anchorB : V} {cyc : List V} {comp strongSet weakSet : Finset V}
    (hAnc : IsAnchoredCycle G anchorA anchorB cyc)
    (hMax : ∀ other : List V, IsAnchoredCycle G anchorA anchorB other → other.length ≤ cyc.length)
    (hConn : IsConnectedSubgraph G comp) (hDisj : Disjoint comp cyc.toFinset)
    (hStrongSub : strongSet ⊆ openNeighborhood G comp cyc.toFinset) (hStrongGe : 2 ≤ strongSet.card)
    (hWeakSub : weakSet ⊆ openNeighborhood G comp cyc.toFinset) (hSWDisj : Disjoint strongSet weakSet) :
    let idxs := sortedCycleIndices cyc strongSet
    have hPosLen : 0 < idxs.length :=
      lt_of_lt_of_le (Nat.zero_lt_two)
        ((sortedCycleIndices_length hAnc.1.2.1 (Finset.Subset.trans hStrongSub openNeighborhood_subset)).symm ▸ hStrongGe)
    let posHi := idxs[idxs.length - 1]'(Nat.sub_lt hPosLen Nat.zero_lt_one)
    let posLo := idxs[0]'hPosLen
    let weakWrapPos := (Finset.univ : Finset (Fin cyc.length)).filter (fun pos : Fin cyc.length =>
      cyc[pos.val]'pos.isLt ∈ weakSet ∧ inOpenCycleArc cyc.length posHi.val posLo.val pos.val)
    let weakWrapVerts := weakWrapPos.image (fun pos : Fin cyc.length => cyc[pos.val]'pos.isLt)
    3 + 2 * weakWrapPos.card ≤
      cycleDist cyc.length posHi.val posLo.val +
        (({anchorA, anchorB} : Finset V) ∩ strongSet).card +
        (({anchorA, anchorB} : Finset V) ∩ weakWrapVerts).card := by
  intro idxs hPosLen posHi posLo weakWrapPos weakWrapVerts
  have hCycGe := hAnc.1.1
  have hLen : idxs.length = strongSet.card :=
    sortedCycleIndices_length hAnc.1.2.1 (Finset.Subset.trans hStrongSub openNeighborhood_subset)
  have hLoLtHi : posLo.val < posHi.val := by
    refine sortedCycleIndices_getElem_lt hPosLen (Nat.sub_lt hPosLen Nat.zero_lt_one) ?_
    change 0 < idxs.length - 1; omega
  have hStart : cyc[0]'(by omega) = anchorA :=
    isSimplePath_head_getElem ⟨isSimpleCycle_to_path hAnc.1, hAnc.2.1, hAnc.2.2⟩ (by omega)
  have hStop : cyc[cyc.length - 1]'(by omega) = anchorB :=
    isSimplePath_end_getElem ⟨isSimpleCycle_to_path hAnc.1, hAnc.2.1, hAnc.2.2⟩ (by omega)
  have hAncNe : anchorA ≠ anchorB := by
    intro hEq
    have hGetEq : cyc[0]'(by omega) = cyc[cyc.length - 1]'(by omega) := hStart.trans (hEq.trans hStop.symm)
    have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hGetEq
    omega
  -- Helper: any two positions `p < q` on `cyc` both in `N_C(comp)` have `2 ≤ q - p`!
  have hGapGePair : ∀ (p q : Fin cyc.length), p.val < q.val →
      cyc[p.val] ∈ openNeighborhood G comp cyc.toFinset →
      cyc[q.val] ∈ openNeighborhood G comp cyc.toFinset →
      2 ≤ q.val - p.val := by
    intro p q hLt hp hq
    obtain ⟨_, xA, hxA, hAdjA⟩ := mem_openNeighborhood.mp hp
    obtain ⟨_, xB, hxB, hAdjB⟩ := mem_openNeighborhood.mp hq
    obtain ⟨corePath, hCoreSub, hCoreHead, hCoreEnd⟩ := hConn.2 xA hxA xB hxB
    have hPNeQ : cyc[p.val] ≠ cyc[q.val] := fun hEq =>
      Nat.ne_of_lt hLt ((List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hEq)
    have hPNot : cyc[p.val] ∉ corePath := fun hIn =>
      Finset.disjoint_left.mp hDisj (hCoreSub.2 _ hIn) (List.mem_toFinset.mpr (List.getElem_mem p.isLt))
    have hQNot : cyc[q.val] ∉ corePath := fun hIn =>
      Finset.disjoint_left.mp hDisj (hCoreSub.2 _ hIn) (List.mem_toFinset.mpr (List.getElem_mem q.isLt))
    have hCons := isSimplePathBetween_cons ⟨hCoreSub.1, hCoreHead, hCoreEnd⟩ (SimpleGraph.Adj.symm hAdjA) hPNot
    have hFull := isSimplePathBetween_append_tail hCons
      (isSimplePathBetween_pair hAdjB) (by
        intro v hvL hvR
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hvR
        rcases hvR with rfl | rfl
        · rfl
        · rcases List.mem_cons.mp hvL with hEq | hIn
          · exact absurd hEq.symm hPNeQ
          · exact absurd hIn hQNot)
    have hCorePos := isSimplePath_length_pos hCoreSub.1
    have hThrough : IsThroughPath G comp cyc[p.val] cyc[q.val]
        ((cyc[p.val] :: corePath) ++ [xB, cyc[q.val]].tail) := by
      refine ⟨hFull, hPNeQ, by simp; omega, ?_⟩
      intro k hkLo hkHi
      simp only [List.tail_cons, List.length_append, List.length_cons, List.length_nil] at hkHi
      have hInL : k < (cyc[p.val] :: corePath).length := by simp; omega
      rw [List.getElem_append_left hInL]
      cases k with
      | zero => omega
      | succ m =>
        simp only [List.getElem_cons_succ]
        exact hCoreSub.2 _ (List.getElem_mem _)
    have hLe := linear_dist_ge_through_of_longest_anchored hAnc hMax hDisj hLt hThrough
    simp only [List.tail_cons, List.length_append, List.length_cons, List.length_nil] at hLe
    omega
  -- Helper: given a set `S` of positions inside `[lo, hi]` with pairwise gaps ≥ 2
  have hLinearSpacing : ∀ (cnt : ℕ) (S : Finset ℕ) (lo hi : ℕ),
      S.card = cnt → (∀ a ∈ S, lo ≤ a ∧ a ≤ hi) →
      (∀ a ∈ S, ∀ b ∈ S, a < b → 2 ≤ b - a) →
      2 * cnt ≤ hi - lo + 2 := by
    intro cnt
    induction cnt with
    | zero => intro _ _ _ _ _ _; omega
    | succ k ih =>
      intro S lo hi hCnt hBounds hGap
      by_cases hkEmpty : k = 0
      · subst hkEmpty
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have := hBounds a ha
        omega
      · have hSNe : S.Nonempty := Finset.card_pos.mp (by omega)
        let m := S.max' hSNe
        have hmMem : m ∈ S := Finset.max'_mem S hSNe
        have hmLe : m ≤ hi := (hBounds m hmMem).2
        let S' := S.erase m
        have hS'Card : S'.card = k := by rw [Finset.card_erase_of_mem hmMem]; omega
        have hS'Ne : S'.Nonempty := Finset.card_pos.mp (by omega)
        let mBack := S'.max' hS'Ne
        have hmBackMem : mBack ∈ S' := Finset.max'_mem S' hS'Ne
        have hmBackGe : lo ≤ mBack := (hBounds mBack (Finset.mem_of_mem_erase hmBackMem)).1
        have hmBackLt : mBack < m :=
          lt_of_le_of_ne (Finset.le_max' S mBack (Finset.mem_of_mem_erase hmBackMem))
            (Finset.mem_erase.mp hmBackMem).1
        have hGapM : 2 ≤ m - mBack := hGap mBack (Finset.mem_of_mem_erase hmBackMem) m hmMem hmBackLt
        have hIH := ih S' lo mBack hS'Card
          (fun a ha => ⟨(hBounds a (Finset.mem_of_mem_erase ha)).1, Finset.le_max' S' a ha⟩)
          (fun a ha b hb hLt => hGap a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hLt)
        omega
  -- Split `weakWrapPos` into left (`pos < posLo`) and right (`posHi < pos`)
  let leftPos := weakWrapPos.filter (fun pos : Fin cyc.length => pos.val < posLo.val)
  let rightPos := weakWrapPos.filter (fun pos : Fin cyc.length => posHi.val < pos.val)
  have hSplitDisj : Disjoint leftPos rightPos := by
    rw [Finset.disjoint_left]
    intro p hpL hpR
    have hA := (Finset.mem_filter.mp hpL).2
    have hB := (Finset.mem_filter.mp hpR).2
    omega
  have hSplitUnion : leftPos ∪ rightPos = weakWrapPos := by
    ext p
    simp only [leftPos, rightPos, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hW, _⟩ | ⟨hW, _⟩) <;> exact hW
    · intro hW
      have hOpen := (Finset.mem_filter.mp hW).2.2
      unfold inOpenCycleArc cycleDist at hOpen
      have hpLt := p.isLt; have hHiLt := posHi.isLt; have hLoLt := posLo.isLt
      have hOr : p.val < posLo.val ∨ posHi.val < p.val := by
        split_ifs at hOpen <;> omega
      rcases hOr with hL | hR
      · exact Or.inl ⟨hW, hL⟩
      · exact Or.inr ⟨hW, hR⟩
  have hCardSplit : weakWrapPos.card = leftPos.card + rightPos.card := by
    rw [← hSplitUnion, Finset.card_union_of_disjoint hSplitDisj]
  -- Left bound: `2 * leftPos.card + (if anchorA ∈ strongSet ∪ weakWrapVerts then 0 else 1) ≤ posLo.val`
  have hLeftBound : 2 * leftPos.card +
      (if anchorA ∈ strongSet ∨ anchorA ∈ weakWrapVerts then 0 else 1) ≤ posLo.val := by
    let leftNums := insert posLo.val (leftPos.image Fin.val)
    have hLoNotImg : posLo.val ∉ leftPos.image Fin.val := by
      intro hIn
      obtain ⟨p, hp, hEq⟩ := Finset.mem_image.mp hIn
      have := (Finset.mem_filter.mp hp).2
      omega
    have hLeftCard : leftNums.card = leftPos.card + 1 := by
      rw [Finset.card_insert_of_notMem hLoNotImg, Finset.card_image_of_injective _ Fin.val_injective]
    let loStart := if anchorA ∈ strongSet ∨ anchorA ∈ weakWrapVerts then 0 else 1
    have hBounds : ∀ a ∈ leftNums, loStart ≤ a ∧ a ≤ posLo.val := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | haImg
      · refine ⟨?_, le_rfl⟩
        dsimp only [loStart]
        split_ifs with hIn
        · exact Nat.zero_le _
        · by_contra hNot
          have hOrigin : posLo.val = 0 := by omega
          apply hIn; left
          have hMemS : cyc[posLo.val] ∈ strongSet :=
            sortedCycleIndices_mem.mp (List.getElem_mem hPosLen)
          have hEqA : cyc[posLo.val] = anchorA := by
            trans (cyc[0]'(by omega))
            · congr 1
            · exact hStart
          rwa [← hEqA]
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp haImg
        have hpLt := (Finset.mem_filter.mp hp).2
        refine ⟨?_, le_of_lt hpLt⟩
        dsimp only [loStart]
        split_ifs with hIn
        · exact Nat.zero_le _
        · by_contra hNot
          have hOrigin : p.val = 0 := by omega
          apply hIn; right
          have hEqA : cyc[p.val] = anchorA := by
            trans (cyc[0]'(by omega))
            · congr 1
            · exact hStart
          rw [← hEqA]
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1
    have hGaps : ∀ a ∈ leftNums, ∀ b ∈ leftNums, a < b → 2 ≤ b - a := by
      intro a ha b hb hLt
      have hLift : ∀ x ∈ leftNums, ∃ q : Fin cyc.length, q.val = x ∧
          cyc[q.val] ∈ openNeighborhood G comp cyc.toFinset := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxImg
        · exact ⟨posLo, rfl, hStrongSub (sortedCycleIndices_mem.mp (List.getElem_mem hPosLen))⟩
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxImg
          exact ⟨p, rfl, hWeakSub (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1⟩
      obtain ⟨qA, rfl, hqA⟩ := hLift a ha
      obtain ⟨qB, rfl, hqB⟩ := hLift b hb
      exact hGapGePair qA qB hLt hqA hqB
    have hLoLe : loStart ≤ posLo.val := (hBounds posLo.val (Finset.mem_insert_self _ _)).1
    have hSp := hLinearSpacing leftNums.card leftNums loStart posLo.val rfl hBounds hGaps
    rw [hLeftCard] at hSp
    dsimp only [loStart] at hSp hLoLe
    split_ifs at hSp hLoLe ⊢ <;> omega
  -- Right bound: `2 * rightPos.card + (if anchorB ∈ strongSet ∪ weakWrapVerts then 0 else 1) ≤ cyc.length - 1 - posHi.val`
  have hRightBound : 2 * rightPos.card +
      (if anchorB ∈ strongSet ∨ anchorB ∈ weakWrapVerts then 0 else 1) ≤
      cyc.length - 1 - posHi.val := by
    let rightNums := insert posHi.val (rightPos.image Fin.val)
    have hHiNotImg : posHi.val ∉ rightPos.image Fin.val := by
      intro hIn
      obtain ⟨p, hp, hEq⟩ := Finset.mem_image.mp hIn
      have := (Finset.mem_filter.mp hp).2
      omega
    have hRightCard : rightNums.card = rightPos.card + 1 := by
      rw [Finset.card_insert_of_notMem hHiNotImg, Finset.card_image_of_injective _ Fin.val_injective]
    let hiEnd := if anchorB ∈ strongSet ∨ anchorB ∈ weakWrapVerts then cyc.length - 1 else cyc.length - 2
    have hBounds : ∀ a ∈ rightNums, posHi.val ≤ a ∧ a ≤ hiEnd := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | haImg
      · refine ⟨le_rfl, ?_⟩
        dsimp only [hiEnd]
        split_ifs with hIn
        · have := posHi.isLt; omega
        · by_contra hNot
          have hAtEnd : posHi.val = cyc.length - 1 := by have := posHi.isLt; omega
          apply hIn; left
          have hMemS : cyc[posHi.val] ∈ strongSet :=
            sortedCycleIndices_mem.mp (List.getElem_mem (Nat.sub_lt hPosLen Nat.zero_lt_one))
          have hEqB : cyc[posHi.val] = anchorB := by
            trans (cyc[cyc.length - 1]'(by omega))
            · congr 1
            · exact hStop
          rwa [← hEqB]
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp haImg
        have hpGt := (Finset.mem_filter.mp hp).2
        refine ⟨le_of_lt hpGt, ?_⟩
        dsimp only [hiEnd]
        split_ifs with hIn
        · have := p.isLt; omega
        · by_contra hNot
          have hAtEnd : p.val = cyc.length - 1 := by have := p.isLt; omega
          apply hIn; right
          have hEqB : cyc[p.val] = anchorB := by
            trans (cyc[cyc.length - 1]'(by omega))
            · congr 1
            · exact hStop
          rw [← hEqB]
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1
    have hGaps : ∀ a ∈ rightNums, ∀ b ∈ rightNums, a < b → 2 ≤ b - a := by
      intro a ha b hb hLt
      have hLift : ∀ x ∈ rightNums, ∃ q : Fin cyc.length, q.val = x ∧
          cyc[q.val] ∈ openNeighborhood G comp cyc.toFinset := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxImg
        · exact ⟨posHi, rfl, hStrongSub (sortedCycleIndices_mem.mp
            (List.getElem_mem (Nat.sub_lt hPosLen Nat.zero_lt_one)))⟩
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxImg
          exact ⟨p, rfl, hWeakSub (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1⟩
      obtain ⟨qA, rfl, hqA⟩ := hLift a ha
      obtain ⟨qB, rfl, hqB⟩ := hLift b hb
      exact hGapGePair qA qB hLt hqA hqB
    have hHiLe : posHi.val ≤ hiEnd := (hBounds posHi.val (Finset.mem_insert_self _ _)).2
    have hSp := hLinearSpacing rightNums.card rightNums posHi.val hiEnd rfl hBounds hGaps
    rw [hRightCard] at hSp
    dsimp only [hiEnd] at hSp hHiLe
    have := posHi.isLt
    split_ifs at hSp hHiLe ⊢ <;> omega
  -- Combine left, right, and the indicator sum for `{anchorA, anchorB}`
  have hDistWrap : cycleDist cyc.length posHi.val posLo.val =
      (cyc.length - 1 - posHi.val) + 1 + posLo.val := by
    unfold cycleDist
    have hNotLe : ¬ posHi.val ≤ posLo.val := by omega
    have := posHi.isLt
    simp [hNotLe]; omega
  have hDisjSWWrap : Disjoint strongSet weakWrapVerts := by
    rw [Finset.disjoint_left]
    intro v hvS hvW
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hvW
    exact Finset.disjoint_left.mp hSWDisj hvS (Finset.mem_filter.mp hp).2.1
  have hCardAnc : (({anchorA, anchorB} : Finset V) ∩ strongSet).card +
      (({anchorA, anchorB} : Finset V) ∩ weakWrapVerts).card =
      (if anchorA ∈ strongSet ∨ anchorA ∈ weakWrapVerts then 1 else 0) +
      (if anchorB ∈ strongSet ∨ anchorB ∈ weakWrapVerts then 1 else 0) := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hDisjSWWrap)),
      ← Finset.inter_union_distrib_left]
    have hInterEq : ({anchorA, anchorB} : Finset V) ∩ (strongSet ∪ weakWrapVerts) =
        (if anchorA ∈ strongSet ∪ weakWrapVerts then {anchorA} else ∅) ∪
        (if anchorB ∈ strongSet ∪ weakWrapVerts then {anchorB} else ∅) := by
      ext v
      by_cases hA : anchorA ∈ strongSet ∪ weakWrapVerts <;>
        by_cases hB : anchorB ∈ strongSet ∪ weakWrapVerts <;>
        simp only [hA, hB, ↓reduceIte, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton, Finset.notMem_empty, Finset.mem_union]
      · exact ⟨fun h => h.1, fun h => ⟨h, h.elim (fun he => he ▸ Finset.mem_union.mp hA)
          (fun he => he ▸ Finset.mem_union.mp hB)⟩⟩
      · simp only [or_false]
        exact ⟨fun ⟨hOr, hU⟩ => hOr.elim id (fun h => absurd (h ▸ Finset.mem_union.mpr hU) hB),
          fun h => ⟨Or.inl h, h ▸ Finset.mem_union.mp hA⟩⟩
      · simp only [false_or]
        exact ⟨fun ⟨hOr, hU⟩ => hOr.elim (fun h => absurd (h ▸ Finset.mem_union.mpr hU) hA) id,
          fun h => ⟨Or.inr h, h ▸ Finset.mem_union.mp hB⟩⟩
      · simp only [or_self]
        exact ⟨fun ⟨hOr, hU⟩ => hOr.elim (fun h => absurd (h ▸ Finset.mem_union.mpr hU) hA)
          (fun h => absurd (h ▸ Finset.mem_union.mpr hU) hB), False.elim⟩
    rw [hInterEq, Finset.card_union_of_disjoint]
    · simp only [Finset.mem_union]
      split_ifs <;> simp
    · split_ifs <;> simp [hAncNe]
  have hSplitAll : 2 * weakWrapPos.card = 2 * leftPos.card + 2 * rightPos.card := by omega
  split_ifs at hLeftBound hRightBound hCardAnc <;> omega

/-- Induced subgraph of `G` on the subtype `{v : V // v ∈ sub}`. -/
def inducedGraph (G : SimpleGraph V) (sub : Finset V) : SimpleGraph {v : V // v ∈ sub} where
  Adj a b := G.Adj a.val b.val
  symm := ⟨fun _ _ h => SimpleGraph.Adj.symm h⟩
  loopless := ⟨fun a h => G.loopless.irrefl a.val h⟩

lemma degree_inducedGraph (G : SimpleGraph V) [DecidableRel G.Adj] (sub : Finset V)
    [DecidableRel (inducedGraph G sub).Adj] (v : {x : V // x ∈ sub}) :
    (inducedGraph G sub).degree v = degIn G sub v.val := by
  rw [← (inducedGraph G sub).card_neighborFinset_eq_degree]
  unfold degIn
  refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact mem_neighborsIn.mpr ⟨w.property, hw⟩
  · intro _ _ _ _ hEq; exact Subtype.ext hEq
  · intro w hw
    rw [mem_neighborsIn] at hw
    exact ⟨⟨w, hw.1⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw.2, rfl⟩

lemma isVertexConnected_induced_of_subgraph {G : SimpleGraph V} {sub : Finset V} {conn : ℕ}
    (hConn : IsVertexConnectedSubgraph G sub conn) :
    IsVertexConnected (inducedGraph G sub) conn := by
  refine ⟨by simpa [Fintype.card_coe] using hConn.1, fun cut hCut => ?_⟩
  let cutV : Finset V := cut.image Subtype.val
  have hCutCard : cutV.card < conn := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hCut
  have hSubConn := hConn.2 cutV hCutCard
  refine ⟨?_, fun a ha b hb => ?_⟩
  · obtain ⟨w, hw⟩ := hSubConn.1
    rw [Finset.mem_sdiff] at hw
    refine ⟨⟨w, hw.1⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hIn =>
      hw.2 (Finset.mem_image_of_mem _ hIn)⟩⟩
  · rw [Finset.mem_sdiff] at ha hb
    have haMem : a.val ∈ sub \ cutV := Finset.mem_sdiff.mpr ⟨a.property, fun hIn => by
      obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp hIn
      exact ha.2 (Subtype.ext hEq ▸ hx)⟩
    have hbMem : b.val ∈ sub \ cutV := Finset.mem_sdiff.mpr ⟨b.property, fun hIn => by
      obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp hIn
      exact hb.2 (Subtype.ext hEq ▸ hx)⟩
    obtain ⟨path, hPath, hH, hE⟩ := hSubConn.2 a.val haMem b.val hbMem
    have hInSub : ∀ v ∈ path, v ∈ sub := fun v hv => (Finset.mem_sdiff.mp (hPath.2 v hv)).1
    let lifted : List {v : V // v ∈ sub} := path.attach.map (fun x => ⟨x.val, hInSub x.val x.property⟩)
    have hLiftLen : lifted.length = path.length := by simp [lifted]
    have hLiftGet : ∀ (k : ℕ) (hk : k < lifted.length),
        (lifted[k]'hk).val = path[k]'(by omega) := by
      intro k hk; simp [lifted]
    have hLiftPath : IsSimplePath (inducedGraph G sub) lifted := by
      refine ⟨by intro hNil; have := isSimplePath_length_pos hPath.1; rw [hNil] at hLiftLen; simp at hLiftLen; omega,
        ?_, fun idx hIdx => ?_⟩
      · rw [List.nodup_iff_injective_getElem]
        intro i j hEq
        have hVal : path[i.val]'(by omega) = path[j.val]'(by omega) := by
          rw [← hLiftGet i.val i.isLt, ← hLiftGet j.val j.isLt]
          exact congrArg Subtype.val hEq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hPath.1.2.1).mp hVal)
      · change G.Adj (lifted[idx]'(by omega)).val (lifted[idx + 1]'hIdx).val
        rw [hLiftGet idx (by omega), hLiftGet (idx + 1) hIdx]
        exact hPath.1.2.2 idx (by omega)
    refine ⟨lifted, ⟨hLiftPath, fun x hx => ?_⟩, ?_, ?_⟩
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hInCut => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have hNotCutV := (Finset.mem_sdiff.mp (hPath.2 _ (List.getElem_mem (by omega : k < path.length)))).2
      rw [← hLiftGet k hk] at hNotCutV
      exact hNotCutV (Finset.mem_image_of_mem _ hInCut)
    · have hPos : 0 < lifted.length := by have := isSimplePath_length_pos hPath.1; omega
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hPos]
      congr 1; apply Subtype.ext
      rw [hLiftGet 0 hPos]
      exact isSimplePath_head_getElem ⟨hPath.1, hH, hE⟩ (by omega)
    · have hPos : 0 < lifted.length := by have := isSimplePath_length_pos hPath.1; omega
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      congr 1; apply Subtype.ext
      rw [hLiftGet (lifted.length - 1) (by omega)]
      have hEqIdx : lifted.length - 1 = path.length - 1 := by omega
      simpa only [hEqIdx] using isSimplePath_end_getElem ⟨hPath.1, hH, hE⟩ (by omega)

/-- Deleting a component `comp` of `G - V(cyc)` from a biconnected graph `G` leaves a biconnected
induced subgraph `G[V \ comp]` (used in `thm:24` Case 1). -/
lemma isVertexConnected_sdiff_comp {G : SimpleGraph V} {cyc : List V} {comp : Finset V}
    (hBi : IsVertexConnected G 2) (hCyc : IsSimpleCycle G cyc)
    (hComp : IsComponentOf G (Finset.univ \ cyc.toFinset) comp) :
    IsVertexConnectedSubgraph G (Finset.univ \ comp) 2 := by
  have hCycSub : cyc.toFinset ⊆ Finset.univ \ comp := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hIn => ?_⟩
    exact (Finset.mem_sdiff.mp (hComp.1 hIn)).2 hv
  have hCardGe : 3 ≤ (Finset.univ \ comp).card := by
    calc
      3 ≤ cyc.length := hCyc.1
      _ = cyc.toFinset.card := (List.toFinset_card_of_nodup hCyc.2.1).symm
      _ ≤ (Finset.univ \ comp).card := Finset.card_le_card hCycSub
  -- Cycle minus any single vertex is connected!
  have hCycEraseConn : ∀ cut : Finset V, cut.card < 2 →
      IsConnectedSubgraph G (cyc.toFinset \ cut) := by
    intro cut hCut
    have hCardPos : 2 ≤ (cyc.toFinset \ cut).card := by
      have := Finset.card_sdiff_add_card_inter cyc.toFinset cut
      have := Finset.card_le_card (Finset.inter_subset_right : cyc.toFinset ∩ cut ⊆ cut)
      have hCL : cyc.toFinset.card = cyc.length := List.toFinset_card_of_nodup hCyc.2.1
      have := hCyc.1
      omega
    refine ⟨Finset.card_pos.mp (by omega), fun u hu v hv => ?_⟩
    rw [Finset.mem_sdiff] at hu hv
    obtain ⟨pU, hpU, hEqU⟩ := List.getElem_of_mem (List.mem_toFinset.mp hu.1)
    obtain ⟨pV, hpV, hEqV⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv.1)
    by_cases hEq : u = v
    · subst hEq
      exact ⟨[u], ⟨isSimplePath_singleton G u, fun w hw => by
        simpa [List.mem_singleton.mp hw] using Finset.mem_sdiff.mpr hu⟩, rfl, rfl⟩
    · have hpNe : pU ≠ pV := fun h => hEq (hEqU.symm.trans (by simp [h, hEqV]))
      -- One of the two arcs `cycleArc cyc pU pV` or `(cycleArc cyc pV pU).reverse` avoids `cut`!
      by_cases hCutA : ∀ w ∈ cycleArc cyc pU pV, w ∉ cut
      · have hArc := isSimplePathBetween_cycleArc hCyc hpU hpV
        rw [hEqU, hEqV] at hArc
        exact ⟨cycleArc cyc pU pV, ⟨hArc.1, fun w hw =>
          Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (cycleArc_mem hw), hCutA w hw⟩⟩,
          hArc.2.1, hArc.2.2⟩
      · push Not at hCutA
        obtain ⟨z, hzArc, hzCut⟩ := hCutA
        have hCutCardEq : cut.card = 1 := by
          have := Finset.card_pos.mpr ⟨z, hzCut⟩; omega
        obtain ⟨cV, rfl⟩ := Finset.card_eq_one.mp hCutCardEq
        have hzEq : z = cV := Finset.mem_singleton.mp hzCut
        subst hzEq
        have hArc := isSimplePathBetween_reverse (isSimplePathBetween_cycleArc hCyc hpV hpU)
        rw [hEqU, hEqV] at hArc
        refine ⟨(cycleArc cyc pV pU).reverse, ⟨hArc.1, fun w hw => ?_⟩, hArc.2.1, hArc.2.2⟩
        have hwArc := List.mem_reverse.mp hw
        refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (cycleArc_mem hwArc), ?_⟩
        intro hwC
        have hwEq : w = z := Finset.mem_singleton.mp hwC
        subst hwEq
        -- `z` lies on both `cycleArc cyc pU pV` and `cycleArc cyc pV pU`, so `z ∈ {u, v}`!
        obtain ⟨jA, hjA, hzjA⟩ := List.getElem_of_mem hzArc
        obtain ⟨jB, hjB, hzjB⟩ := List.getElem_of_mem hwArc
        rw [cycleArc_getElem hpU hpV hjA] at hzjA
        rw [cycleArc_getElem hpV hpU hjB] at hzjB
        have hLenA := cycleArc_length hpU hpV
        have hLenB := cycleArc_length hpV hpU
        have hSum := cycleDist_add_symm hpU hpV hpNe
        have hIdxEq := (List.Nodup.getElem_inj_iff hCyc.2.1).mp (hzjA.trans hzjB.symm)
        have hOriginOrEnd : jA = 0 ∨ jA = cycleDist cyc.length pU pV := by
          by_contra hBetween
          push Not at hBetween
          unfold cycleDist at hLenA hLenB hSum hBetween
          have hCL := hCyc.1
          -- `(jA + pU) % m = (jB + pV) % m` with `0 < jA < d(pU, pV)` and `0 ≤ jB ≤ d(pV, pU)` is impossible
          have hModA : (jA + pU) % cyc.length =
              if jA + pU < cyc.length then jA + pU else jA + pU - cyc.length := by
            split_ifs with hLt
            · exact Nat.mod_eq_of_lt hLt
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by split_ifs at hLenA <;> omega)]
          have hModB : (jB + pV) % cyc.length =
              if jB + pV < cyc.length then jB + pV else jB + pV - cyc.length := by
            split_ifs with hLt
            · exact Nat.mod_eq_of_lt hLt
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by split_ifs at hLenB <;> omega)]
          rw [hModA, hModB] at hIdxEq
          split_ifs at hLenA hLenB hSum hBetween hIdxEq <;> omega
        rcases hOriginOrEnd with rfl | hAtEnd
        · simp only [Nat.zero_add, Nat.mod_eq_of_lt hpU] at hzjA
          exact hu.2 (Finset.mem_singleton.mpr (hEqU.symm.trans hzjA))
        · have hModEnd : (cycleDist cyc.length pU pV + pU) % cyc.length = pV := by
            unfold cycleDist
            split_ifs with hLe
            · have : pV - pU + pU = pV := by omega
              rw [this, Nat.mod_eq_of_lt hpV]
            · have : cyc.length - pU + pV + pU = cyc.length + pV := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hpV]
          rw [hAtEnd] at hzjA
          have hWEqV : cyc[pV]'hpV = w := by simpa [hModEnd] using hzjA
          exact hv.2 (Finset.mem_singleton.mpr (hEqV.symm.trans hWEqV))
  refine ⟨by omega, fun cut hCut => ?_⟩
  have hCycC := hCycEraseConn cut hCut
  obtain ⟨anchorC, hAnchorC⟩ := hCycC.1
  have hAnchorIn : anchorC ∈ (Finset.univ \ comp) \ cut := by
    rw [Finset.mem_sdiff] at hAnchorC ⊢
    exact ⟨hCycSub hAnchorC.1, hAnchorC.2⟩
  refine ⟨⟨anchorC, hAnchorIn⟩, fun u hu v hv => ?_⟩
  -- Every vertex `w ∈ (univ \ comp) \ cut` connects to `cyc.toFinset \ cut` inside `(univ \ comp) \ cut`!
  have hReachCyc : ∀ w ∈ (Finset.univ \ comp) \ cut,
      ∃ c ∈ cyc.toFinset \ cut, ∃ p : List V,
        PathInSubgraph G ((Finset.univ \ comp) \ cut) p ∧ p.head? = some w ∧ p.getLast? = some c := by
    intro w hw
    rw [Finset.mem_sdiff, Finset.mem_sdiff] at hw
    by_cases hwC : w ∈ cyc.toFinset
    · exact ⟨w, Finset.mem_sdiff.mpr ⟨hwC, hw.2⟩, [w],
        ⟨isSimplePath_singleton G w, fun z hz => by
          simpa [List.mem_singleton.mp hz] using
            Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr hw.1, hw.2⟩⟩, rfl, rfl⟩
    · -- `w` is outside `cyc` and outside `comp`, so `componentOf (univ \ cyc) w` is disjoint from `comp`!
      have hGConn := hBi.2 cut hCut
      obtain ⟨p, hp, hH, hE⟩ := hGConn.2 w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw.2⟩)
        anchorC (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hAnchorC).2⟩)
      have hHitEx : ∃ k : ℕ, ∃ hk : k < p.length, p[k]'hk ∈ cyc.toFinset := by
        have hPos := isSimplePath_length_pos hp.1
        exact ⟨p.length - 1, by omega, by
          rw [isSimplePath_end_getElem ⟨hp.1, hH, hE⟩ hPos]
          exact (Finset.mem_sdiff.mp hAnchorC).1⟩
      let hit := Nat.find hHitEx
      obtain ⟨hHitLt, hHitCyc⟩ := Nat.find_spec hHitEx
      let seg := subpath p 0 hit
      have hSeg := isSimplePathBetween_subpath hp.1 (Nat.zero_le hit) hHitLt
      have hSegLen : seg.length = hit + 1 := by simpa [seg] using subpath_length (Nat.zero_le hit) hHitLt
      have hPStart : p[0]'(by omega) = w := isSimplePath_head_getElem ⟨hp.1, hH, hE⟩ (by omega)
      -- Every vertex of `seg` before `hit` lies in `componentOf (univ \ cyc) w`, hence `∉ comp`!
      have hNotComp : ∀ (k : ℕ) (hk : k < seg.length), seg[k]'hk ∉ comp := by
        intro k hk
        have hGet : seg[k]'hk = p[k]'(by omega) := by
          simpa [seg] using subpath_getElem (path := p) (lo := 0) (hi := hit) (idx := k)
            (by simpa [seg] using hk)
        rw [hGet]
        by_cases hkEnd : k = hit
        · subst hkEnd
          intro hIn; exact (Finset.mem_sdiff.mp (hComp.1 hIn)).2 hHitCyc
        · -- Induct from `0` to `k` showing `p[j] ∉ comp`!
          have hWalkNot : ∀ (j : ℕ) (hj : j < hit), p[j]'(by omega) ∉ comp := by
            intro j
            induction j with
            | zero => intro _; rw [hPStart]; exact hw.1.2
            | succ m ih =>
              intro hm hIn
              have hPredNot := ih (by omega)
              have hPredNotCyc : p[m]'(by omega) ∉ cyc.toFinset :=
                fun hC => Nat.find_min hHitEx (by omega) ⟨by omega, hC⟩
              exact hPredNot (hComp.2.2 _ hIn _
                (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hPredNotCyc⟩)
                (SimpleGraph.Adj.symm (hp.1.2.2 m (by omega))))
          exact hWalkNot k (by omega)
      refine ⟨p[hit]'hHitLt,
        Finset.mem_sdiff.mpr ⟨hHitCyc, (Finset.mem_sdiff.mp (hp.2 _ (List.getElem_mem hHitLt))).2⟩,
        seg, ⟨hSeg.1, fun z hz => ?_⟩, by simpa [hPStart] using hSeg.2.1, hSeg.2.2⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNotComp k hk⟩,
        (Finset.mem_sdiff.mp (hp.2 _ (subpath_mem (List.getElem_mem hk)))).2⟩
  obtain ⟨cU, hcU, pU, hpU, hHU, hEU⟩ := hReachCyc u hu
  obtain ⟨cV, hcV, pV, hpV, hHV, hEV⟩ := hReachCyc v hv
  obtain ⟨pM, hpM, hHM, hEM⟩ := hCycC.2 cU hcU cV hcV
  obtain ⟨pUM, hpUM, hSubUM⟩ := exists_simplePath_trans ⟨hpU.1, hHU, hEU⟩ ⟨hpM.1, hHM, hEM⟩
  obtain ⟨pAll, hpAll, hSubAll⟩ :=
    exists_simplePath_trans hpUM (isSimplePathBetween_reverse ⟨hpV.1, hHV, hEV⟩)
  refine ⟨pAll, ⟨hpAll.1, fun z hz => ?_⟩, hpAll.2.1, hpAll.2.2⟩
  rcases hSubAll z hz with hzUM | hzV
  · rcases hSubUM z hzUM with hzU | hzM
    · exact hpU.2 z hzU
    · have hzC := Finset.mem_sdiff.mp (hpM.2 z hzM)
      exact Finset.mem_sdiff.mpr ⟨hCycSub hzC.1, hzC.2⟩
  · exact hpV.2 z (List.mem_reverse.mp hzV)

/-- Auxiliary bridge graph `G[sub ∪ {uA, uB}] + uA uB` on the subtype
`{v : V // v ∈ insert uA (insert uB sub)}`. -/
def auxBridgeGraph (G : SimpleGraph V) (sub : Finset V) (uA uB : V) :
    SimpleGraph {v : V // v ∈ insert uA (insert uB sub)} where
  Adj a b := G.Adj a.val b.val ∨
    (a.val ≠ b.val ∧ ((a.val = uA ∧ b.val = uB) ∨ (a.val = uB ∧ b.val = uA)))
  symm := ⟨fun _ _ h => by
    rcases h with hG | ⟨hNe, ⟨hA, hB⟩ | ⟨hA, hB⟩⟩
    · exact Or.inl (SimpleGraph.Adj.symm hG)
    · exact Or.inr ⟨hNe.symm, Or.inr ⟨hB, hA⟩⟩
    · exact Or.inr ⟨hNe.symm, Or.inl ⟨hB, hA⟩⟩⟩
  loopless := ⟨fun a h => by
    rcases h with hG | ⟨hNe, _⟩
    · exact G.loopless.irrefl a.val hG
    · exact hNe rfl⟩

lemma degree_auxBridgeGraph_inner (G : SimpleGraph V) [DecidableRel G.Adj]
    {sub : Finset V} {uA uB : V} (huA : uA ∉ sub) (huB : uB ∉ sub)
    [DecidableRel (auxBridgeGraph G sub uA uB).Adj] {v : V} (hv : v ∈ sub) :
    (auxBridgeGraph G sub uA uB).degree
      ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)⟩ =
    degIn G (insert uA (insert uB sub)) v := by
  rw [← (auxBridgeGraph G sub uA uB).card_neighborFinset_eq_degree]
  unfold degIn
  have hvNeA : v ≠ uA := fun h => huA (h ▸ hv)
  have hvNeB : v ≠ uB := fun h => huB (h ▸ hv)
  refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rcases hw with hG | ⟨_, ⟨hEq, _⟩ | ⟨hEq, _⟩⟩
    · exact mem_neighborsIn.mpr ⟨w.property, hG⟩
    · exact absurd hEq hvNeA
    · exact absurd hEq hvNeB
  · intro _ _ _ _ hEq; exact Subtype.ext hEq
  · intro w hw
    rw [mem_neighborsIn] at hw
    exact ⟨⟨w, hw.1⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr (Or.inl hw.2), rfl⟩

lemma through_path_of_auxBridgeGraph {G : SimpleGraph V} {sub : Finset V} {uA uB : V}
    (hNe : uA ≠ uB)
    {path : List {v : V // v ∈ insert uA (insert uB sub)}}
    (hPath : IsSimplePathBetween (auxBridgeGraph G sub uA uB)
      ⟨uA, Finset.mem_insert_self _ _⟩
      ⟨uB, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩ path)
    (hLen : 3 ≤ path.length) :
    IsThroughPath G sub uA uB (path.map Subtype.val) := by
  have hStart : path[0]'(by omega) = ⟨uA, Finset.mem_insert_self _ _⟩ :=
    isSimplePath_head_getElem hPath (by omega)
  have hStop : path[path.length - 1]'(by omega) =
      ⟨uB, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩ :=
    isSimplePath_end_getElem hPath (by omega)
  have hInnerInSub : ∀ (k : ℕ) (_ : 0 < k) (hHi : k + 1 < path.length),
      (path[k]'(by omega)).val ∈ sub := by
    intro k hLo hHi
    have hMem := (path[k]'(by omega)).property
    rcases Finset.mem_insert.mp hMem with hEqA | hRest
    · exfalso
      have hSubEq : path[k]'(by omega) = path[0]'(by omega) :=
        Subtype.ext (hEqA.trans (congrArg Subtype.val hStart).symm)
      have := (List.Nodup.getElem_inj_iff hPath.1.2.1).mp hSubEq
      omega
    · rcases Finset.mem_insert.mp hRest with hEqB | hInSub
      · exfalso
        have hSubEq : path[k]'(by omega) = path[path.length - 1]'(by omega) :=
          Subtype.ext (hEqB.trans (congrArg Subtype.val hStop).symm)
        have := (List.Nodup.getElem_inj_iff hPath.1.2.1).mp hSubEq
        omega
      · exact hInSub
  have hMapPath : IsSimplePathBetween G uA uB (path.map Subtype.val) := by
    refine ⟨⟨by simp [hPath.1.1], hPath.1.2.1.map Subtype.val_injective, ?_⟩, ?_, ?_⟩
    · intro idx hIdx
      rw [List.length_map] at hIdx
      rw [List.getElem_map, List.getElem_map]
      rcases hPath.1.2.2 idx hIdx with hG | ⟨_, ⟨hA, hB⟩ | ⟨hA, hB⟩⟩
      · exact hG
      · exfalso
        have hSubA : path[idx]'(by omega) = path[0]'(by omega) :=
          Subtype.ext (hA.trans (congrArg Subtype.val hStart).symm)
        have hSubB : path[idx + 1]'hIdx = path[path.length - 1]'(by omega) :=
          Subtype.ext (hB.trans (congrArg Subtype.val hStop).symm)
        have hIA := (List.Nodup.getElem_inj_iff hPath.1.2.1).mp hSubA
        have hIB := (List.Nodup.getElem_inj_iff hPath.1.2.1).mp hSubB
        omega
      · exfalso
        have hSubA : path[idx]'(by omega) = path[path.length - 1]'(by omega) :=
          Subtype.ext (hA.trans (congrArg Subtype.val hStop).symm)
        have hIA := (List.Nodup.getElem_inj_iff hPath.1.2.1).mp hSubA
        omega
    · rw [List.head?_map, hPath.2.1]; rfl
    · rw [List.getLast?_map, hPath.2.2]; rfl
  refine ⟨hMapPath, hNe, by simp [hLen], fun idx hLo hHi => ?_⟩
  rw [List.length_map] at hHi
  rw [List.getElem_map]
  exact hInnerInSub idx hLo hHi

/-- Biconnectivity of `auxBridgeGraph G sub uA uB`: holds whenever `sub` is connected,
has no cut-vertex (`sub.card = 1` or `∀ y ∈ sub, IsConnectedSubgraph G (sub.erase y)`),
`uA ≠ uB`, `uA, uB ∉ sub`, and either `sub.card = 1` with both `uA, uB` adjacent to the
unique vertex of `sub`, or `2 ≤ sub.card` with `IsStronglyAttached G sub uA uB`. -/
lemma isVertexConnected_auxBridgeGraph {G : SimpleGraph V} {sub : Finset V} {uA uB : V}
    (hNe : uA ≠ uB) (huA : uA ∉ sub) (huB : uB ∉ sub)
    (hConn : IsConnectedSubgraph G sub)
    (hNoCut : sub.card = 1 ∨ ∀ y ∈ sub, IsConnectedSubgraph G (sub.erase y))
    (hAttach : (∃ x ∈ sub, G.Adj uA x ∧ G.Adj uB x) ∨ IsStronglyAttached G sub uA uB)
    (hStrongIfGe : 2 ≤ sub.card → IsStronglyAttached G sub uA uB) :
    IsVertexConnected (auxBridgeGraph G sub uA uB) 2 := by
  let Vset := insert uA (insert uB sub)
  have hCard : Fintype.card {v : V // v ∈ Vset} = sub.card + 2 := by
    rw [Fintype.card_coe]
    have huANot : uA ∉ insert uB sub := by simp [hNe, huA]
    rw [Finset.card_insert_of_notMem huANot, Finset.card_insert_of_notMem huB]
  have hSubPos : 1 ≤ sub.card := Finset.card_pos.mpr hConn.1
  -- Work via `addEdgeGraph G uA uB` on `Vset` and lift!
  let Gplus := addEdgeGraph G uA uB
  have hSubBi : IsVertexConnectedSubgraph Gplus Vset 2 := by
    refine ⟨by
      have huANot : uA ∉ insert uB sub := by simp [hNe, huA]
      rw [Finset.card_insert_of_notMem huANot, Finset.card_insert_of_notMem huB]; omega,
      fun cut hCut => ?_⟩
    -- Reduce to erasing a single vertex `y ∈ Vset` (or `cut ∩ Vset = ∅`)
    have hEraseConn : ∀ y : V, IsConnectedSubgraph Gplus (Vset.erase y) := by
      intro y
      have hSubGplus : ∀ {s : Finset V}, IsConnectedSubgraph G s → IsConnectedSubgraph Gplus s := by
        intro s hs
        refine ⟨hs.1, fun a ha b hb => ?_⟩
        obtain ⟨p, hp, hH, hE⟩ := hs.2 a ha b hb
        exact ⟨p, ⟨⟨hp.1.1, hp.1.2.1, fun idx hIdx => Or.inl (hp.1.2.2 idx hIdx)⟩, hp.2⟩, hH, hE⟩
      have hAdjAB : Gplus.Adj uA uB := Or.inr ⟨hNe, Or.inl ⟨rfl, rfl⟩⟩
      have hANbr : ∃ x ∈ sub, Gplus.Adj uA x := by
        rcases hAttach with ⟨x, hx, hAX, _⟩ | ⟨_, x, hx, _, _, _, hAX, _⟩
        · exact ⟨x, hx, Or.inl hAX⟩
        · exact ⟨x, hx, Or.inl hAX⟩
      have hBNbr : ∃ x ∈ sub, Gplus.Adj uB x := by
        rcases hAttach with ⟨x, hx, _, hBX⟩ | ⟨_, _, _, y', hy', _, _, hBY⟩
        · exact ⟨x, hx, Or.inl hBX⟩
        · exact ⟨y', hy', Or.inl hBY⟩
      have hPairConn : ∀ {a b : V}, Gplus.Adj a b → IsConnectedSubgraph Gplus {a, b} := by
        intro a b hab
        refine ⟨⟨a, by simp⟩, fun p hp q hq => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with hPA | hPB <;> rcases hq with hQA | hQB
        · rw [hPA, hQA]
          exact ⟨[a], ⟨isSimplePath_singleton _ _, fun _ hz => by simp [List.mem_singleton.mp hz]⟩, rfl, rfl⟩
        · rw [hPA, hQB]
          exact ⟨[a, b], ⟨isSimplePath_pair hab, fun _ hz => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl <;> simp⟩, rfl, rfl⟩
        · rw [hPB, hQA]
          exact ⟨[b, a], ⟨isSimplePath_pair (SimpleGraph.Adj.symm hab), fun _ hz => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl <;> simp⟩, rfl, rfl⟩
        · rw [hPB, hQB]
          exact ⟨[b], ⟨isSimplePath_singleton _ _, fun _ hz => by simp [List.mem_singleton.mp hz]⟩, rfl, rfl⟩
      by_cases hyA : y = uA
      · rw [hyA]
        have hEq : Vset.erase uA = insert uB sub := by
          have huANot : uA ∉ insert uB sub := by simp [hNe, huA]
          exact Finset.erase_insert huANot
        rw [hEq]
        obtain ⟨x, hx, hBX⟩ := hBNbr
        have hU := isConnectedSubgraph_union_of_nonempty_inter (hPairConn hBX) (hSubGplus hConn)
          (bridge := x) (by simp) hx
        have hUEq : ({uB, x} : Finset V) ∪ sub = insert uB sub := by
          ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ((rfl | rfl) | hz) <;> [exact Or.inl rfl; exact Or.inr hx; exact Or.inr hz]
          · rintro (rfl | hz) <;> [exact Or.inl (Or.inl rfl); exact Or.inr hz]
        rwa [hUEq] at hU
      · by_cases hyB : y = uB
        · rw [hyB]
          have hEq : Vset.erase uB = insert uA sub := by
            ext z; simp only [Vset, Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hzB, rfl | rfl | hzS⟩
              · exact Or.inl rfl
              · exact absurd rfl hzB
              · exact Or.inr hzS
            · rintro (rfl | hzS)
              · exact ⟨hNe, Or.inl rfl⟩
              · exact ⟨fun h => huB (h ▸ hzS), Or.inr (Or.inr hzS)⟩
          rw [hEq]
          obtain ⟨x, hx, hAX⟩ := hANbr
          have hU := isConnectedSubgraph_union_of_nonempty_inter (hPairConn hAX) (hSubGplus hConn)
            (bridge := x) (by simp) hx
          have hUEq : ({uA, x} : Finset V) ∪ sub = insert uA sub := by
            ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ((rfl | rfl) | hz) <;> [exact Or.inl rfl; exact Or.inr hx; exact Or.inr hz]
            · rintro (rfl | hz) <;> [exact Or.inl (Or.inl rfl); exact Or.inr hz]
          rwa [hUEq] at hU
        · by_cases hyS : y ∈ sub
          · rcases hNoCut with hCardUnit | hAllNoCut
            · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hCardUnit
              have hyEq : y = x := Finset.mem_singleton.mp hyS
              subst hyEq
              have hEq : Vset.erase y = {uA, uB} := by
                ext z; simp only [Vset, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hzY, rfl | rfl | rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; exact absurd rfl hzY]
                · rintro (rfl | rfl) <;> [exact ⟨Ne.symm hyA, Or.inl rfl⟩; exact ⟨Ne.symm hyB, Or.inr (Or.inl rfl)⟩]
              rw [hEq]
              exact hPairConn hAdjAB
            · have hSubGe : 2 ≤ sub.card := by
                have hC := (hAllNoCut y hyS).1
                have := Finset.card_pos.mpr hC
                rw [Finset.card_erase_of_mem hyS] at this
                omega
              obtain ⟨_, xA, hxA, xB, hxB, hxNe, hAdjXA, hAdjXB⟩ := hStrongIfGe hSubGe
              have hEraseSubConn := hSubGplus (hAllNoCut y hyS)
              have hPairAB := hPairConn hAdjAB
              have hEq : Vset.erase y = {uA, uB} ∪ sub.erase y := by
                ext z; simp only [Vset, Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hzY, rfl | rfl | hzS⟩
                  · exact Or.inl (Or.inl rfl)
                  · exact Or.inl (Or.inr rfl)
                  · exact Or.inr ⟨hzY, hzS⟩
                · rintro ((rfl | rfl) | ⟨hzY, hzS⟩)
                  · exact ⟨Ne.symm hyA, Or.inl rfl⟩
                  · exact ⟨Ne.symm hyB, Or.inr (Or.inl rfl)⟩
                  · exact ⟨hzY, Or.inr (Or.inr hzS)⟩
              rw [hEq]
              by_cases hxAY : xA ≠ y
              · have hUnitBound := isConnectedSubgraph_union_of_nonempty_inter hPairAB (hPairConn (Or.inl hAdjXA))
                  (bridge := uA) (by simp) (by simp)
                have hPairBound := isConnectedSubgraph_union_of_nonempty_inter hUnitBound hEraseSubConn
                  (bridge := xA) (by simp) (Finset.mem_erase.mpr ⟨hxAY, hxA⟩)
                have hUEq : ({uA, uB} ∪ {uA, xA}) ∪ sub.erase y = {uA, uB} ∪ sub.erase y := by
                  ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
                  constructor
                  · rintro (((rfl | rfl) | (rfl | rfl)) | h)
                    · exact Or.inl (Or.inl rfl)
                    · exact Or.inl (Or.inr rfl)
                    · exact Or.inl (Or.inl rfl)
                    · exact Or.inr ⟨hxAY, hxA⟩
                    · exact Or.inr h
                  · rintro ((rfl | rfl) | h)
                    · exact Or.inl (Or.inl (Or.inl rfl))
                    · exact Or.inl (Or.inl (Or.inr rfl))
                    · exact Or.inr h
                rwa [hUEq] at hPairBound
              · push Not at hxAY
                have hxBY : xB ≠ y := fun h => hxNe (hxAY.trans h.symm)
                have hUnitBound := isConnectedSubgraph_union_of_nonempty_inter hPairAB (hPairConn (Or.inl hAdjXB))
                  (bridge := uB) (by simp) (by simp)
                have hPairBound := isConnectedSubgraph_union_of_nonempty_inter hUnitBound hEraseSubConn
                  (bridge := xB) (by simp) (Finset.mem_erase.mpr ⟨hxBY, hxB⟩)
                have hUEq : ({uA, uB} ∪ {uB, xB}) ∪ sub.erase y = {uA, uB} ∪ sub.erase y := by
                  ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
                  constructor
                  · rintro (((rfl | rfl) | (rfl | rfl)) | h)
                    · exact Or.inl (Or.inl rfl)
                    · exact Or.inl (Or.inr rfl)
                    · exact Or.inl (Or.inr rfl)
                    · exact Or.inr ⟨hxBY, hxB⟩
                    · exact Or.inr h
                  · rintro ((rfl | rfl) | h)
                    · exact Or.inl (Or.inl (Or.inl rfl))
                    · exact Or.inl (Or.inl (Or.inr rfl))
                    · exact Or.inr h
                rwa [hUEq] at hPairBound
          · -- `y ∉ Vset`, so `Vset.erase y = Vset`
            have hyNotV : y ∉ Vset := by simp [Vset, hyA, hyB, hyS]
            rw [Finset.erase_eq_of_notMem hyNotV]
            obtain ⟨x, hx, hAX⟩ := hANbr
            have hUnitBound := isConnectedSubgraph_union_of_nonempty_inter (hPairConn hAdjAB) (hPairConn hAX)
              (bridge := uA) (by simp) (by simp)
            have hPairBound := isConnectedSubgraph_union_of_nonempty_inter hUnitBound (hSubGplus hConn)
              (bridge := x) (by simp) hx
            have hUEq : ({uA, uB} ∪ {uA, x}) ∪ sub = Vset := by
              ext z; simp only [Vset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (((rfl | rfl) | (rfl | rfl)) | hz)
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl rfl
                · exact Or.inr (Or.inr hx)
                · exact Or.inr (Or.inr hz)
              · rintro (rfl | rfl | hz)
                · exact Or.inl (Or.inl (Or.inl rfl))
                · exact Or.inl (Or.inl (Or.inr rfl))
                · exact Or.inr hz
            rwa [hUEq] at hPairBound
    by_cases hEmpty : cut = ∅
    · rw [hEmpty, Finset.sdiff_empty]
      -- Pick a dummy vertex `y` not in `Vset`? Even simpler: `Vset = Vset.erase uA ∪ Vset.erase uB`!
      have hU := isConnectedSubgraph_union_of_nonempty_inter (hEraseConn uA) (hEraseConn uB)
        (bridge := hConn.1.choose)
        (Finset.mem_erase.mpr ⟨fun h => huA (h ▸ hConn.1.choose_spec),
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hConn.1.choose_spec)⟩)
        (Finset.mem_erase.mpr ⟨fun h => huB (h ▸ hConn.1.choose_spec),
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hConn.1.choose_spec)⟩)
      have hUEq : Vset.erase uA ∪ Vset.erase uB = Vset := by
        ext z; simp only [Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (⟨_, hz⟩ | ⟨_, hz⟩) <;> exact hz
        · intro hz
          by_cases hzA : z = uA
          · exact Or.inr ⟨hzA ▸ hNe, hz⟩
          · exact Or.inl ⟨hzA, hz⟩
      rwa [hUEq] at hU
    · have hCardEq : cut.card = 1 := by
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty); omega
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hCardEq
      simpa [Finset.sdiff_singleton_eq_erase] using hEraseConn y
  -- `auxBridgeGraph G sub uA uB` is definitionally identical to `inducedGraph Gplus Vset`!
  exact isVertexConnected_induced_of_subgraph hSubBi

/-- Contraction of a vertex subset `sub` (containing representative `rep ∈ sub`) onto `rep`:
vertex set is `{v : V // v ∈ insert rep (Finset.univ \ sub)}`, where `rep` inherits all external
neighbors of `sub`. -/
def contractSubGraph (G : SimpleGraph V) (sub : Finset V) (rep : V) :
    SimpleGraph {v : V // v ∈ insert rep (Finset.univ \ sub)} where
  Adj a b :=
    a ≠ b ∧
      ((a.val ≠ rep ∧ b.val ≠ rep ∧ G.Adj a.val b.val) ∨
       (a.val = rep ∧ ∃ x ∈ sub, G.Adj x b.val) ∨
       (b.val = rep ∧ ∃ x ∈ sub, G.Adj x a.val))
  symm := ⟨fun _ _ ⟨hNe, hOr⟩ => by
    refine ⟨hNe.symm, ?_⟩
    rcases hOr with ⟨ha, hb, hG⟩ | ⟨ha, x, hx, hG⟩ | ⟨hb, x, hx, hG⟩
    · exact Or.inl ⟨hb, ha, SimpleGraph.Adj.symm hG⟩
    · exact Or.inr (Or.inr ⟨ha, x, hx, hG⟩)
    · exact Or.inr (Or.inl ⟨hb, x, hx, hG⟩)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Lifting an anchored cycle from `contractSubGraph G sub rep` back to `G` without decreasing
its length (whenever `sub` is connected, `rep ∈ sub`, and `sub` avoids `anchorA, anchorB`). -/
lemma lift_anchoredCycle_of_contractSubGraph {G : SimpleGraph V} {sub : Finset V} {rep : V}
    {anchorA anchorB : V} (hConn : IsConnectedSubgraph G sub) (hRep : rep ∈ sub)
    (hANot : anchorA ∉ sub) (hBNot : anchorB ∉ sub)
    {cycC : List {v : V // v ∈ insert rep (Finset.univ \ sub)}}
    (hAnc : IsAnchoredCycle (contractSubGraph G sub rep)
      ⟨anchorA, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hANot⟩)⟩
      ⟨anchorB, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hBNot⟩)⟩ cycC) :
    ∃ cyc : List V, IsAnchoredCycle G anchorA anchorB cyc ∧ cycC.length ≤ cyc.length := by
  let repNode : {v : V // v ∈ insert rep (Finset.univ \ sub)} := ⟨rep, Finset.mem_insert_self _ _⟩
  let aNode : {v : V // v ∈ insert rep (Finset.univ \ sub)} :=
    ⟨anchorA, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hANot⟩)⟩
  let bNode : {v : V // v ∈ insert rep (Finset.univ \ sub)} :=
    ⟨anchorB, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hBNot⟩)⟩
  have hCycGe := hAnc.1.1
  have hStart : cycC[0]'(by omega) = aNode :=
    isSimplePath_head_getElem ⟨isSimpleCycle_to_path hAnc.1, hAnc.2.1, hAnc.2.2⟩ (by omega)
  have hStop : cycC[cycC.length - 1]'(by omega) = bNode :=
    isSimplePath_end_getElem ⟨isSimpleCycle_to_path hAnc.1, hAnc.2.1, hAnc.2.2⟩ (by omega)
  have hANeRep : anchorA ≠ rep := fun h => hANot (h ▸ hRep)
  have hBNeRep : anchorB ≠ rep := fun h => hBNot (h ▸ hRep)
  have hAdjAB : G.Adj anchorB anchorA := by
    have hWrap := hAnc.1.2.2 ⟨cycC.length - 1, by omega⟩
    have hMod : (cycC.length - 1 + 1) % cycC.length = 0 := by
      have : cycC.length - 1 + 1 = cycC.length := by omega
      rw [this, Nat.mod_self]
    simp only [hMod, hStart, hStop] at hWrap
    rcases hWrap.2 with ⟨_, _, hG⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
    · exact hG
    · exact absurd hEq hBNeRep
    · exact absurd hEq hANeRep
  by_cases hRepIn : repNode ∈ cycC
  · obtain ⟨posR, hPosR, hGetR⟩ := List.getElem_of_mem hRepIn
    have hPosRLo : 0 < posR := by
      by_contra hLe
      have hEq : posR = 0 := by omega
      subst hEq
      exact hANeRep (congrArg Subtype.val (hStart.symm.trans hGetR))
    have hPosRHi : posR + 1 < cycC.length := by
      by_contra hGe
      have hEq : posR = cycC.length - 1 := by omega
      subst hEq
      exact hBNeRep (congrArg Subtype.val (hStop.symm.trans hGetR))
    have hNonRepOut : ∀ (k : ℕ) (hk : k < cycC.length), k ≠ posR →
        (cycC[k]'hk).val ≠ rep ∧ (cycC[k]'hk).val ∉ sub := by
      intro k hk hkNe
      have hNodeNe : cycC[k]'hk ≠ repNode := fun h =>
        hkNe ((List.Nodup.getElem_inj_iff hAnc.1.2.1).mp (h.trans hGetR.symm))
      have hValNe : (cycC[k]'hk).val ≠ rep := fun h => hNodeNe (Subtype.ext h)
      have hMem := (cycC[k]'hk).property
      rcases Finset.mem_insert.mp hMem with hEq | hDiff
      · exact absurd hEq hValNe
      · exact ⟨hValNe, (Finset.mem_sdiff.mp hDiff).2⟩
    let leftNode := cycC[posR - 1]'(by omega)
    let rightNode := cycC[posR + 1]'hPosRHi
    have hLeftOut := hNonRepOut (posR - 1) (by omega) (by omega)
    have hRightOut := hNonRepOut (posR + 1) hPosRHi (by omega)
    have hAdjLeft : ∃ xL ∈ sub, G.Adj leftNode.val xL := by
      have hEdge := hAnc.1.2.2 ⟨posR - 1, by omega⟩
      have hMod : (posR - 1 + 1) % cycC.length = posR := by
        have : posR - 1 + 1 = posR := by omega
        rw [this, Nat.mod_eq_of_lt hPosR]
      simp only [hMod, hGetR] at hEdge
      rcases hEdge.2 with ⟨_, hNeR, _⟩ | ⟨hEqL, _⟩ | ⟨_, x, hx, hG⟩
      · exact absurd rfl hNeR
      · exact absurd hEqL hLeftOut.1
      · exact ⟨x, hx, SimpleGraph.Adj.symm hG⟩
    have hAdjRight : ∃ xR ∈ sub, G.Adj xR rightNode.val := by
      have hEdge := hAnc.1.2.2 ⟨posR, hPosR⟩
      have hMod : (posR + 1) % cycC.length = posR + 1 := Nat.mod_eq_of_lt hPosRHi
      simp only [hMod, hGetR] at hEdge
      rcases hEdge.2 with ⟨hNeR, _, _⟩ | ⟨_, x, hx, hG⟩ | ⟨hEqR, _⟩
      · exact absurd rfl hNeR
      · exact ⟨x, hx, hG⟩
      · exact absurd hEqR hRightOut.1
    obtain ⟨xL, hxL, hGLeft⟩ := hAdjLeft
    obtain ⟨xR, hxR, hGRight⟩ := hAdjRight
    obtain ⟨bridgeP, hBridgeP, hBridgeHead, hBridgeEnd⟩ := hConn.2 xL hxL xR hxR
    have hBridgePos : 1 ≤ bridgeP.length := isSimplePath_length_pos hBridgeP.1
    let leftList : List V := (subpath cycC 0 (posR - 1)).map Subtype.val
    let rightList : List V := (subpath cycC (posR + 1) (cycC.length - 1)).map Subtype.val
    let lifted : List V := leftList ++ bridgeP ++ rightList
    have hLeftLen : leftList.length = posR := by
      simp only [leftList, List.length_map,
        subpath_length (Nat.zero_le (posR - 1)) (by omega : posR - 1 < cycC.length)]
      omega
    have hRightLen : rightList.length = cycC.length - 1 - posR := by
      simp only [rightList, List.length_map,
        subpath_length (by omega : posR + 1 ≤ cycC.length - 1) (by omega : cycC.length - 1 < cycC.length)]
      omega
    have hLiftLen : lifted.length = cycC.length - 1 + bridgeP.length := by
      simp [lifted, hLeftLen, hRightLen]; omega
    have hLeftGet : ∀ (k : ℕ) (hk : k < leftList.length),
        leftList[k]'hk = (cycC[k]'(by omega)).val := by
      intro k hk
      simp only [leftList, List.getElem_map]
      congr 1
      simpa using subpath_getElem (path := cycC) (lo := 0) (hi := posR - 1) (idx := k)
        (by rw [subpath_length (Nat.zero_le _) (by omega)]; omega)
    have hRightGet : ∀ (k : ℕ) (hk : k < rightList.length),
        rightList[k]'hk = (cycC[posR + 1 + k]'(by omega)).val := by
      intro k hk
      simp only [rightList, List.getElem_map]
      congr 1
      have hSub := subpath_getElem (path := cycC) (lo := posR + 1) (hi := cycC.length - 1)
        (idx := k) (by rw [subpath_length (by omega) (by omega)]; omega)
      simpa [Nat.add_comm] using hSub
    have hLeftNotSub : ∀ v ∈ leftList, v ∉ sub := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      rw [hLeftGet k hk]
      exact (hNonRepOut k (by omega) (by omega)).2
    have hRightNotSub : ∀ v ∈ rightList, v ∉ sub := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      rw [hRightGet k hk]
      exact (hNonRepOut (posR + 1 + k) (by omega) (by omega)).2
    have hLeftNodup : leftList.Nodup := by
      have hSp := isSimplePathBetween_subpath (isSimpleCycle_to_path hAnc.1)
        (Nat.zero_le (posR - 1)) (by omega)
      exact hSp.1.2.1.map Subtype.val_injective
    have hRightNodup : rightList.Nodup := by
      have hSp := isSimplePathBetween_subpath (isSimpleCycle_to_path hAnc.1)
        (by omega : posR + 1 ≤ cycC.length - 1) (by omega)
      exact hSp.1.2.1.map Subtype.val_injective
    have hLiftNodup : lifted.Nodup := by
      simp only [lifted, List.nodup_append]
      refine ⟨⟨hLeftNodup, hBridgeP.1.2.1, fun a ha b hb hEq => hLeftNotSub a ha (hEq ▸ hBridgeP.2 b hb)⟩,
        hRightNodup, fun a ha b hb hEq => ?_⟩
      rcases List.mem_append.mp ha with haL | haM
      · obtain ⟨kL, hkL, rfl⟩ := List.getElem_of_mem haL
        obtain ⟨kR, hkR, rfl⟩ := List.getElem_of_mem hb
        rw [hLeftGet kL hkL, hRightGet kR hkR] at hEq
        have hSubEq : cycC[kL]'(by omega) = cycC[posR + 1 + kR]'(by omega) := Subtype.ext hEq
        have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hSubEq
        omega
      · exact hRightNotSub b hb (hEq ▸ hBridgeP.2 a haM)
    have hLiftGetLeft : ∀ (k : ℕ) (hk : k < leftList.length),
        lifted[k]'(by omega) = leftList[k]'hk := by
      intro k hk
      simp only [lifted, List.append_assoc]
      exact List.getElem_append_left hk
    have hLiftGetBridge : ∀ (k : ℕ) (hk : k < bridgeP.length),
        lifted[leftList.length + k]'(by omega) = bridgeP[k]'hk := by
      intro k hk
      simp only [lifted]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      simp
    have hLiftGetRight : ∀ (k : ℕ) (hk : k < rightList.length),
        lifted[leftList.length + bridgeP.length + k]'(by omega) = rightList[k]'hk := by
      intro k hk
      simp only [lifted]
      rw [List.getElem_append_right (by simp)]
      simp
    have hLiftStart : lifted[0]'(by omega) = anchorA := by
      rw [hLiftGetLeft 0 (by omega), hLeftGet 0 (by omega), hStart]
    have hLiftStop : lifted[lifted.length - 1]'(by omega) = anchorB := by
      have hIdxEq : lifted.length - 1 = leftList.length + bridgeP.length + (rightList.length - 1) := by omega
      simp only [hIdxEq]
      rw [hLiftGetRight (rightList.length - 1) (by omega), hRightGet (rightList.length - 1) (by omega)]
      have hEndIdx : posR + 1 + (rightList.length - 1) = cycC.length - 1 := by omega
      simp only [hEndIdx, hStop]
      rfl
    have hLiftCyc : IsSimpleCycle G lifted := by
      refine ⟨by omega, hLiftNodup, fun idx => ?_⟩
      by_cases hWrap : idx.val = lifted.length - 1
      · have hMod : (idx.val + 1) % lifted.length = 0 := by
          have : idx.val + 1 = lifted.length := by omega
          rw [this, Nat.mod_self]
        have hEqA : lifted[idx.val]'idx.isLt = anchorB := by
          rw [← hLiftStop]; congr 1
        have hEqB : lifted[(idx.val + 1) % lifted.length]'(Nat.mod_lt _ (by omega)) = anchorA := by
          rw [← hLiftStart]; congr 1
        rw [hEqA, hEqB]
        exact hAdjAB
      · have hMod : (idx.val + 1) % lifted.length = idx.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hMod]
        by_cases hInLeft : idx.val + 1 < leftList.length
        · rw [hLiftGetLeft idx.val (by omega), hLiftGetLeft (idx.val + 1) hInLeft,
            hLeftGet idx.val (by omega), hLeftGet (idx.val + 1) hInLeft]
          have hEdge := hAnc.1.2.2 ⟨idx.val, by omega⟩
          have hModC : (idx.val + 1) % cycC.length = idx.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hModC] at hEdge
          rcases hEdge.2 with ⟨_, _, hG⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
          · exact hG
          · exact absurd hEq (hNonRepOut idx.val (by omega) (by omega)).1
          · exact absurd hEq (hNonRepOut (idx.val + 1) (by omega) (by omega)).1
        · by_cases hBridgeL : idx.val + 1 = leftList.length
          · have hIdxL : idx.val = posR - 1 := by omega
            have hEqL : lifted[idx.val]'idx.isLt = leftNode.val := by
              rw [hLiftGetLeft idx.val (by omega), hLeftGet idx.val (by omega)]
              simp [leftNode, hIdxL]
            have hEqR : lifted[idx.val + 1]'(by omega) = xL := by
              have hEqBase : lifted[idx.val + 1]'(by omega) = lifted[leftList.length + 0]'(by omega) := by
                congr 1
              rw [hEqBase, hLiftGetBridge 0 (by omega)]
              exact isSimplePath_head_getElem ⟨hBridgeP.1, hBridgeHead, hBridgeEnd⟩ (by omega)
            rw [hEqL, hEqR]
            exact hGLeft
          · by_cases hInBridge : idx.val + 1 < leftList.length + bridgeP.length
            · have hEqA : lifted[idx.val]'idx.isLt = bridgeP[idx.val - leftList.length]'(by omega) := by
                rw [← hLiftGetBridge (idx.val - leftList.length) (by omega)]; congr 1; omega
              have hEqB : lifted[idx.val + 1]'(by omega) = bridgeP[idx.val - leftList.length + 1]'(by omega) := by
                rw [← hLiftGetBridge (idx.val - leftList.length + 1) (by omega)]; congr 1; omega
              rw [hEqA, hEqB]
              exact hBridgeP.1.2.2 (idx.val - leftList.length) (by omega)
            · by_cases hBridgeR : idx.val + 1 = leftList.length + bridgeP.length
              · have hEqL : lifted[idx.val]'idx.isLt = xR := by
                  have hEqEnd : lifted[idx.val]'idx.isLt = lifted[leftList.length + (bridgeP.length - 1)]'(by omega) := by
                    congr 1; omega
                  rw [hEqEnd, hLiftGetBridge (bridgeP.length - 1) (by omega)]
                  exact isSimplePath_end_getElem ⟨hBridgeP.1, hBridgeHead, hBridgeEnd⟩ (by omega)
                have hEqR : lifted[idx.val + 1]'(by omega) = rightNode.val := by
                  have hEqStart : lifted[idx.val + 1]'(by omega) = lifted[leftList.length + bridgeP.length + 0]'(by omega) := by
                    congr 1
                  rw [hEqStart, hLiftGetRight 0 (by omega), hRightGet 0 (by omega)]
                rw [hEqL, hEqR]
                exact hGRight
              · have hEqA : lifted[idx.val]'idx.isLt =
                    rightList[idx.val - (leftList.length + bridgeP.length)]'(by omega) := by
                  rw [← hLiftGetRight (idx.val - (leftList.length + bridgeP.length)) (by omega)]
                  congr 1; omega
                have hEqB : lifted[idx.val + 1]'(by omega) =
                    rightList[idx.val - (leftList.length + bridgeP.length) + 1]'(by omega) := by
                  rw [← hLiftGetRight (idx.val - (leftList.length + bridgeP.length) + 1) (by omega)]
                  congr 1; omega
                rw [hEqA, hEqB,
                  hRightGet (idx.val - (leftList.length + bridgeP.length)) (by omega),
                  hRightGet (idx.val - (leftList.length + bridgeP.length) + 1) (by omega)]
                let origIdx := posR + 1 + (idx.val - (leftList.length + bridgeP.length))
                have hEdge := hAnc.1.2.2 ⟨origIdx, by omega⟩
                have hModC : (origIdx + 1) % cycC.length = origIdx + 1 := Nat.mod_eq_of_lt (by omega)
                simp only [hModC] at hEdge
                have hSuccEq : posR + 1 + (idx.val - (leftList.length + bridgeP.length) + 1) = origIdx + 1 := by omega
                simp only [hSuccEq]
                rcases hEdge.2 with ⟨_, _, hG⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
                · exact hG
                · exact absurd hEq (hNonRepOut origIdx (by omega) (by omega)).1
                · exact absurd hEq (hNonRepOut (origIdx + 1) (by omega) (by omega)).1
    refine ⟨lifted, ⟨hLiftCyc, ?_, ?_⟩, by omega⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), hLiftStart]
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), hLiftStop]
  · -- `repNode ∉ cycC`: map directly via `Subtype.val`
    let lifted : List V := cycC.map Subtype.val
    have hNotRep : ∀ (k : ℕ) (hk : k < cycC.length), (cycC[k]'hk).val ≠ rep := by
      intro k hk hEq
      have hNodeEq : cycC[k]'hk = repNode := Subtype.ext hEq
      exact hRepIn (hNodeEq ▸ List.getElem_mem hk)
    refine ⟨lifted, ⟨⟨by simp [lifted, hCycGe], hAnc.1.2.1.map Subtype.val_injective, ?_⟩, ?_, ?_⟩,
      by simp [lifted]⟩
    · intro idx
      have hIdx : idx.val < cycC.length := by simpa [lifted] using idx.isLt
      have hMod : (idx.val + 1) % lifted.length = (idx.val + 1) % cycC.length := by simp [lifted]
      simp only [lifted, hMod, List.getElem_map]
      have hEdge := hAnc.1.2.2 ⟨idx.val, hIdx⟩
      rcases hEdge.2 with ⟨_, _, hG⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
      · exact hG
      · exact absurd hEq (hNotRep idx.val hIdx)
      · exact absurd hEq (hNotRep ((idx.val + 1) % cycC.length) (Nat.mod_lt _ (by omega)))
    · rw [List.head?_map, hAnc.2.1]; rfl
    · rw [List.getLast?_map, hAnc.2.2]; rfl

/-- Exact degree of a non-contracted vertex `v ∉ sub` in `contractSubGraph G sub rep`. -/
lemma degree_contractSubGraph_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj]
    {sub : Finset V} {rep : V} (hRep : rep ∈ sub)
    [DecidableRel (contractSubGraph G sub rep).Adj]
    {v : V} (hv : v ∉ sub) :
    (contractSubGraph G sub rep).degree
      ⟨v, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)⟩ =
    degIn G (Finset.univ \ sub) v + (if 0 < degIn G sub v then 1 else 0) := by
  let vNode : {x : V // x ∈ insert rep (Finset.univ \ sub)} :=
    ⟨v, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)⟩
  let repNode : {x : V // x ∈ insert rep (Finset.univ \ sub)} := ⟨rep, Finset.mem_insert_self _ _⟩
  have hvNeRep : v ≠ rep := fun h => hv (h ▸ hRep)
  have hNodeNe : vNode ≠ repNode := fun h => hvNeRep (congrArg Subtype.val h)
  rw [← (contractSubGraph G sub rep).card_neighborFinset_eq_degree]
  let nbrs := (contractSubGraph G sub rep).neighborFinset vNode
  have hEraseCard : (nbrs.erase repNode).card = degIn G (Finset.univ \ sub) v := by
    unfold degIn
    refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
      have hwNeRep : w.val ≠ rep := fun h => hw.1 (Subtype.ext h)
      have hwOut : w.val ∈ Finset.univ \ sub := by
        rcases Finset.mem_insert.mp w.property with hEq | hDiff
        · exact absurd hEq hwNeRep
        · exact hDiff
      rcases hw.2.2 with ⟨_, _, hG⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
      · exact mem_neighborsIn.mpr ⟨hwOut, hG⟩
      · exact absurd hEq hvNeRep
      · exact absurd hEq hwNeRep
    · intro _ _ _ _ hEq; exact Subtype.ext hEq
    · intro w hw
      rw [mem_neighborsIn] at hw
      have hwNotSub : w ∉ sub := (Finset.mem_sdiff.mp hw.1).2
      have hwNeRep : w ≠ rep := fun h => hwNotSub (h ▸ hRep)
      have hvwNe : v ≠ w := fun h => G.loopless.irrefl v (h ▸ hw.2)
      refine ⟨⟨w, Finset.mem_insert_of_mem hw.1⟩, ?_, rfl⟩
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => hwNeRep (congrArg Subtype.val h),
        ⟨fun h => hvwNe (congrArg Subtype.val h), Or.inl ⟨hvNeRep, hwNeRep, hw.2⟩⟩⟩
  by_cases hPos : 0 < degIn G sub v
  · have hRepMem : repNode ∈ nbrs := by
      rw [SimpleGraph.mem_neighborFinset]
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hPos
      rw [mem_neighborsIn] at hx
      exact ⟨hNodeNe, Or.inr (Or.inr ⟨rfl, x, hx.1, SimpleGraph.Adj.symm hx.2⟩)⟩
    have hAdd := Finset.card_erase_add_one hRepMem
    simp only [hPos, ↓reduceIte]
    change nbrs.card = degIn G (Finset.univ \ sub) v + 1
    omega
  · have hRepNot : repNode ∉ nbrs := by
      intro hIn
      rw [SimpleGraph.mem_neighborFinset] at hIn
      rcases hIn.2 with ⟨_, hNeR, _⟩ | ⟨hEq, _⟩ | ⟨_, x, hx, hG⟩
      · exact absurd rfl hNeR
      · exact absurd hEq hvNeRep
      · exact hPos (Finset.card_pos.mpr ⟨x, mem_neighborsIn.mpr ⟨hx, SimpleGraph.Adj.symm hG⟩⟩)
    rw [Finset.erase_eq_of_notMem hRepNot] at hEraseCard
    simp only [hPos, ↓reduceIte, Nat.add_zero]
    exact hEraseCard

/-- Contraction of a connected subset `sub` (with `rep ∈ sub`) in a biconnected graph `G`
stays biconnected whenever the complement `Finset.univ \ sub` is connected and has size `≥ 2`. -/
lemma isVertexConnected_contractSubGraph {G : SimpleGraph V} {sub : Finset V} {rep : V}
    (hBi : IsVertexConnected G 2) (hRep : rep ∈ sub)
    (hRemCard : 2 ≤ (Finset.univ \ sub).card)
    (hRemConn : IsConnectedSubgraph G (Finset.univ \ sub)) :
    IsVertexConnected (contractSubGraph G sub rep) 2 := by
  let Vc := insert rep (Finset.univ \ sub)
  let Gc := contractSubGraph G sub rep
  let repNode : {v : V // v ∈ Vc} := ⟨rep, Finset.mem_insert_self _ _⟩
  have hRepNotDiff : rep ∉ Finset.univ \ sub := by simp [hRep]
  have hCard : Fintype.card {v : V // v ∈ Vc} = (Finset.univ \ sub).card + 1 := by
    rw [Fintype.card_coe, Finset.card_insert_of_notMem hRepNotDiff]
  have hProject : ∀ (avoid : Finset {v : V // v ∈ Vc}), repNode ∉ avoid →
      ∀ (a b : {v : V // v ∈ Vc}), a ∉ avoid → b ∉ avoid →
      ∀ (path : List V), PathInSubgraph G (Finset.univ \ avoid.image Subtype.val) path →
        path.head? = some a.val → path.getLast? = some b.val →
        ∃ q : List {v : V // v ∈ Vc},
          PathInSubgraph Gc (Finset.univ \ avoid) q ∧ q.head? = some a ∧ q.getLast? = some b := by
    intro avoid hRepAvoid a b haAvoid hbAvoid path hPath hHead hEnd
    classical
    let proj : V → {v : V // v ∈ Vc} := fun w =>
      if hw : w ∈ sub then repNode
      else ⟨w, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩)⟩
    have hProjMem : ∀ w, w ∉ avoid.image Subtype.val → proj w ∈ Finset.univ \ avoid := by
      intro w hw
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hIn => ?_⟩
      by_cases hwSub : w ∈ sub
      · simp [proj, hwSub] at hIn
        exact hRepAvoid hIn
      · simp [proj, hwSub] at hIn
        exact hw (Finset.mem_image.mpr ⟨⟨w, Finset.mem_insert_of_mem
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwSub⟩)⟩, hIn, rfl⟩)
    have hProjSelf : ∀ x : {v : V // v ∈ Vc}, proj x.val = x := by
      intro x
      by_cases hxSub : x.val ∈ sub
      · have hxEq : x.val = rep := by
          rcases Finset.mem_insert.mp x.property with hEq | hDiff
          · exact hEq
          · exact absurd hxSub (Finset.mem_sdiff.mp hDiff).2
        simp only [proj, hxSub, ↓reduceDIte]
        exact Subtype.ext hxEq.symm
      · simp only [proj, hxSub, ↓reduceDIte]
    have hReach : ∀ (k : ℕ) (hk : k < path.length),
        ∃ q : List {v : V // v ∈ Vc},
          PathInSubgraph Gc (Finset.univ \ avoid) q ∧ q.head? = some a ∧ q.getLast? = some (proj (path[k]'hk)) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hPStart : path[0]'hk = a.val := isSimplePath_head_getElem ⟨hPath.1, hHead, hEnd⟩ hk
        rw [hPStart, hProjSelf a]
        exact ⟨[a], ⟨isSimplePath_singleton Gc a, fun z hz => by
          rw [List.mem_singleton.mp hz]
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haAvoid⟩⟩, rfl, rfl⟩
      | succ m ih =>
        intro hm
        obtain ⟨q, hq, hqH, hqE⟩ := ih (by omega)
        let u := path[m]'(by omega)
        let w := path[m + 1]'hm
        have hAdjUW : G.Adj u w := hPath.1.2.2 m hm
        have hwNotAvoid : w ∉ avoid.image Subtype.val :=
          (Finset.mem_sdiff.mp (hPath.2 w (List.getElem_mem hm))).2
        have hProjWMem : proj w ∈ Finset.univ \ avoid := hProjMem w hwNotAvoid
        by_cases hEqProj : proj u = proj w
        · exact ⟨q, hq, hqH, hEqProj ▸ hqE⟩
        · have hGcAdj : Gc.Adj (proj u) (proj w) := by
            refine ⟨hEqProj, ?_⟩
            by_cases huSub : u ∈ sub
            · by_cases hwSub : w ∈ sub
              · exfalso; apply hEqProj; simp [proj, huSub, hwSub]
              · simp only [proj, huSub, hwSub, ↓reduceDIte]
                exact Or.inr (Or.inl ⟨rfl, u, huSub, hAdjUW⟩)
            · by_cases hwSub : w ∈ sub
              · simp only [proj, huSub, hwSub, ↓reduceDIte]
                exact Or.inr (Or.inr ⟨rfl, w, hwSub, SimpleGraph.Adj.symm hAdjUW⟩)
              · simp only [proj, huSub, hwSub, ↓reduceDIte]
                exact Or.inl ⟨fun h => huSub (h ▸ hRep), fun h => hwSub (h ▸ hRep), hAdjUW⟩
          have hEdgeP : IsSimplePathBetween Gc (proj u) (proj w) [proj u, proj w] :=
            ⟨isSimplePath_pair hGcAdj, rfl, rfl⟩
          obtain ⟨qNew, hqNew, hSubQ⟩ := exists_simplePath_trans ⟨hq.1, hqH, hqE⟩ hEdgeP
          refine ⟨qNew, ⟨hqNew.1, fun z hz => ?_⟩, hqNew.2.1, hqNew.2.2⟩
          rcases hSubQ z hz with hzQ | hzPair
          · exact hq.2 z hzQ
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hzPair
            rcases hzPair with rfl | rfl
            · exact hq.2 _ (List.mem_of_getLast? hqE)
            · exact hProjWMem
    have hPos := isSimplePath_length_pos hPath.1
    obtain ⟨q, hq, hqH, hqE⟩ := hReach (path.length - 1) (by omega)
    rw [isSimplePath_end_getElem ⟨hPath.1, hHead, hEnd⟩ hPos, hProjSelf b] at hqE
    exact ⟨q, hq, hqH, hqE⟩
  refine ⟨by change 2 < Fintype.card {v : V // v ∈ Vc}; omega, fun cut hCut => ?_⟩
  by_cases hRepInCut : repNode ∈ cut
  · have hCutEq : cut = {repNode} := by
      have hPos : 1 ≤ cut.card := Finset.card_pos.mpr ⟨repNode, hRepInCut⟩
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by omega : cut.card = 1)
      have : repNode = y := Finset.mem_singleton.mp (hy ▸ hRepInCut)
      simpa [this] using hy
    subst hCutEq
    obtain ⟨seed, hSeed⟩ := hRemConn.1
    have hSeedNode : (⟨seed, Finset.mem_insert_of_mem hSeed⟩ : {v : V // v ∈ Vc}) ∈ Finset.univ \ {repNode} := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hIn => ?_⟩
      have hEq : seed = rep := congrArg Subtype.val (Finset.mem_singleton.mp hIn)
      exact (Finset.mem_sdiff.mp hSeed).2 (hEq ▸ hRep)
    refine ⟨⟨⟨seed, Finset.mem_insert_of_mem hSeed⟩, hSeedNode⟩, fun a ha b hb => ?_⟩
    have haNe : a.val ≠ rep := fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_singleton.mpr (Subtype.ext h))
    have hbNe : b.val ≠ rep := fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_singleton.mpr (Subtype.ext h))
    have haRem : a.val ∈ Finset.univ \ sub := by
      rcases Finset.mem_insert.mp a.property with hEq | hDiff
      · exact absurd hEq haNe
      · exact hDiff
    have hbRem : b.val ∈ Finset.univ \ sub := by
      rcases Finset.mem_insert.mp b.property with hEq | hDiff
      · exact absurd hEq hbNe
      · exact hDiff
    obtain ⟨p, hp, hH, hE⟩ := hRemConn.2 a.val haRem b.val hbRem
    let liftV : ∀ w ∈ p, w ∈ Vc := fun w hw => Finset.mem_insert_of_mem (hp.2 w hw)
    let lifted : List {v : V // v ∈ Vc} := p.attach.map (fun x => ⟨x.val, liftV x.val x.property⟩)
    have hLiftLen : lifted.length = p.length := by simp [lifted]
    have hLiftGet : ∀ (k : ℕ) (hk : k < lifted.length), (lifted[k]'hk).val = p[k]'(by omega) := by
      intro k hk; simp [lifted]
    have hLiftPath : IsSimplePath Gc lifted := by
      refine ⟨by intro hNil; have := isSimplePath_length_pos hp.1; rw [hNil] at hLiftLen; simp at hLiftLen; omega,
        ?_, fun idx hIdx => ?_⟩
      · rw [List.nodup_iff_injective_getElem]
        intro i j hEq
        have hVal : p[i.val]'(by omega) = p[j.val]'(by omega) := by
          rw [← hLiftGet i.val i.isLt, ← hLiftGet j.val j.isLt]
          exact congrArg Subtype.val hEq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hp.1.2.1).mp hVal)
      · have hEdge := hp.1.2.2 idx (by omega)
        have hNeVal : (lifted[idx]'(by omega)).val ≠ (lifted[idx + 1]'hIdx).val := by
          rw [hLiftGet idx (by omega), hLiftGet (idx + 1) hIdx]
          exact fun h => G.loopless.irrefl _ (h ▸ hEdge)
        have hNeRepA : (lifted[idx]'(by omega)).val ≠ rep := by
          rw [hLiftGet idx (by omega)]
          exact fun h => (Finset.mem_sdiff.mp (hp.2 _ (List.getElem_mem (n := idx) (by omega)))).2 (h ▸ hRep)
        have hNeRepB : (lifted[idx + 1]'hIdx).val ≠ rep := by
          rw [hLiftGet (idx + 1) hIdx]
          exact fun h => (Finset.mem_sdiff.mp (hp.2 _ (List.getElem_mem (n := idx + 1) (by omega)))).2 (h ▸ hRep)
        refine ⟨fun h => hNeVal (congrArg Subtype.val h), Or.inl ⟨hNeRepA, hNeRepB, ?_⟩⟩
        rw [hLiftGet idx (by omega), hLiftGet (idx + 1) hIdx]
        exact hEdge
    refine ⟨lifted, ⟨hLiftPath, fun x hx => ?_⟩, ?_, ?_⟩
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hIn => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have hEq : (lifted[k]'hk).val = rep := congrArg Subtype.val (Finset.mem_singleton.mp hIn)
      rw [hLiftGet k hk] at hEq
      exact (Finset.mem_sdiff.mp (hp.2 _ (List.getElem_mem (n := k) (by omega)))).2 (hEq ▸ hRep)
    · have hPos : 0 < lifted.length := by have := isSimplePath_length_pos hp.1; omega
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hPos]
      congr 1; apply Subtype.ext
      rw [hLiftGet 0 hPos]
      exact isSimplePath_head_getElem ⟨hp.1, hH, hE⟩ (by omega)
    · have hPos : 0 < lifted.length := by have := isSimplePath_length_pos hp.1; omega
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      congr 1; apply Subtype.ext
      rw [hLiftGet (lifted.length - 1) (by omega)]
      have hEqIdx : lifted.length - 1 = p.length - 1 := by omega
      simpa only [hEqIdx] using isSimplePath_end_getElem ⟨hp.1, hH, hE⟩ (by omega)
  · have hCutImgCard : (cut.image Subtype.val).card < 2 := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hCut
    have hGConn := hBi.2 (cut.image Subtype.val) hCutImgCard
    refine ⟨⟨repNode, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hRepInCut⟩⟩, fun a ha b hb => ?_⟩
    rw [Finset.mem_sdiff] at ha hb
    have haNotImg : a.val ∉ cut.image Subtype.val := by
      intro hIn
      obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp hIn
      exact ha.2 (Subtype.ext hEq ▸ hx)
    have hbNotImg : b.val ∉ cut.image Subtype.val := by
      intro hIn
      obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp hIn
      exact hb.2 (Subtype.ext hEq ▸ hx)
    obtain ⟨p, hp, hH, hE⟩ := hGConn.2 a.val
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haNotImg⟩)
      b.val (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbNotImg⟩)
    exact hProject cut hRepInCut a b ha.2 hb.2 p hp hH hE

/-- Deleting an end-block `insert cutV blkInner` of a component `comp` of `G - V(cyc)` from a
biconnected graph `G` leaves a connected subgraph `Finset.univ \ insert cutV blkInner`. -/
lemma isConnectedSubgraph_sdiff_endBlock {G : SimpleGraph V} {cyc : List V} {comp : Finset V}
    {cutV : V} {blkInner : Finset V}
    (hBi : IsVertexConnected G 2) (hCyc : IsSimpleCycle G cyc)
    (hComp : IsComponentOf G (Finset.univ \ cyc.toFinset) comp)
    (hCutMem : cutV ∈ comp) (hBlkComp : IsComponentOf G (comp \ {cutV}) blkInner) :
    IsConnectedSubgraph G (Finset.univ \ insert cutV blkInner) := by
  have hBlkSubComp : blkInner ⊆ comp := Finset.Subset.trans hBlkComp.1 Finset.sdiff_subset
  have hCycSub : cyc.toFinset ⊆ Finset.univ \ insert cutV blkInner := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hIn => ?_⟩
    rcases Finset.mem_insert.mp hIn with rfl | hBlk
    · exact (Finset.mem_sdiff.mp (hComp.1 hCutMem)).2 hv
    · exact (Finset.mem_sdiff.mp (hComp.1 (hBlkSubComp hBlk))).2 hv
  have hCycConn : IsConnectedSubgraph G cyc.toFinset := by
    have hPos : 0 < cyc.length := by have := hCyc.1; omega
    refine ⟨⟨cyc[0]'hPos, List.mem_toFinset.mpr (List.getElem_mem hPos)⟩, fun u hu v hv => ?_⟩
    obtain ⟨pU, hpU, hEqU⟩ := List.getElem_of_mem (List.mem_toFinset.mp hu)
    obtain ⟨pV, hpV, hEqV⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
    have hArc := isSimplePathBetween_cycleArc hCyc hpU hpV
    rw [hEqU, hEqV] at hArc
    exact ⟨cycleArc cyc pU pV, ⟨hArc.1, fun w hw => List.mem_toFinset.mpr (cycleArc_mem hw)⟩,
      hArc.2.1, hArc.2.2⟩
  obtain ⟨anchorC, hAnchorC⟩ := hCycConn.1
  have hReachCyc : ∀ w ∈ Finset.univ \ insert cutV blkInner,
      ∃ c ∈ cyc.toFinset, ∃ p : List V,
        PathInSubgraph G (Finset.univ \ insert cutV blkInner) p ∧ p.head? = some w ∧ p.getLast? = some c := by
    intro w hw
    rw [Finset.mem_sdiff] at hw
    by_cases hwC : w ∈ cyc.toFinset
    · exact ⟨w, hwC, [w], ⟨isSimplePath_singleton G w, fun z hz => by
        simpa [List.mem_singleton.mp hz] using Finset.mem_sdiff.mpr hw⟩, rfl, rfl⟩
    · have hCutCard : ({cutV} : Finset V).card < 2 := by simp
      have hGConn := hBi.2 {cutV} hCutCard
      have hwNeCut : w ≠ cutV := fun h => hw.2 (h ▸ Finset.mem_insert_self _ _)
      have hAncNeCut : anchorC ≠ cutV := fun h => (Finset.mem_sdiff.mp (hCycSub hAnchorC)).2
        (h ▸ Finset.mem_insert_self _ _)
      obtain ⟨p, hp, hH, hE⟩ := hGConn.2 w
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hwNeCut]⟩)
        anchorC (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hAncNeCut]⟩)
      have hHitEx : ∃ k : ℕ, ∃ hk : k < p.length, p[k]'hk ∈ cyc.toFinset := by
        have hPos := isSimplePath_length_pos hp.1
        exact ⟨p.length - 1, by omega, by
          rw [isSimplePath_end_getElem ⟨hp.1, hH, hE⟩ hPos]; exact hAnchorC⟩
      let hit := Nat.find hHitEx
      obtain ⟨hHitLt, hHitCyc⟩ := Nat.find_spec hHitEx
      let seg := subpath p 0 hit
      have hSeg := isSimplePathBetween_subpath hp.1 (Nat.zero_le hit) hHitLt
      have hSegLen : seg.length = hit + 1 := by simpa [seg] using subpath_length (Nat.zero_le hit) hHitLt
      have hPStart : p[0]'(by omega) = w := isSimplePath_head_getElem ⟨hp.1, hH, hE⟩ (by omega)
      have hNotBlk : ∀ (j : ℕ) (hj : j < hit), p[j]'(by omega) ∉ blkInner := by
        intro j
        induction j with
        | zero =>
          intro _
          rw [hPStart]
          exact fun hIn => hw.2 (Finset.mem_insert_of_mem hIn)
        | succ m ih =>
          intro hm hIn
          have hBackNot := ih (by omega)
          have hBackNotCyc : p[m]'(by omega) ∉ cyc.toFinset :=
            fun hC => Nat.find_min hHitEx (by omega) ⟨by omega, hC⟩
          have hBackNeCut : p[m]'(by omega) ≠ cutV := by
            have hMem := (Finset.mem_sdiff.mp (hp.2 _ (List.getElem_mem (n := m) (by omega)))).2
            simpa using hMem
          have hAdj := SimpleGraph.Adj.symm (hp.1.2.2 m (by omega))
          have hBackComp : p[m]'(by omega) ∈ comp :=
            hComp.2.2 _ (hBlkSubComp hIn) _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hBackNotCyc⟩) hAdj
          exact hBackNot (hBlkComp.2.2 _ hIn _
            (Finset.mem_sdiff.mpr ⟨hBackComp, by simp [hBackNeCut]⟩) hAdj)
      refine ⟨p[hit]'hHitLt, hHitCyc, seg, ⟨hSeg.1, fun z hz => ?_⟩,
        by simpa [hPStart] using hSeg.2.1, hSeg.2.2⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
      have hGet : seg[k]'hk = p[k]'(by omega) := by
        simpa [seg] using subpath_getElem (path := p) (lo := 0) (hi := hit) (idx := k)
          (by simpa [seg] using hk)
      rw [hGet]
      by_cases hkEnd : k = hit
      · subst hkEnd; exact hCycSub hHitCyc
      · have hNotCut : p[k]'(by omega) ≠ cutV := by
          have hMem := (Finset.mem_sdiff.mp (hp.2 _ (List.getElem_mem (n := k) (by omega)))).2
          simpa using hMem
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hIn => by
          rcases Finset.mem_insert.mp hIn with hEq | hBlk
          · exact hNotCut hEq
          · exact hNotBlk k (by omega) hBlk⟩
  refine ⟨⟨anchorC, hCycSub hAnchorC⟩, fun u hu v hv => ?_⟩
  obtain ⟨cU, hcU, pU, hpU, hHU, hEU⟩ := hReachCyc u hu
  obtain ⟨cV, hcV, pV, hpV, hHV, hEV⟩ := hReachCyc v hv
  obtain ⟨pM, hpM, hHM, hEM⟩ := hCycConn.2 cU hcU cV hcV
  obtain ⟨pUM, hpUM, hSubUM⟩ := exists_simplePath_trans ⟨hpU.1, hHU, hEU⟩ ⟨hpM.1, hHM, hEM⟩
  obtain ⟨pAll, hpAll, hSubAll⟩ :=
    exists_simplePath_trans hpUM (isSimplePathBetween_reverse ⟨hpV.1, hHV, hEV⟩)
  refine ⟨pAll, ⟨hpAll.1, fun z hz => ?_⟩, hpAll.2.1, hpAll.2.2⟩
  rcases hSubAll z hz with hzUM | hzV
  · rcases hSubUM z hzUM with hzU | hzM
    · exact hpU.2 z hzU
    · exact hCycSub (hpM.2 z hzM)
  · exact hpV.2 z (List.mem_reverse.mp hzV)

/-- Biconnectivity of `auxBridgeGraph G blkInner uA cutV` for an end-block `insert cutV blkInner`
(used in `thm:24` Case 2: works even when `blkInner` itself has cut-vertices!). -/
lemma isVertexConnected_auxBridgeGraph_of_endBlock {G : SimpleGraph V} {blkInner : Finset V}
    {uA cutV : V} (hNe : uA ≠ cutV) (huA : uA ∉ blkInner) (hCutNot : cutV ∉ blkInner)
    (hConn : IsConnectedSubgraph G blkInner)
    (hBiOrSingle : blkInner.card = 1 ∨ IsVertexConnectedSubgraph G (insert cutV blkInner) 2)
    (hNbrA : ∃ x ∈ blkInner, G.Adj uA x) (hNbrCut : ∃ x ∈ blkInner, G.Adj cutV x) :
    IsVertexConnected (auxBridgeGraph G blkInner uA cutV) 2 := by
  let Vset := insert uA (insert cutV blkInner)
  let Gplus := addEdgeGraph G uA cutV
  have hSubPos : 1 ≤ blkInner.card := Finset.card_pos.mpr hConn.1
  have hSubBi : IsVertexConnectedSubgraph Gplus Vset 2 := by
    refine ⟨by
      have huANot : uA ∉ insert cutV blkInner := by simp [hNe, huA]
      rw [Finset.card_insert_of_notMem huANot, Finset.card_insert_of_notMem hCutNot]; omega,
      fun cut hCut => ?_⟩
    have hSubGplus : ∀ {s : Finset V}, IsConnectedSubgraph G s → IsConnectedSubgraph Gplus s := by
      intro s hs
      refine ⟨hs.1, fun a ha b hb => ?_⟩
      obtain ⟨p, hp, hH, hE⟩ := hs.2 a ha b hb
      exact ⟨p, ⟨⟨hp.1.1, hp.1.2.1, fun idx hIdx => Or.inl (hp.1.2.2 idx hIdx)⟩, hp.2⟩, hH, hE⟩
    have hAdjAC : Gplus.Adj uA cutV := Or.inr ⟨hNe, Or.inl ⟨rfl, rfl⟩⟩
    have hPairConn : ∀ {a b : V}, Gplus.Adj a b → IsConnectedSubgraph Gplus {a, b} := by
      intro a b hab
      refine ⟨⟨a, by simp⟩, fun p hp q hq => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with hPA | hPB <;> rcases hq with hQA | hQB
      · rw [hPA, hQA]
        exact ⟨[a], ⟨isSimplePath_singleton _ _, fun _ hz => by simp [List.mem_singleton.mp hz]⟩, rfl, rfl⟩
      · rw [hPA, hQB]
        exact ⟨[a, b], ⟨isSimplePath_pair hab, fun _ hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> simp⟩, rfl, rfl⟩
      · rw [hPB, hQA]
        exact ⟨[b, a], ⟨isSimplePath_pair (SimpleGraph.Adj.symm hab), fun _ hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> simp⟩, rfl, rfl⟩
      · rw [hPB, hQB]
        exact ⟨[b], ⟨isSimplePath_singleton _ _, fun _ hz => by simp [List.mem_singleton.mp hz]⟩, rfl, rfl⟩
    have hEraseConn : ∀ y : V, IsConnectedSubgraph Gplus (Vset.erase y) := by
      intro y
      by_cases hyA : y = uA
      · rw [hyA]
        have hEq : Vset.erase uA = insert cutV blkInner :=
          Finset.erase_insert (by simp [hNe, huA])
        rw [hEq]
        obtain ⟨x, hx, hCX⟩ := hNbrCut
        have hU := isConnectedSubgraph_union_of_nonempty_inter
          (hPairConn (Or.inl hCX)) (hSubGplus hConn) (bridge := x) (by simp) hx
        have hUEq : ({cutV, x} : Finset V) ∪ blkInner = insert cutV blkInner := by
          ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ((rfl | rfl) | hz) <;> [exact Or.inl rfl; exact Or.inr hx; exact Or.inr hz]
          · rintro (rfl | hz) <;> [exact Or.inl (Or.inl rfl); exact Or.inr hz]
        rwa [hUEq] at hU
      · by_cases hyC : y = cutV
        · rw [hyC]
          have hEq : Vset.erase cutV = insert uA blkInner := by
            ext z; simp only [Vset, Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hzC, rfl | rfl | hzB⟩
              · exact Or.inl rfl
              · exact absurd rfl hzC
              · exact Or.inr hzB
            · rintro (rfl | hzB)
              · exact ⟨hNe, Or.inl rfl⟩
              · exact ⟨fun h => hCutNot (h ▸ hzB), Or.inr (Or.inr hzB)⟩
          rw [hEq]
          obtain ⟨x, hx, hAX⟩ := hNbrA
          have hU := isConnectedSubgraph_union_of_nonempty_inter
            (hPairConn (Or.inl hAX)) (hSubGplus hConn) (bridge := x) (by simp) hx
          have hUEq : ({uA, x} : Finset V) ∪ blkInner = insert uA blkInner := by
            ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ((rfl | rfl) | hz) <;> [exact Or.inl rfl; exact Or.inr hx; exact Or.inr hz]
            · rintro (rfl | hz) <;> [exact Or.inl (Or.inl rfl); exact Or.inr hz]
          rwa [hUEq] at hU
        · by_cases hyB : y ∈ blkInner
          · rcases hBiOrSingle with hSingle | hBlkBi
            · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hSingle
              have hyEq : y = x := Finset.mem_singleton.mp hyB
              subst hyEq
              have hEq : Vset.erase y = {uA, cutV} := by
                ext z; simp only [Vset, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hzY, rfl | rfl | rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; exact absurd rfl hzY]
                · rintro (rfl | rfl) <;> [exact ⟨Ne.symm hyA, Or.inl rfl⟩; exact ⟨Ne.symm hyC, Or.inr (Or.inl rfl)⟩]
              rw [hEq]
              exact hPairConn hAdjAC
            · have hBlkErase := hSubGplus (by
                simpa [Finset.sdiff_singleton_eq_erase] using hBlkBi.2 {y} (by simp))
              have hU := isConnectedSubgraph_union_of_nonempty_inter
                (hPairConn hAdjAC) hBlkErase (bridge := cutV) (by simp)
                (Finset.mem_erase.mpr ⟨Ne.symm hyC, Finset.mem_insert_self _ _⟩)
              have hUEq : ({uA, cutV} : Finset V) ∪ (insert cutV blkInner).erase y = Vset.erase y := by
                ext z; simp only [Vset, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ((rfl | rfl) | ⟨hzY, rfl | hzB⟩)
                  · exact ⟨Ne.symm hyA, Or.inl rfl⟩
                  · exact ⟨Ne.symm hyC, Or.inr (Or.inl rfl)⟩
                  · exact ⟨hzY, Or.inr (Or.inl rfl)⟩
                  · exact ⟨hzY, Or.inr (Or.inr hzB)⟩
                · rintro ⟨hzY, rfl | rfl | hzB⟩
                  · exact Or.inl (Or.inl rfl)
                  · exact Or.inl (Or.inr rfl)
                  · exact Or.inr ⟨hzY, Or.inr hzB⟩
              rwa [hUEq] at hU
          · have hyNotV : y ∉ Vset := by simp [Vset, hyA, hyC, hyB]
            rw [Finset.erase_eq_of_notMem hyNotV]
            obtain ⟨x, hx, hAX⟩ := hNbrA
            have hJoinA := isConnectedSubgraph_union_of_nonempty_inter (hPairConn hAdjAC) (hPairConn (Or.inl hAX))
              (bridge := uA) (by simp) (by simp)
            have hJoinB := isConnectedSubgraph_union_of_nonempty_inter hJoinA (hSubGplus hConn)
              (bridge := x) (by simp) hx
            have hUEq : ({uA, cutV} ∪ {uA, x}) ∪ blkInner = Vset := by
              ext z; simp only [Vset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (((rfl | rfl) | (rfl | rfl)) | hz)
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl rfl
                · exact Or.inr (Or.inr hx)
                · exact Or.inr (Or.inr hz)
              · rintro (rfl | rfl | hz)
                · exact Or.inl (Or.inl (Or.inl rfl))
                · exact Or.inl (Or.inl (Or.inr rfl))
                · exact Or.inr hz
            rwa [hUEq] at hJoinB
    by_cases hEmpty : cut = ∅
    · rw [hEmpty, Finset.sdiff_empty]
      have hU := isConnectedSubgraph_union_of_nonempty_inter (hEraseConn uA) (hEraseConn cutV)
        (bridge := hConn.1.choose)
        (Finset.mem_erase.mpr ⟨fun h => huA (h ▸ hConn.1.choose_spec),
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hConn.1.choose_spec)⟩)
        (Finset.mem_erase.mpr ⟨fun h => hCutNot (h ▸ hConn.1.choose_spec),
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hConn.1.choose_spec)⟩)
      have hUEq : Vset.erase uA ∪ Vset.erase cutV = Vset := by
        ext z; simp only [Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (⟨_, hz⟩ | ⟨_, hz⟩) <;> exact hz
        · intro hz
          by_cases hzA : z = uA
          · exact Or.inr ⟨hzA ▸ hNe, hz⟩
          · exact Or.inl ⟨hzA, hz⟩
      rwa [hUEq] at hU
    · have hCardEq : cut.card = 1 := by
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty); omega
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hCardEq
      simpa [Finset.sdiff_singleton_eq_erase] using hEraseConn y
  exact isVertexConnected_induced_of_subgraph hSubBi

/-- In a biconnected graph `G` with cycle `cyc` and a component `comp` of `G - V(cyc)` of size
`≥ 2`, there exists a maximum strong attachment `strongSet` of `comp` to `cyc` with
`2 ≤ strongSet.card`. -/
lemma exists_max_strongAttachment_of_biconnected_comp {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {comp : Finset V} (hBi : IsVertexConnected G 2) (hCyc : IsSimpleCycle G cyc)
    (hComp : IsComponentOf G (Finset.univ \ cyc.toFinset) comp) (hCard : 2 ≤ comp.card) :
    ∃ strongSet : Finset V,
      IsStrongAttachment G cyc comp strongSet ∧ 2 ≤ strongSet.card ∧
      ∀ other : Finset V, IsStrongAttachment G cyc comp other → other.card ≤ strongSet.card := by
  have hCycCard : 2 ≤ cyc.toFinset.card := by
    rw [List.toFinset_card_of_nodup hCyc.2.1]; have := hCyc.1; omega
  have hFans : ∀ v ∈ comp, HasFanTo G v cyc.toFinset 2 := fun v hv =>
    hasFanTo_of_isVertexConnected hBi hCycCard (Finset.mem_sdiff.mp (hComp.1 hv)).2
  exact exists_max_strongAttachment hCyc.2.1 (le_refl 2)
    (exists_indep_edges_of_comp_fans hComp hFans hCard)

end AuxiliaryGraphs

section MutualInduction

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Construct an `IsThroughPath G comp src dst ([src] ++ innerP ++ [dst])` from a simple path
`innerP` inside `comp` whose endpoints are adjacent to `src, dst ∉ comp` (`src ≠ dst`). -/
lemma isThroughPath_of_inner_path {G : SimpleGraph V} {comp : Finset V} {src dst xA xB : V}
    (hNe : src ≠ dst) (hSrcNot : src ∉ comp) (hDstNot : dst ∉ comp)
    (hAdjA : G.Adj src xA) (hAdjB : G.Adj dst xB)
    {innerP : List V} (hInner : PathInSubgraph G comp innerP)
    (hHead : innerP.head? = some xA) (hEnd : innerP.getLast? = some xB) :
    IsThroughPath G comp src dst ([src] ++ innerP ++ [dst]) := by
  have hPos := isSimplePath_length_pos hInner.1
  let full := [src] ++ innerP ++ [dst]
  have hLen : full.length = innerP.length + 2 := by simp [full]
  have hNodup : full.Nodup := by
    simp only [full, List.nodup_append, List.nodup_singleton, List.mem_singleton, true_and]
    refine ⟨⟨hInner.1.2.1, fun a ha b hb hEq => hSrcNot (ha ▸ hEq ▸ hInner.2 b hb)⟩,
      fun a ha b hb hEq => ?_⟩
    rcases List.mem_append.mp ha with haS | haI
    · exact hNe ((List.mem_singleton.mp haS).symm.trans (hEq.trans hb))
    · exact hDstNot (hb ▸ hEq ▸ hInner.2 a haI)
  have hGetInner : ∀ (k : ℕ) (hk : k < innerP.length), full[k + 1]'(by omega) = innerP[k]'hk := by
    intro k hk
    simp only [full]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
    simp
  have hPath : IsSimplePathBetween G src dst full := by
    refine ⟨⟨by intro hNil; have := congrArg List.length hNil; simp [hLen] at this,
      hNodup, fun idx hIdx => ?_⟩, by simp [full], ?_⟩
    · by_cases hAtOrigin : idx = 0
      · subst hAtOrigin
        have hA : full[0]'(by omega) = src := by simp [full]
        have hB : full[1]'(by omega) = xA := by
          rw [hGetInner 0 hPos]
          exact isSimplePath_head_getElem ⟨hInner.1, hHead, hEnd⟩ hPos
        rw [hA, hB]; exact hAdjA
      · by_cases hAtEnd : idx + 1 = full.length - 1
        · have hA : full[idx]'(by omega) = xB := by
            have hEq : full[idx]'(by omega) = full[(innerP.length - 1) + 1]'(by omega) := by congr 1; omega
            rw [hEq, hGetInner (innerP.length - 1) (by omega)]
            exact isSimplePath_end_getElem ⟨hInner.1, hHead, hEnd⟩ hPos
          have hB : full[idx + 1]'hIdx = dst := by
            simp only [full]
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_append, List.length_singleton]
            have hZ : idx + 1 - (1 + innerP.length) = 0 := by omega
            simp [hZ]
          rw [hA, hB]; exact SimpleGraph.Adj.symm hAdjB
        · have hA : full[idx]'(by omega) = innerP[idx - 1]'(by omega) := by
            have hEq : full[idx]'(by omega) = full[(idx - 1) + 1]'(by omega) := by congr 1; omega
            rw [hEq, hGetInner (idx - 1) (by omega)]
          have hB : full[idx + 1]'hIdx = innerP[(idx - 1) + 1]'(by omega) := by
            have hEq : full[idx + 1]'hIdx = full[((idx - 1) + 1) + 1]'(by omega) := by congr 1; omega
            rw [hEq, hGetInner ((idx - 1) + 1) (by omega)]
          rw [hA, hB]
          exact hInner.1.2.2 (idx - 1) (by omega)
    · rw [show full = ([src] ++ innerP) ++ [dst] from rfl,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil dst []), List.getLast?_singleton]
  refine ⟨hPath, hNe, by change 3 ≤ full.length; omega, fun idx hLo hHi => ?_⟩
  change idx + 1 < full.length at hHi
  change full[idx]'(by omega) ∈ comp
  have hEq : full[idx]'(by omega) = innerP[idx - 1]'(by omega) := by
    have hE : full[idx]'(by omega) = full[(idx - 1) + 1]'(by omega) := by congr 1; omega
    rw [hE, hGetInner (idx - 1) (by omega)]
  rw [hEq]
  exact hInner.2 _ (List.getElem_mem (n := idx - 1) (by omega))

/-- For a longest anchored cycle `cyc` and a linear segment `posA < posB` avoiding the wrap edge,
any through-path `path` of `comp` between `cyc[posA]` and `cyc[posB]` satisfies
`(path.length - 1) + 2 * |weak ∩ (posA, posB)| ≤ posB - posA`. -/
lemma linear_segment_ge_through_add_double_weak {G : SimpleGraph V} [DecidableRel G.Adj]
    {anchorA anchorB : V} {cyc : List V} {comp weakSet : Finset V}
    (hAnc : IsAnchoredCycle G anchorA anchorB cyc)
    (hMax : ∀ other : List V, IsAnchoredCycle G anchorA anchorB other → other.length ≤ cyc.length)
    (hConn : IsConnectedSubgraph G comp) (hDisj : Disjoint comp cyc.toFinset)
    (hWeakSub : weakSet ⊆ openNeighborhood G comp cyc.toFinset) :
    ∀ (gap : ℕ) (posA posB : Fin cyc.length),
      posA.val < posB.val → posB.val - posA.val = gap →
      ∀ (path : List V), IsThroughPath G comp (cyc[posA.val]'posA.isLt) (cyc[posB.val]'posB.isLt) path →
        (path.length - 1) +
          2 * ((Finset.univ : Finset (Fin cyc.length)).filter (fun pos : Fin cyc.length =>
            cyc[pos.val]'pos.isLt ∈ weakSet ∧ posA.val < pos.val ∧ pos.val < posB.val)).card ≤
          posB.val - posA.val := by
  intro gap
  induction gap using Nat.strong_induction_on with
  | _ gap ih =>
    intro posA posB hLt hGap path hPath
    let innerWeak := (Finset.univ : Finset (Fin cyc.length)).filter (fun pos : Fin cyc.length =>
      cyc[pos.val]'pos.isLt ∈ weakSet ∧ posA.val < pos.val ∧ pos.val < posB.val)
    by_cases hEmpty : innerWeak = ∅
    · have hCard : innerWeak.card = 0 := by simp [hEmpty]
      have hBase := linear_dist_ge_through_of_longest_anchored hAnc hMax hDisj hLt hPath
      change (path.length - 1) + 2 * innerWeak.card ≤ posB.val - posA.val
      omega
    · obtain ⟨posP, hPosP⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      have hPProp := (Finset.mem_filter.mp hPosP).2
      have hPMem : cyc[posP.val]'posP.isLt ∈ openNeighborhood G comp cyc.toFinset :=
        hWeakSub hPProp.1
      obtain ⟨_, attach, hAttachComp, hAttachAdj⟩ := mem_openNeighborhood.mp hPMem
      have hANotComp : cyc[posA.val]'posA.isLt ∉ comp :=
        Finset.disjoint_right.mp hDisj (List.mem_toFinset.mpr (List.getElem_mem posA.isLt))
      have hBNotComp : cyc[posB.val]'posB.isLt ∉ comp :=
        Finset.disjoint_right.mp hDisj (List.mem_toFinset.mpr (List.getElem_mem posB.isLt))
      have hPNotComp : cyc[posP.val]'posP.isLt ∉ comp :=
        Finset.disjoint_right.mp hDisj (List.mem_toFinset.mpr (List.getElem_mem posP.isLt))
      have hPNeA : cyc[posP.val]'posP.isLt ≠ cyc[posA.val]'posA.isLt := fun hEq => by
        have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hEq; omega
      have hPNeB : cyc[posP.val]'posP.isLt ≠ cyc[posB.val]'posB.isLt := fun hEq => by
        have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hEq; omega
      obtain ⟨leftPath, rightPath, hLeftPath, hRightPath, hSplit⟩ :=
        through_path_split_via_neighbor hConn hANotComp hBNotComp hPNotComp hPNeA hPNeB
          hPath hAttachComp (SimpleGraph.Adj.symm hAttachAdj)
      have hLeftBound := ih (posP.val - posA.val) (by omega) posA posP hPProp.2.1 rfl leftPath hLeftPath
      have hRightBound := ih (posB.val - posP.val) (by omega) posP posB hPProp.2.2 rfl rightPath hRightPath
      let leftSet := (Finset.univ : Finset (Fin cyc.length)).filter (fun pos : Fin cyc.length =>
        cyc[pos.val]'pos.isLt ∈ weakSet ∧ posA.val < pos.val ∧ pos.val < posP.val)
      let rightSet := (Finset.univ : Finset (Fin cyc.length)).filter (fun pos : Fin cyc.length =>
        cyc[pos.val]'pos.isLt ∈ weakSet ∧ posP.val < pos.val ∧ pos.val < posB.val)
      have hPart : innerWeak = insert posP (leftSet ∪ rightSet) := by
        ext q
        simp only [innerWeak, leftSet, rightSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨hqW, hqLo, hqHi⟩
          by_cases hEq : q = posP
          · exact Or.inl hEq
          · have hValNe : q.val ≠ posP.val := fun h => hEq (Fin.ext h)
            by_cases hSide : q.val < posP.val
            · exact Or.inr (Or.inl ⟨hqW, hqLo, hSide⟩)
            · exact Or.inr (Or.inr ⟨hqW, by omega, hqHi⟩)
        · rintro (rfl | ⟨hqW, hqLo, hqHi⟩ | ⟨hqW, hqLo, hqHi⟩)
          · exact hPProp
          · exact ⟨hqW, hqLo, by omega⟩
          · exact ⟨hqW, by omega, hqHi⟩
      have hDisjLR : Disjoint leftSet rightSet := by
        rw [Finset.disjoint_left]
        intro q hqL hqR
        have hL := (Finset.mem_filter.mp hqL).2.2.2
        have hR := (Finset.mem_filter.mp hqR).2.2.1
        omega
      have hPNotLR : posP ∉ leftSet ∪ rightSet := by
        simp only [leftSet, rightSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hCardEq : innerWeak.card = 1 + leftSet.card + rightSet.card := by
        rw [hPart, Finset.card_insert_of_notMem hPNotLR, Finset.card_union_of_disjoint hDisjLR]
        omega
      change (path.length - 1) + 2 * innerWeak.card ≤ posB.val - posA.val
      change (leftPath.length - 1) + 2 * leftSet.card ≤ posP.val - posA.val at hLeftBound
      change (rightPath.length - 1) + 2 * rightSet.card ≤ posB.val - posP.val at hRightBound
      omega

/-- Unified segment summation for an anchored longest cycle (`eq:24-case1-cycle-sum` and
`Case 3, h ≥ 2`): given a strong attachment `strongSet` (`2 ≤ strongSet.card`) and a through-path
`chosenPath` for segment `0` (`idxs[0] → idxs[1]`), sums all `t` segments with weak attachments. -/
lemma anchored_cycle_len_ge_linear_and_wrap {G : SimpleGraph V} [DecidableRel G.Adj]
    {anchorA anchorB : V} {cyc : List V} {comp strongSet : Finset V}
    (hAnc : IsAnchoredCycle G anchorA anchorB cyc)
    (hMax : ∀ other : List V, IsAnchoredCycle G anchorA anchorB other → other.length ≤ cyc.length)
    (hConn : IsConnectedSubgraph G comp) (hDisj : Disjoint comp cyc.toFinset)
    (hStrong : IsStrongAttachment G cyc comp strongSet) (hStrongGe : 2 ≤ strongSet.card)
    (chosenPath : List V)
    (hChosen : let idxs := sortedCycleIndices cyc strongSet
      have hGe : 2 ≤ idxs.length := by
        rw [sortedCycleIndices_length hAnc.1.2.1 (Finset.Subset.trans hStrong.1 openNeighborhood_subset)]
        exact hStrongGe
      IsThroughPath G comp
        (cyc[(idxs[0]'(by omega)).val]'(idxs[0]'(by omega)).isLt)
        (cyc[(idxs[1]'(by omega)).val]'(idxs[1]'(by omega)).isLt) chosenPath) :
    ∃ weakWrapVerts : Finset V,
      weakWrapVerts ⊆ openNeighborhood G comp cyc.toFinset \ strongSet ∧
      3 * (strongSet.card - 2) + (chosenPath.length - 1) + 3 +
          2 * (openNeighborhood G comp cyc.toFinset \ strongSet).card ≤
        cyc.length + (({anchorA, anchorB} : Finset V) ∩ strongSet).card +
          (({anchorA, anchorB} : Finset V) ∩ weakWrapVerts).card := by
  classical
  let weakSet := openNeighborhood G comp cyc.toFinset \ strongSet
  let idxs := sortedCycleIndices cyc strongSet
  have hStrongCyc : strongSet ⊆ cyc.toFinset := Finset.Subset.trans hStrong.1 openNeighborhood_subset
  have hIdxsLen : idxs.length = strongSet.card :=
    sortedCycleIndices_length hAnc.1.2.1 hStrongCyc
  have hPosLen : 0 < idxs.length := by omega
  let posHi := idxs[idxs.length - 1]'(Nat.sub_lt hPosLen Nat.zero_lt_one)
  let posLo := idxs[0]'hPosLen
  let weakWrapPos := (Finset.univ : Finset (Fin cyc.length)).filter (fun pos : Fin cyc.length =>
    cyc[pos.val]'pos.isLt ∈ weakSet ∧ inOpenCycleArc cyc.length posHi.val posLo.val pos.val)
  let weakWrapVerts := weakWrapPos.image (fun pos : Fin cyc.length => cyc[pos.val]'pos.isLt)
  have hWrapSubWeak : weakWrapVerts ⊆ weakSet := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
    exact (Finset.mem_filter.mp hp).2.1
  refine ⟨weakWrapVerts, hWrapSubWeak, ?_⟩
  have hWeakCyc : weakSet ⊆ cyc.toFinset :=
    Finset.Subset.trans Finset.sdiff_subset openNeighborhood_subset
  have hSWDisj : Disjoint strongSet weakSet := Finset.disjoint_sdiff
  have hSegSum := cycle_len_eq_sum_segments hAnc.1.2.1 hStrongCyc hStrongGe
  have hWeakSum := card_eq_sum_inOpenCycleArc hAnc.1.2.1 hStrongCyc hWeakCyc hSWDisj hStrongGe
  -- Define segment length and weak count at each index `r : Fin idxs.length`
  let segLen : Fin idxs.length → ℕ := fun r =>
    cycleDist cyc.length (idxs[r.val]'r.isLt).val
      (idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val
  let segWeak : Fin idxs.length → ℕ := fun r =>
    ((Finset.univ : Finset (Fin cyc.length)).filter (fun pos : Fin cyc.length =>
      cyc[pos.val]'pos.isLt ∈ weakSet ∧
      inOpenCycleArc cyc.length (idxs[r.val]'r.isLt).val
        (idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val pos.val)).card
  have hSumSeg : ∑ r : Fin idxs.length, segLen r = cyc.length := hSegSum
  have hSumWeak : weakSet.card = ∑ r : Fin idxs.length, segWeak r := by
    convert hWeakSum using 2
  let rInit : Fin idxs.length := ⟨0, hPosLen⟩
  let rWrap : Fin idxs.length := ⟨idxs.length - 1, Nat.sub_lt hPosLen Nat.zero_lt_one⟩
  have hInitNeWrap : rInit ≠ rWrap := by
    intro hEq
    have := congrArg Fin.val hEq
    dsimp [rInit, rWrap] at this
    omega
  -- Linear segment bound for `r < idxs.length - 1`: `inOpenCycleArc` equals `(lo < pos < hi)`
  have hLinearEq : ∀ (r : Fin idxs.length) (hrLt : r.val + 1 < idxs.length),
      let pA := idxs[r.val]'r.isLt
      let pB := idxs[r.val + 1]'hrLt
      segLen r = pB.val - pA.val ∧
      segWeak r = ((Finset.univ : Finset (Fin cyc.length)).filter (fun pos : Fin cyc.length =>
        cyc[pos.val]'pos.isLt ∈ weakSet ∧ pA.val < pos.val ∧ pos.val < pB.val)).card := by
    intro r hrLt
    dsimp only
    have hMod : (r.val + 1) % idxs.length = r.val + 1 := Nat.mod_eq_of_lt hrLt
    have hLtVal : (idxs[r.val]'r.isLt).val < (idxs[r.val + 1]'hrLt).val :=
      sortedCycleIndices_getElem_lt r.isLt hrLt (by omega)
    constructor
    · dsimp only [segLen]
      simp only [hMod]
      unfold cycleDist
      simp [Nat.le_of_lt hLtVal]
    · dsimp only [segWeak]
      refine Finset.card_bij (fun pos _ => pos) (fun pos hpos => ?_) (fun _ _ _ _ h => h) (fun pos hpos => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpos ⊢
        refine ⟨hpos.1, ?_⟩
        have hOpen := hpos.2
        simp only [hMod, inOpenCycleArc] at hOpen
        unfold cycleDist at hOpen
        have hPosLt := pos.isLt
        have hHiLt := (idxs[r.val + 1]'hrLt).isLt
        split_ifs at hOpen <;> omega
      · refine ⟨pos, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpos ⊢
        refine ⟨hpos.1, ?_⟩
        simp only [hMod, inOpenCycleArc]
        unfold cycleDist
        have hPosLt := pos.isLt
        have hHiLt := (idxs[r.val + 1]'hrLt).isLt
        split_ifs <;> omega
  -- Bound on `rInit`: `chosenPath.length - 1 + 2 * segWeak rInit ≤ segLen rInit`
  have hBoundInit : (chosenPath.length - 1) + 2 * segWeak rInit ≤ segLen rInit := by
    have hLin := hLinearEq rInit (by dsimp [rInit]; omega)
    rw [hLin.1, hLin.2]
    have hLtVal : (idxs[0]'hPosLen).val < (idxs[1]'(by omega)).val :=
      sortedCycleIndices_getElem_lt hPosLen (by dsimp only [idxs] at hIdxsLen ⊢; omega) (by omega)
    exact linear_segment_ge_through_add_double_weak hAnc hMax hConn hDisj Finset.sdiff_subset
      _ (idxs[0]'hPosLen) (idxs[1]'(by omega)) hLtVal rfl chosenPath hChosen
  -- Bound on every other linear segment `r ≠ rInit`, `r ≠ rWrap`: `3 + 2 * segWeak r ≤ segLen r`
  have hBoundOther : ∀ r : Fin idxs.length, r ≠ rInit → r ≠ rWrap →
      3 + 2 * segWeak r ≤ segLen r := by
    intro r hrI hrW
    have hrLt : r.val + 1 < idxs.length := by
      have := r.isLt
      have hNeW : r.val ≠ idxs.length - 1 := fun h => hrW (Fin.ext h)
      omega
    have hLin := hLinearEq r hrLt
    rw [hLin.1, hLin.2]
    have hMod : (r.val + 1) % (sortedCycleIndices cyc strongSet).length = r.val + 1 :=
      Nat.mod_eq_of_lt hrLt
    have hStrongPair := hStrong.2.2 r
    simp only [hMod] at hStrongPair
    obtain ⟨hUNe, xA, hxA, xB, hxB, hxNe, hAdjA, hAdjB⟩ := hStrongPair
    obtain ⟨innerP, hInnerP, hIH, hIE⟩ := hConn.2 xA hxA xB hxB
    have hInnerLen : 2 ≤ innerP.length :=
      isSimplePathBetween_length_ge_pair ⟨hInnerP.1, hIH, hIE⟩ hxNe
    have hANotComp : cyc[(idxs[r.val]'r.isLt).val]'(idxs[r.val]'r.isLt).isLt ∉ comp :=
      Finset.disjoint_right.mp hDisj (List.mem_toFinset.mpr (List.getElem_mem _))
    have hBNotComp : cyc[(idxs[r.val + 1]'hrLt).val]'(idxs[r.val + 1]'hrLt).isLt ∉ comp :=
      Finset.disjoint_right.mp hDisj (List.mem_toFinset.mpr (List.getElem_mem _))
    have hThrough := isThroughPath_of_inner_path hUNe hANotComp hBNotComp hAdjA hAdjB hInnerP hIH hIE
    have hLtVal : (idxs[r.val]'r.isLt).val < (idxs[r.val + 1]'hrLt).val :=
      sortedCycleIndices_getElem_lt r.isLt hrLt (by omega)
    have hSegB := linear_segment_ge_through_add_double_weak (weakSet := weakSet) hAnc hMax hConn hDisj
      Finset.sdiff_subset _ (idxs[r.val]'r.isLt) (idxs[r.val + 1]'hrLt) hLtVal rfl _ hThrough
    simp only [List.length_append, List.length_singleton] at hSegB
    omega
  -- Bound on `rWrap`: from `wrap_segment_bound_of_longest_anchored`
  have hBoundWrap : 3 + 2 * segWeak rWrap ≤
      segLen rWrap + (({anchorA, anchorB} : Finset V) ∩ strongSet).card +
        (({anchorA, anchorB} : Finset V) ∩ weakWrapVerts).card := by
    have hWrap := wrap_segment_bound_of_longest_anchored hAnc hMax hConn hDisj
      hStrong.1 hStrongGe Finset.sdiff_subset hSWDisj
    have hModW : ((idxs.length - 1) + 1) % idxs.length = 0 := by
      have : idxs.length - 1 + 1 = idxs.length := by omega
      rw [this, Nat.mod_self]
    have hSegLenW : segLen rWrap = cycleDist cyc.length posHi.val posLo.val := by
      dsimp only [segLen, rWrap, posHi, posLo]
      simp only [hModW]
    have hSegWeakW : segWeak rWrap = weakWrapPos.card := by
      dsimp only [segWeak, rWrap, weakWrapPos, posHi, posLo]
      congr 1
      refine Finset.filter_congr fun pos _ => ?_
      simp only [hModW]
    rw [hSegLenW, hSegWeakW]
    exact hWrap
  -- Sum the per-segment lower bounds over `Finset.univ : Finset (Fin idxs.length)`
  let restSet : Finset (Fin idxs.length) := Finset.univ \ {rInit, rWrap}
  have hRestCard : restSet.card = strongSet.card - 2 := by
    have hPairCard : ({rInit, rWrap} : Finset (Fin idxs.length)).card = 2 :=
      Finset.card_pair hInitNeWrap
    have hSub : ({rInit, rWrap} : Finset (Fin idxs.length)) ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hSub, Finset.card_fin, hPairCard, hIdxsLen]
  have hSumSplit : ∀ f : Fin idxs.length → ℕ,
      ∑ r : Fin idxs.length, f r = f rInit + f rWrap + ∑ r ∈ restSet, f r := by
    intro f
    have hUnion : Finset.univ = ({rInit, rWrap} : Finset (Fin idxs.length)) ∪ restSet := by
      ext r; simp [restSet]
    have hDisjU : Disjoint ({rInit, rWrap} : Finset (Fin idxs.length)) restSet :=
      Finset.disjoint_sdiff
    conv_lhs => rw [hUnion]
    rw [Finset.sum_union hDisjU, Finset.sum_pair hInitNeWrap]
  have hRestBound : 3 * restSet.card + 2 * (∑ r ∈ restSet, segWeak r) ≤ ∑ r ∈ restSet, segLen r := by
    calc
      3 * restSet.card + 2 * (∑ r ∈ restSet, segWeak r)
          = ∑ r ∈ restSet, (3 + 2 * segWeak r) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm, Finset.mul_sum]
      _ ≤ ∑ r ∈ restSet, segLen r := Finset.sum_le_sum fun r hr => by
            rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hr
            exact hBoundOther r (fun h => hr.2 (Or.inl h)) (fun h => hr.2 (Or.inr h))
  rw [hSumSplit segLen] at hSumSeg
  rw [hSumSplit segWeak] at hSumWeak
  rw [hRestCard] at hRestBound
  change 3 * (strongSet.card - 2) + (chosenPath.length - 1) + 3 + 2 * weakSet.card ≤
    cyc.length + (({anchorA, anchorB} : Finset V) ∩ strongSet).card +
      (({anchorA, anchorB} : Finset V) ∩ weakWrapVerts).card
  omega

/-- If a longest anchored `(x, y)`-cycle in a biconnected graph `G` with `G.Adj x y` has length `3`,
then `G - {x, y}` has no edges, contradicting `(order - 3) * 2 < ∑_{v ∉ {x,y,z}} deg(v)`.
This simultaneously resolves both `order = 4` and `c = 3` in `thm:24`. -/
lemma avg_deg_path_small_cycle_absurd {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y z : V} (hBi : IsVertexConnected G 2)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hAdjXY : G.Adj x y)
    {cyc : List V}
    (hMax : ∀ other : List V, IsAnchoredCycle G x y other → other.length ≤ cyc.length)
    (hLenEq : cyc.length = 3)
    (hLt : (Fintype.card V - 3) * (cyc.length - 1) <
      ∑ v ∈ (Finset.univ : Finset V) \ {x, y, z}, G.degree v) : False := by
  classical
  -- First prove `G - {x, y}` has no edges!
  have hNoEdge : ∀ a b : V, a ∉ ({x, y} : Finset V) → b ∉ ({x, y} : Finset V) → ¬ G.Adj a b := by
    intro a b haOut hbOut hAdjAB
    have hab : a ≠ b := fun h => G.loopless.irrefl a (h ▸ hAdjAB)
    -- Every separator between `{a, b}` and `{x, y}` has size `≥ 2`
    have hSep : ∀ sep : Finset V, IsSeparator G {a, b} {x, y} sep → 2 ≤ sep.card := by
      intro sep hSep
      by_contra hLtSep
      push Not at hLtSep
      have hGConn := hBi.2 sep hLtSep
      have hABRem : ({a, b} \ sep : Finset V).Nonempty := by
        apply Finset.card_pos.mp
        have := Finset.card_sdiff_add_card_inter ({a, b} : Finset V) sep
        have := Finset.card_le_card (Finset.inter_subset_right : ({a, b} : Finset V) ∩ sep ⊆ sep)
        rw [Finset.card_pair hab] at *; omega
      have hXYRem : ({x, y} \ sep : Finset V).Nonempty := by
        apply Finset.card_pos.mp
        have := Finset.card_sdiff_add_card_inter ({x, y} : Finset V) sep
        have := Finset.card_le_card (Finset.inter_subset_right : ({x, y} : Finset V) ∩ sep ⊆ sep)
        rw [Finset.card_pair hxy] at *; omega
      obtain ⟨sA, hsA⟩ := hABRem
      obtain ⟨sX, hsX⟩ := hXYRem
      rw [Finset.mem_sdiff] at hsA hsX
      obtain ⟨p, hp, hH, hE⟩ := hGConn.2 sA (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsA.2⟩)
        sX (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsX.2⟩)
      obtain ⟨w, hwP, hwSep⟩ := hSep p hp.1 ⟨sA, hsA.1, hH⟩ ⟨sX, hsX.1, hE⟩
      exact (Finset.mem_sdiff.mp (hp.2 w hwP)).2 hwSep
    obtain ⟨paths, hPaths, hDisj⟩ := menger_vertex_disjoint_paths G {a, b} {x, y} 2 hSep
    -- Trim each path from its last hit of `{a, b}` to its earliest hit of `{x, y}`!
    have hTrim : ∀ idx : Fin 2, ∃ u ∈ ({a, b} : Finset V), ∃ v ∈ ({x, y} : Finset V),
        ∃ q : List V, IsSimplePathBetween G u v q ∧ (∀ w ∈ q, w ∈ paths idx) ∧
          (∀ w ∈ q, w ∈ ({a, b} : Finset V) → w = u) ∧
          (∀ w ∈ q, w ∈ ({x, y} : Finset V) → w = v) := by
      intro idx
      obtain ⟨hP, ⟨uBase, huBase, hHead⟩, ⟨vBase, hvBase, hEnd⟩⟩ := hPaths idx
      have hHitXY : ∃ k : ℕ, ∃ hk : k < (paths idx).length, (paths idx)[k]'hk ∈ ({x, y} : Finset V) := by
        have hPos := isSimplePath_length_pos hP
        exact ⟨(paths idx).length - 1, by omega, by
          rw [isSimplePath_end_getElem ⟨hP, hHead, hEnd⟩ hPos]; exact hvBase⟩
      let hiIdx := Nat.find hHitXY
      obtain ⟨hHiLt, hHiMem⟩ := Nat.find_spec hHitXY
      let pref := subpath (paths idx) 0 hiIdx
      have hPref := isSimplePathBetween_subpath hP (Nat.zero_le hiIdx) hHiLt
      have hPrefLen : pref.length = hiIdx + 1 := by
        simpa [pref] using subpath_length (Nat.zero_le hiIdx) hHiLt
      -- Find the largest index `loIdx ≤ hiIdx` where `pref[loIdx] ∈ {a, b}`
      let abIndices := (Finset.univ : Finset (Fin pref.length)).filter
        (fun k : Fin pref.length => pref[k.val]'k.isLt ∈ ({a, b} : Finset V))
      have hOriginIn : (⟨0, by omega⟩ : Fin pref.length) ∈ abIndices := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hEqOrigin : pref[0]'(by omega) = uBase := by
          have hPathInit := isSimplePath_head_getElem ⟨hP, hHead, hEnd⟩ (by omega)
          have hSubOrigin := subpath_getElem (path := paths idx) (lo := 0) (hi := hiIdx) (idx := 0)
            (by rw [subpath_length (Nat.zero_le hiIdx) hHiLt]; omega)
          simpa [pref, hPathInit] using hSubOrigin
        rw [hEqOrigin]; exact huBase
      let loFin := abIndices.max' ⟨⟨0, by omega⟩, hOriginIn⟩
      have hLoIn := abIndices.max'_mem ⟨⟨0, by omega⟩, hOriginIn⟩
      have hLoMem : pref[loFin.val]'loFin.isLt ∈ ({a, b} : Finset V) := (Finset.mem_filter.mp hLoIn).2
      let seg := subpath pref loFin.val (pref.length - 1)
      have hLoLtPref : loFin.val < pref.length := loFin.isLt
      have hPrefLen' : (subpath (paths idx) 0 hiIdx).length = hiIdx + 1 := hPrefLen
      have hSeg := isSimplePathBetween_subpath hPref.1 (by omega : loFin.val ≤ pref.length - 1)
        (by change pref.length - 1 < pref.length; omega)
      have hSegEnd : pref[pref.length - 1]'(by omega) = (paths idx)[hiIdx]'hHiLt := by
        have hSub := subpath_getElem (path := paths idx) (lo := 0) (hi := hiIdx) (idx := pref.length - 1)
          (by omega)
        have hIdxEq : 0 + (pref.length - 1) = hiIdx := by omega
        simpa [pref, hIdxEq] using hSub
      refine ⟨pref[loFin.val]'loFin.isLt, hLoMem, (paths idx)[hiIdx]'hHiLt, hHiMem, seg,
        ?_, fun w hw => subpath_mem (subpath_mem hw), ?_, ?_⟩
      · rw [← hSegEnd]
        exact hSeg
      · intro w hw hwAB
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
        have hSegLen : seg.length = (pref.length - 1) - loFin.val + 1 :=
          subpath_length (by omega) (by omega)
        have hGet : seg[k]'hk = pref[loFin.val + k]'(by omega) := by
          simpa [seg] using subpath_getElem (path := pref) (lo := loFin.val) (hi := pref.length - 1)
            (idx := k) (by simpa [seg] using hk)
        rw [hGet] at hwAB ⊢
        have hInAB : (⟨loFin.val + k, by omega⟩ : Fin pref.length) ∈ abIndices :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwAB⟩
        have hLe := Finset.le_max' abIndices ⟨loFin.val + k, by omega⟩ hInAB
        have hKOrigin : k = 0 := by
          change loFin.val + k ≤ loFin.val at hLe; omega
        simp [hKOrigin]
      · intro w hw hwXY
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
        have hSegLen : seg.length = (pref.length - 1) - loFin.val + 1 :=
          subpath_length (by omega) (by omega)
        have hGet : seg[k]'hk = (paths idx)[loFin.val + k]'(by omega) := by
          have hGraphA : seg[k]'hk = pref[loFin.val + k]'(by omega) := by
            simpa [seg] using subpath_getElem (path := pref) (lo := loFin.val) (hi := pref.length - 1)
              (idx := k) (by simpa [seg] using hk)
          have hGraphB : pref[loFin.val + k]'(by omega) = (paths idx)[loFin.val + k]'(by omega) := by
            simpa [pref] using subpath_getElem (path := paths idx) (lo := 0) (hi := hiIdx)
              (idx := loFin.val + k) (by omega)
          exact hGraphA.trans hGraphB
        rw [hGet] at hwXY ⊢
        have hNotLt : ¬ loFin.val + k < hiIdx := fun hLt =>
          Nat.find_min hHitXY hLt ⟨by omega, hwXY⟩
        have hEqHi : loFin.val + k = hiIdx := by omega
        simp [hEqHi]
    obtain ⟨uL, huL, vL, hvL, qL, hqL, hqLSub, _, _⟩ := hTrim ⟨0, by omega⟩
    obtain ⟨uR, huR, vR, hvR, qR, hqR, hqRSub, _, _⟩ := hTrim ⟨1, by omega⟩
    have hDisjLR : ∀ w ∈ qL, w ∉ qR := fun w hwL hwR =>
      hDisj ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) w (hqLSub w hwL) (hqRSub w hwR)
    have huNe : uL ≠ uR := fun h => hDisjLR uL (List.mem_of_head? hqL.2.1) (h ▸ List.mem_of_head? hqR.2.1)
    have hvNe : vL ≠ vR := fun h => hDisjLR vL (List.mem_of_getLast? hqL.2.2) (h ▸ List.mem_of_getLast? hqR.2.2)
    have hAdjU : G.Adj uL uR := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at huL huR
      rcases huL with rfl | rfl <;> rcases huR with rfl | rfl
      · exact absurd rfl huNe
      · exact hAdjAB
      · exact SimpleGraph.Adj.symm hAdjAB
      · exact absurd rfl huNe
    have hQLGe : 2 ≤ qL.length := isSimplePathBetween_length_ge_pair hqL (fun h => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at huL
      rcases huL with rfl | rfl <;> [exact haOut (h ▸ hvL); exact hbOut (h ▸ hvL)])
    have hQRGe : 2 ≤ qR.length := isSimplePathBetween_length_ge_pair hqR (fun h => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at huR
      rcases huR with rfl | rfl <;> [exact haOut (h ▸ hvR); exact hbOut (h ▸ hvR)])
    -- Glue `qL.reverse ++ qR` (from `vL` to `uL`, edge `uL uR`, then `uR` to `vR`)
    let joined := qL.reverse ++ qR
    have hRevL := isSimplePathBetween_reverse hqL
    have hJoinNodup : joined.Nodup := by
      rw [List.nodup_append]
      exact ⟨hRevL.1.2.1, hqR.1.2.1, fun w hwL w' hwR hEq => hDisjLR w (List.mem_reverse.mp hwL) (hEq ▸ hwR)⟩
    have hJoinPath : IsSimplePathBetween G vL vR joined := by
      refine ⟨⟨by simp [joined]; intro h; simp [h] at hQLGe, hJoinNodup, fun idx hIdx => ?_⟩, ?_, ?_⟩
      · rw [List.length_append, List.length_reverse] at hIdx
        by_cases hInL : idx + 1 < qL.length
        · have hA : joined[idx]'(by simp [joined]; omega) = qL.reverse[idx]'(by simp; omega) :=
            List.getElem_append_left (by simp; omega)
          have hB : joined[idx + 1]'(by simp [joined]; omega) = qL.reverse[idx + 1]'(by simp; omega) :=
            List.getElem_append_left (by simp; omega)
          rw [hA, hB]
          exact hRevL.1.2.2 idx (by simp; omega)
        · by_cases hBridge : idx + 1 = qL.length
          · have hA : joined[idx]'(by simp [joined]; omega) = uL := by
              rw [List.getElem_append_left (by simp; omega)]
              have hEnd := isSimplePath_end_getElem hRevL (by simp; omega)
              have hIdxEq : idx = qL.reverse.length - 1 := by simp; omega
              simpa [hIdxEq] using hEnd
            have hB : joined[idx + 1]'(by simp [joined]; omega) = uR := by
              rw [List.getElem_append_right (by simp; omega)]
              have hIdxEq : idx + 1 - qL.reverse.length = 0 := by simp; omega
              simp only [hIdxEq]
              exact isSimplePath_head_getElem hqR (by omega)
            rw [hA, hB]; exact hAdjU
          · have hA : joined[idx]'(by simp [joined]; omega) = qR[idx - qL.length]'(by omega) := by
              rw [List.getElem_append_right (by simp; omega)]; simp
            have hB : joined[idx + 1]'(by simp [joined]; omega) = qR[idx - qL.length + 1]'(by omega) := by
              rw [List.getElem_append_right (by simp; omega)]
              congr 1; simp; omega
            rw [hA, hB]
            exact hqR.1.2.2 (idx - qL.length) (by omega)
      · rw [List.head?_append_of_ne_nil _ hRevL.1.1]; exact hRevL.2.1
      · rw [List.getLast?_append_of_ne_nil _ hqR.1.1]; exact hqR.2.2
    have hJoinLen : 4 ≤ joined.length := by simp [joined]; omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvL hvR
    rcases hvL with hLX | hLY <;> rcases hvR with hRX | hRY
    · exact absurd (hLX.trans hRX.symm) hvNe
    · rw [hLX, hRY] at hJoinPath
      have hBigAnc : IsAnchoredCycle G x y joined :=
        ⟨isSimpleCycle_of_path_adj hJoinPath (by omega) (SimpleGraph.Adj.symm hAdjXY),
          hJoinPath.2.1, hJoinPath.2.2⟩
      have := hMax joined hBigAnc; omega
    · rw [hLY, hRX] at hJoinPath
      have hBigAnc := isAnchoredCycle_reverse
        ⟨isSimpleCycle_of_path_adj hJoinPath (by omega) hAdjXY, hJoinPath.2.1, hJoinPath.2.2⟩
      have := hMax joined.reverse hBigAnc
      rw [List.length_reverse] at this; omega
    · exact absurd (hLY.trans hRY.symm) hvNe
  -- Every vertex `v ∈ univ \ {x, y, z}` has all neighbors in `{x, y}`, hence `G.degree v ≤ 2`
  have hDegLe : ∀ v ∈ (Finset.univ : Finset V) \ {x, y, z}, G.degree v ≤ 2 := by
    intro v hv
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv
    have hvOut : v ∉ ({x, y} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [← G.card_neighborFinset_eq_degree]
    calc
      (G.neighborFinset v).card ≤ ({x, y} : Finset V).card := by
        refine Finset.card_le_card fun w hw => ?_
        rw [SimpleGraph.mem_neighborFinset] at hw
        by_contra hwOut
        exact hNoEdge v w hvOut hwOut hw
      _ ≤ 2 := Finset.card_le_two
  have hSumLe : ∑ v ∈ (Finset.univ : Finset V) \ {x, y, z}, G.degree v ≤
      ((Finset.univ : Finset V) \ {x, y, z}).card * 2 := by
    calc
      ∑ v ∈ (Finset.univ : Finset V) \ {x, y, z}, G.degree v
          ≤ ∑ _v ∈ (Finset.univ : Finset V) \ {x, y, z}, 2 := Finset.sum_le_sum hDegLe
      _ = ((Finset.univ : Finset V) \ {x, y, z}).card * 2 := by
        rw [Finset.sum_const, smul_eq_mul]
  have hCardExc : ((Finset.univ : Finset V) \ {x, y, z}).card = Fintype.card V - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have hTriCard : ({x, y, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
    rw [hTriCard]
  rw [hCardExc] at hSumLe
  rw [hLenEq] at hLt
  omega

/-- Helper: pure `ℕ` arithmetic closing Case 1 (`h ≥ 2`). -/
private lemma avg_deg_path_avoiding_arith {h c lenP t s sDiff wDiff thAll thAnc sig ph : ℕ}
    (hh : 2 ≤ h) (hc : 4 ≤ c) (ht : 2 ≤ t)
    (hSD : sDiff + thAll = t) (hWD : wDiff + sig = s) (hTh : thAnc ≤ thAll)
    (hPS : ph ≤ sig)
    (hPB : h * (c - 1) < h * lenP + sDiff * h + wDiff + ((t - 2) * h + s))
    (hSB : 3 * (t - 2) + lenP + 3 + 2 * s ≤ c + thAnc + ph) : False := by
  have hMul := Nat.mul_le_mul_left h hSB
  have hcPos : 1 ≤ c := by omega
  have ht' : 2 ≤ t := ht
  have hh' : 2 ≤ h := hh
  zify [hcPos, ht, hh] at hPB hMul hSD hWD hTh hPS ht' hh'
  nlinarith

/-- Helper: key contraction inequality for Case 1 (`h * (c - 1) < ∑_{v ∈ comp} deg(v) + e(comp, C \ {x,y,z})`). -/
private lemma avg_deg_path_avoiding_key_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y z : V} (hBi : IsVertexConnected G 2)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hAdjXY : G.Adj x y)
    {cyc : List V} (hAnc : IsAnchoredCycle G x y cyc)
    (hMax : ∀ other : List V, IsAnchoredCycle G x y other → other.length ≤ cyc.length)
    (hCycGe : 4 ≤ cyc.length)
    (hLt : (Fintype.card V - 3) * (cyc.length - 1) <
      ∑ v ∈ (Finset.univ : Finset V) \ {x, y, z}, G.degree v)
    {comp : Finset V} (hComp : IsComponentOf G (Finset.univ \ cyc.toFinset) comp)
    (hzNot : z ∉ comp)
    (hIHBJ : ∀ {W : Type u} [Fintype W] [DecidableEq W] (Gsub : SimpleGraph W) [DecidableRel Gsub.Adj],
      Fintype.card W < Fintype.card V → 4 ≤ Fintype.card W → IsVertexConnected Gsub 2 →
      ∀ a b c : W, a ≠ b → a ≠ c → b ≠ c →
        ∃ path : List W, IsSimplePathBetween Gsub a b path ∧
          ∑ v ∈ ((Finset.univ : Finset W) \ {a, b, c}), Gsub.degree v ≤
            (Fintype.card W - 3) * (path.length - 1)) :
    comp.card * (cyc.length - 1) <
      (∑ v ∈ comp, G.degree v) + edgesBetween G comp (cyc.toFinset \ {x, y, z}) := by
  classical
  have hDisjCompCyc : Disjoint comp cyc.toFinset :=
    Finset.disjoint_of_subset_left hComp.1 Finset.sdiff_disjoint
  have hCompPos : 1 ≤ comp.card := Finset.card_pos.mpr hComp.2.1.1
  have hxCyc : x ∈ cyc.toFinset := List.mem_toFinset.mpr (List.mem_of_head? hAnc.2.1)
  have hyCyc : y ∈ cyc.toFinset := List.mem_toFinset.mpr (List.mem_of_getLast? hAnc.2.2)
  have hxNotComp : x ∉ comp := Finset.disjoint_right.mp hDisjCompCyc hxCyc
  have hyNotComp : y ∉ comp := Finset.disjoint_right.mp hDisjCompCyc hyCyc
  have hNbrCompSub : ∀ v ∈ comp, ∀ w : V, G.Adj v w → w ∈ comp ∨ w ∈ cyc.toFinset := by
    intro v hv w hadj
    by_cases hwC : w ∈ cyc.toFinset
    · exact Or.inr hwC
    · exact Or.inl (hComp.2.2 v hv w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwC⟩) hadj)
  let remV := Finset.univ \ comp
  let Gsub := inducedGraph G remV
  have hRemCard : Fintype.card {v : V // v ∈ remV} = Fintype.card V - comp.card := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hCycSubRem : cyc.toFinset ⊆ remV := fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hDisjCompCyc hv⟩
  have hRemGe : 4 ≤ Fintype.card {v : V // v ∈ remV} := by
    have hCL : cyc.toFinset.card = cyc.length := List.toFinset_card_of_nodup hAnc.1.2.1
    have hLe := Finset.card_le_card hCycSubRem
    rw [Fintype.card_coe]; omega
  have hRemLt : Fintype.card {v : V // v ∈ remV} < Fintype.card V := by omega
  have hGsubBi : IsVertexConnected Gsub 2 :=
    isVertexConnected_induced_of_subgraph (isVertexConnected_sdiff_comp hBi hAnc.1 hComp)
  let xN : {v : V // v ∈ remV} := ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxNotComp⟩⟩
  let yN : {v : V // v ∈ remV} := ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyNotComp⟩⟩
  let zN : {v : V // v ∈ remV} := ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzNot⟩⟩
  obtain ⟨pRem, hpRem, hSumRemLe⟩ := hIHBJ Gsub hRemLt hRemGe hGsubBi xN yN zN
    (fun h => hxy (congrArg Subtype.val h))
    (fun h => hxz (congrArg Subtype.val h))
    (fun h => hyz (congrArg Subtype.val h))
  have hRemPathGe : 3 ≤ pRem.length := by
    have hMinD : ∀ w ∈ (Finset.univ : Finset {v : V // v ∈ remV}) \ {xN, yN, zN}, 2 ≤ Gsub.degree w :=
      fun w _ => min_deg_ge_of_isVertexConnected hGsubBi w
    have hCardSub : ((Finset.univ : Finset {v : V // v ∈ remV}) \ {xN, yN, zN}).card =
        Fintype.card {v : V // v ∈ remV} - 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have hTri : ({xN, yN, zN} : Finset {v : V // v ∈ remV}).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [xN, yN, zN, hxy, hxz]),
          Finset.card_pair (fun h => hyz (congrArg Subtype.val h))]
      rw [hTri]
    have hAtLeastPair : (Fintype.card {v : V // v ∈ remV} - 3) * 2 ≤
        ∑ w ∈ (Finset.univ : Finset {v : V // v ∈ remV}) \ {xN, yN, zN}, Gsub.degree w := by
      calc
        (Fintype.card {v : V // v ∈ remV} - 3) * 2
            = ((Finset.univ : Finset {v : V // v ∈ remV}) \ {xN, yN, zN}).card * 2 := by rw [hCardSub]
        _ = ∑ _w ∈ (Finset.univ : Finset {v : V // v ∈ remV}) \ {xN, yN, zN}, 2 := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hMinD
    have hMulLe : (Fintype.card {v : V // v ∈ remV} - 3) * 2 ≤
        (Fintype.card {v : V // v ∈ remV} - 3) * (pRem.length - 1) := le_trans hAtLeastPair hSumRemLe
    have hPairLe : 2 ≤ pRem.length - 1 := Nat.le_of_mul_le_mul_left hMulLe (by omega)
    omega
  have hRemPathLenLe : pRem.length ≤ cyc.length := by
    let pLift := pRem.map Subtype.val
    have hLiftPath : IsSimplePathBetween G x y pLift := by
      refine ⟨⟨fun hNil => hpRem.1.1 (List.map_eq_nil_iff.mp hNil), hpRem.1.2.1.map Subtype.val_injective, fun idx hIdx => ?_⟩,
        by rw [List.head?_map, hpRem.2.1]; rfl, by rw [List.getLast?_map, hpRem.2.2]; rfl⟩
      rw [List.length_map] at hIdx
      rw [List.getElem_map, List.getElem_map]
      exact hpRem.1.2.2 idx hIdx
    have hAncLift : IsAnchoredCycle G x y pLift :=
      ⟨isSimpleCycle_of_path_adj hLiftPath (by simp [pLift]; omega) (SimpleGraph.Adj.symm hAdjXY),
        hLiftPath.2.1, hLiftPath.2.2⟩
    have := hMax pLift hAncLift
    simpa [pLift] using this
  have hSumRemEq : ∑ w ∈ (Finset.univ : Finset {v : V // v ∈ remV}) \ {xN, yN, zN}, Gsub.degree w =
      ∑ v ∈ remV \ {x, y, z}, degIn G remV v := by
    refine Finset.sum_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
      refine Finset.mem_sdiff.mpr ⟨w.property, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      intro hOr
      apply hw.2
      rcases hOr with hX | hY | hZ
      · exact Or.inl (Subtype.ext hX)
      · exact Or.inr (Or.inl (Subtype.ext hY))
      · exact Or.inr (Or.inr (Subtype.ext hZ))
    · intro _ _ _ _ hEq; exact Subtype.ext hEq
    · intro v hv
      rw [Finset.mem_sdiff] at hv
      refine ⟨⟨v, hv.1⟩, ?_, rfl⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      intro hOr
      apply hv.2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hOr with hX | hY | hZ
      · exact Or.inl (congrArg Subtype.val hX)
      · exact Or.inr (Or.inl (congrArg Subtype.val hY))
      · exact Or.inr (Or.inr (congrArg Subtype.val hZ))
    · intro w _
      exact degree_inducedGraph G remV w
  have hDegSplit : ∀ v : V, degIn G remV v + degIn G comp v = G.degree v := by
    intro v
    rw [← G.card_neighborFinset_eq_degree]
    unfold degIn
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext w
      simp only [Finset.mem_union, mem_neighborsIn, SimpleGraph.mem_neighborFinset, remV,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]
      intro w hwR hwC
      exact (Finset.mem_sdiff.mp (mem_neighborsIn.mp hwR).1).2 (mem_neighborsIn.mp hwC).1
  have hDegId :
      (∑ v ∈ remV \ {x, y, z}, degIn G remV v) + (∑ v ∈ comp, G.degree v) +
        edgesBetween G comp (cyc.toFinset \ {x, y, z}) =
      ∑ v ∈ (Finset.univ : Finset V) \ {x, y, z}, G.degree v := by
    have hUnion : (Finset.univ : Finset V) \ {x, y, z} = (remV \ {x, y, z}) ∪ comp := by
      ext v
      simp only [remV, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hNot
        by_cases hC : v ∈ comp
        · exact Or.inr hC
        · exact Or.inl ⟨hC, hNot⟩
      · rintro (⟨_, hNot⟩ | hC)
        · exact hNot
        · rintro (rfl | rfl | rfl) <;> [exact hxNotComp hC; exact hyNotComp hC; exact hzNot hC]
    have hDisjU : Disjoint (remV \ {x, y, z}) comp :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.sdiff_disjoint
    have hEdgesEq : edgesBetween G comp (cyc.toFinset \ {x, y, z}) =
        ∑ v ∈ remV \ {x, y, z}, degIn G comp v := by
      rw [edgesBetween_comm]
      unfold edgesBetween
      refine Finset.sum_subset (Finset.sdiff_subset_sdiff hCycSubRem (Finset.Subset.refl _)) ?_
      intro v hvRem hvNotC
      rw [Finset.mem_sdiff] at hvRem
      have hvNotCyc : v ∉ cyc.toFinset := fun hC => hvNotC (Finset.mem_sdiff.mpr ⟨hC, hvRem.2⟩)
      have hvNotComp : v ∉ comp := (Finset.mem_sdiff.mp hvRem.1).2
      unfold degIn
      rw [Finset.card_eq_zero]
      ext w
      simp only [mem_neighborsIn, Finset.notMem_empty, iff_false, not_and]
      intro hwComp hAdj
      rcases hNbrCompSub w hwComp v (SimpleGraph.Adj.symm hAdj) with hInC | hInCyc
      · exact hvNotComp hInC
      · exact hvNotCyc hInCyc
    rw [hUnion, Finset.sum_union hDisjU, hEdgesEq]
    have hSumAdd : (∑ v ∈ remV \ {x, y, z}, degIn G remV v) +
        (∑ v ∈ remV \ {x, y, z}, degIn G comp v) = ∑ v ∈ remV \ {x, y, z}, G.degree v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => hDegSplit v
    omega
  have hRemBound : ∑ v ∈ remV \ {x, y, z}, degIn G remV v ≤
      (Fintype.card V - comp.card - 3) * (cyc.length - 1) := by
    calc
      ∑ v ∈ remV \ {x, y, z}, degIn G remV v
          = ∑ w ∈ (Finset.univ : Finset {v : V // v ∈ remV}) \ {xN, yN, zN}, Gsub.degree w :=
            hSumRemEq.symm
      _ ≤ (Fintype.card {v : V // v ∈ remV} - 3) * (pRem.length - 1) := hSumRemLe
      _ ≤ (Fintype.card {v : V // v ∈ remV} - 3) * (cyc.length - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = (Fintype.card V - comp.card - 3) * (cyc.length - 1) := by rw [hRemCard]
  have hMulSplit : (Fintype.card V - 3) * (cyc.length - 1) =
      (Fintype.card V - comp.card - 3) * (cyc.length - 1) + comp.card * (cyc.length - 1) := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

/-- Branch A (`Case 1` of `thm:24`): a component `comp` of `G - V(cyc)` avoiding `z` that is either
a singleton, an edge, or `2`-connected contradicts `(order - 3) * (cyc.length - 1) < S_deg`. -/
lemma avg_deg_path_branch_avoiding {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y z : V} (hBi : IsVertexConnected G 2)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hAdjXY : G.Adj x y)
    {cyc : List V} (hAnc : IsAnchoredCycle G x y cyc)
    (hMax : ∀ other : List V, IsAnchoredCycle G x y other → other.length ≤ cyc.length)
    (hCycGe : 4 ≤ cyc.length)
    (hLt : (Fintype.card V - 3) * (cyc.length - 1) <
      ∑ v ∈ (Finset.univ : Finset V) \ {x, y, z}, G.degree v)
    {comp : Finset V} (hComp : IsComponentOf G (Finset.univ \ cyc.toFinset) comp)
    (hzNot : z ∉ comp)
    (hShape : comp.card = 1 ∨ comp.card = 2 ∨ IsVertexConnectedSubgraph G comp 2)
    (hIHBJ : ∀ {W : Type u} [Fintype W] [DecidableEq W] (Gsub : SimpleGraph W) [DecidableRel Gsub.Adj],
      Fintype.card W < Fintype.card V → 4 ≤ Fintype.card W → IsVertexConnected Gsub 2 →
      ∀ a b c : W, a ≠ b → a ≠ c → b ≠ c →
        ∃ path : List W, IsSimplePathBetween Gsub a b path ∧
          ∑ v ∈ ((Finset.univ : Finset W) \ {a, b, c}), Gsub.degree v ≤
            (Fintype.card W - 3) * (path.length - 1))
    (hIHFan : ∀ {W : Type u} [Fintype W] [DecidableEq W] (Gsub : SimpleGraph W) [DecidableRel Gsub.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Fintype.card W → IsVertexConnected Gsub 2 →
      ∀ a b : W, a ≠ b →
        ∃ path : List W, IsSimplePathBetween Gsub a b path ∧
          ∑ v ∈ ((Finset.univ : Finset W) \ {a, b}), Gsub.degree v ≤
            (Fintype.card W - 2) * (path.length - 1)) : False := by
  classical
  have hDisjCompCyc : Disjoint comp cyc.toFinset :=
    Finset.disjoint_of_subset_left hComp.1 Finset.sdiff_disjoint
  have hNbrCompSub : ∀ v ∈ comp, ∀ w : V, G.Adj v w → w ∈ comp ∨ w ∈ cyc.toFinset := by
    intro v hv w hadj
    by_cases hwC : w ∈ cyc.toFinset
    · exact Or.inr hwC
    · exact Or.inl (hComp.2.2 v hv w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwC⟩) hadj)
  have hKeyLt := avg_deg_path_avoiding_key_lt hBi hxy hxz hyz hAdjXY hAnc hMax hCycGe hLt hComp hzNot hIHBJ
  -- Split into `comp.card = 1` vs `2 ≤ comp.card`
  rcases hShape with hSingle | hPairOrBi
  · -- Subbranch `h = 1`: `comp = {u}`
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hSingle
    let nbrC := openNeighborhood G {u} cyc.toFinset
    have hDegEq : G.degree u = nbrC.card := by
      rw [← G.card_neighborFinset_eq_degree]
      congr 1; ext w
      simp only [nbrC, mem_openNeighborhood, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · intro hAdj
        refine ⟨?_, u, rfl, hAdj⟩
        rcases hNbrCompSub u (Finset.mem_singleton_self u) w hAdj with hEq | hC
        · exact absurd (Finset.mem_singleton.mp hEq) (fun h => G.loopless.irrefl u (h ▸ hAdj))
        · exact hC
      · rintro ⟨_, _, rfl, hAdj⟩; exact hAdj
    have hNbrGe : 2 ≤ nbrC.card := by
      have := min_deg_ge_of_isVertexConnected hBi u; omega
    have hEdgesExc : edgesBetween G {u} (cyc.toFinset \ {x, y, z}) =
        (nbrC \ {x, y, z}).card := by
      unfold edgesBetween
      rw [Finset.sum_singleton]
      unfold degIn
      congr 1; ext w
      simp only [nbrC, mem_neighborsIn, Finset.mem_sdiff, mem_openNeighborhood, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hwC, hwNot⟩, hAdj⟩; exact ⟨⟨hwC, u, rfl, hAdj⟩, hwNot⟩
      · rintro ⟨⟨hwC, _, rfl, hAdj⟩, hwNot⟩; exact ⟨⟨hwC, hwNot⟩, hAdj⟩
    have hExcCard : (nbrC \ {x, y, z}).card + (({x, y, z} : Finset V) ∩ nbrC).card = nbrC.card := by
      rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter nbrC {x, y, z}
    have hInterLe : (({x, y} : Finset V) ∩ nbrC).card ≤ (({x, y, z} : Finset V) ∩ nbrC).card := by
      refine Finset.card_le_card (Finset.inter_subset_inter_right fun w hw => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
    -- Segment sum over `nbrC` on `cyc`: `2 * (nbrC.card - 1) + 3 ≤ cyc.length + |{x,y} ∩ nbrC|`
    have hNbrCyc : nbrC ⊆ cyc.toFinset := openNeighborhood_subset
    have hSegSum := cycle_len_eq_sum_segments hAnc.1.2.1 hNbrCyc hNbrGe
    let idxs := sortedCycleIndices cyc nbrC
    have hIdxsLen : idxs.length = nbrC.card := sortedCycleIndices_length hAnc.1.2.1 hNbrCyc
    have hPosLen : 0 < idxs.length := by omega
    let rWrap : Fin idxs.length := ⟨idxs.length - 1, Nat.sub_lt hPosLen Nat.zero_lt_one⟩
    have hWrapB := wrap_segment_bound_of_longest_anchored hAnc hMax hComp.2.1 hDisjCompCyc
      (Finset.Subset.refl nbrC) hNbrGe (Finset.empty_subset _) (Finset.disjoint_empty_right _)
    have hWrapDist : 3 ≤ cycleDist cyc.length (idxs[rWrap.val]'rWrap.isLt).val (idxs[0]'hPosLen).val +
        (({x, y} : Finset V) ∩ nbrC).card := by
      dsimp only at hWrapB
      have hEmpCard : ((Finset.univ : Finset (Fin cyc.length)).filter (fun pos : Fin cyc.length =>
          cyc[pos.val]'pos.isLt ∈ (∅ : Finset V) ∧
          inOpenCycleArc cyc.length (idxs[idxs.length - 1]'(Nat.sub_lt hPosLen Nat.zero_lt_one)).val
            (idxs[0]'hPosLen).val pos.val)).card = 0 := by simp
      have hImgEmp : (((Finset.univ : Finset (Fin cyc.length)).filter (fun pos : Fin cyc.length =>
          cyc[pos.val]'pos.isLt ∈ (∅ : Finset V) ∧
          inOpenCycleArc cyc.length (idxs[idxs.length - 1]'(Nat.sub_lt hPosLen Nat.zero_lt_one)).val
            (idxs[0]'hPosLen).val pos.val)).image (fun pos : Fin cyc.length => cyc[pos.val]'pos.isLt)) = ∅ := by simp
      rw [hEmpCard, hImgEmp, Finset.inter_empty, Finset.card_empty] at hWrapB
      exact (by omega : 3 ≤ cycleDist cyc.length (idxs[rWrap.val]'rWrap.isLt).val (idxs[0]'hPosLen).val +
        (({x, y} : Finset V) ∩ nbrC).card)
    have hLinDist : ∀ r : Fin idxs.length, r ≠ rWrap →
        2 ≤ cycleDist cyc.length (idxs[r.val]'r.isLt).val
          (idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val := by
      intro r hrW
      have hrLt : r.val + 1 < idxs.length := by
        have := r.isLt; have : r.val ≠ idxs.length - 1 := fun h => hrW (Fin.ext h); omega
      have hMod : (r.val + 1) % idxs.length = r.val + 1 := Nat.mod_eq_of_lt hrLt
      have hLtVal : (idxs[r.val]'r.isLt).val < (idxs[r.val + 1]'hrLt).val :=
        sortedCycleIndices_getElem_lt r.isLt hrLt (by omega)
      have hDistEq : cycleDist cyc.length (idxs[r.val]'r.isLt).val
          (idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val =
          (idxs[r.val + 1]'hrLt).val - (idxs[r.val]'r.isLt).val := by
        simp only [hMod]; unfold cycleDist; simp [Nat.le_of_lt hLtVal]
      rw [hDistEq]
      have hMemA : cyc[(idxs[r.val]'r.isLt).val]'(idxs[r.val]'r.isLt).isLt ∈ nbrC :=
        sortedCycleIndices_mem.mp (List.getElem_mem r.isLt)
      have hMemB : cyc[(idxs[r.val + 1]'hrLt).val]'(idxs[r.val + 1]'hrLt).isLt ∈ nbrC :=
        sortedCycleIndices_mem.mp (List.getElem_mem hrLt)
      obtain ⟨_, aA, hEqA, hAdjA⟩ := mem_openNeighborhood.mp hMemA
      obtain ⟨_, aB, hEqB, hAdjB⟩ := mem_openNeighborhood.mp hMemB
      rw [Finset.mem_singleton] at hEqA hEqB
      rw [hEqA] at hAdjA
      rw [hEqB] at hAdjB
      have hUNe : cyc[(idxs[r.val]'r.isLt).val]'(idxs[r.val]'r.isLt).isLt ≠
          cyc[(idxs[r.val + 1]'hrLt).val]'(idxs[r.val + 1]'hrLt).isLt := fun hEq => by
        have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hEq; omega
      have hANot : cyc[(idxs[r.val]'r.isLt).val]'(idxs[r.val]'r.isLt).isLt ∉ ({u} : Finset V) :=
        Finset.disjoint_right.mp hDisjCompCyc (List.mem_toFinset.mpr (List.getElem_mem (idxs[r.val]'r.isLt).isLt))
      have hBNot : cyc[(idxs[r.val + 1]'hrLt).val]'(idxs[r.val + 1]'hrLt).isLt ∉ ({u} : Finset V) :=
        Finset.disjoint_right.mp hDisjCompCyc (List.mem_toFinset.mpr (List.getElem_mem (idxs[r.val + 1]'hrLt).isLt))
      have hThrough := isThroughPath_of_inner_path hUNe hANot hBNot
        (SimpleGraph.Adj.symm hAdjA) (SimpleGraph.Adj.symm hAdjB)
        ⟨isSimplePath_singleton G u, fun _ hw => by simp [List.mem_singleton.mp hw]⟩ rfl rfl
      have hLB := linear_dist_ge_through_of_longest_anchored hAnc hMax hDisjCompCyc hLtVal hThrough
      simp at hLB; omega
    have hModW : (rWrap.val + 1) % idxs.length = 0 := by
      dsimp [rWrap]; have : idxs.length - 1 + 1 = idxs.length := by omega
      rw [this, Nat.mod_self]
    have hSumErase := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin idxs.length)))
      (f := fun r : Fin idxs.length => cycleDist cyc.length (idxs[r.val]'r.isLt).val
        (idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val)
      (a := rWrap) (Finset.mem_univ rWrap)
    have hRestGe : 2 * (nbrC.card - 1) ≤
        ∑ r ∈ (Finset.univ : Finset (Fin idxs.length)).erase rWrap,
          cycleDist cyc.length (idxs[r.val]'r.isLt).val
            (idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val := by
      have hCardE : ((Finset.univ : Finset (Fin idxs.length)).erase rWrap).card = nbrC.card - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, hIdxsLen]
      calc
        2 * (nbrC.card - 1) = ∑ _r ∈ (Finset.univ : Finset (Fin idxs.length)).erase rWrap, 2 := by
          rw [Finset.sum_const, smul_eq_mul, hCardE, Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun r hr => hLinDist r (Finset.mem_erase.mp hr).1
    have hCycSum : cyc.length =
        cycleDist cyc.length (idxs[rWrap.val]'rWrap.isLt).val (idxs[0]'hPosLen).val +
        ∑ r ∈ (Finset.univ : Finset (Fin idxs.length)).erase rWrap,
          cycleDist cyc.length (idxs[r.val]'r.isLt).val
            (idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val := by
      have hSumEq : ∑ r : Fin idxs.length, cycleDist cyc.length (idxs[r.val]'r.isLt).val
          (idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val = cyc.length := hSegSum
      rw [← hSumErase] at hSumEq
      simp only [hModW] at hSumEq
      exact hSumEq.symm
    simp only [Finset.card_singleton, one_mul, Finset.sum_singleton] at hKeyLt
    omega
  · -- Subbranch `2 ≤ comp.card` (`comp` is an edge or `2`-connected)
    have hCompGe : 2 ≤ comp.card := by
      rcases hPairOrBi with hPairComp | hBiComp
      · omega
      · have := hBiComp.1; omega
    obtain ⟨strongSet, hStrong, hStrongGe, hStrongMax⟩ :=
      exists_max_strongAttachment_of_biconnected_comp hBi hAnc.1 hComp hCompGe
    let weakSet := openNeighborhood G comp cyc.toFinset \ strongSet
    let idxs := sortedCycleIndices cyc strongSet
    have hStrongCyc : strongSet ⊆ cyc.toFinset :=
      Finset.Subset.trans hStrong.1 openNeighborhood_subset
    have hIdxsLen : idxs.length = strongSet.card :=
      sortedCycleIndices_length hAnc.1.2.1 hStrongCyc
    have hIdxsLen' : (sortedCycleIndices cyc strongSet).length = strongSet.card := hIdxsLen
    have hPosLen : 0 < idxs.length := by omega
    let uA := cyc[(idxs[0]'hPosLen).val]'(idxs[0]'hPosLen).isLt
    let uB := cyc[(idxs[1]'(by omega)).val]'(idxs[1]'(by omega)).isLt
    have hStrongAB : IsStronglyAttached G comp uA uB := by
      have hPair := hStrong.2.2 ⟨0, hPosLen⟩
      have hMod : (0 + 1) % idxs.length = 1 := Nat.mod_eq_of_lt (by omega)
      simpa only [uA, uB, idxs, hMod] using hPair
    have huANeB : uA ≠ uB := hStrongAB.1
    have huAMem : uA ∈ strongSet := sortedCycleIndices_mem.mp (List.getElem_mem hPosLen)
    have huBMem : uB ∈ strongSet := sortedCycleIndices_mem.mp (List.getElem_mem (by omega))
    have huANotComp : uA ∉ comp := Finset.disjoint_right.mp hDisjCompCyc (hStrongCyc huAMem)
    have huBNotComp : uB ∉ comp := Finset.disjoint_right.mp hDisjCompCyc (hStrongCyc huBMem)
    -- Construct `Gbridge = auxBridgeGraph G comp uA uB`, apply `hIHFan`
    let Gbridge := auxBridgeGraph G comp uA uB
    have hNoCut : comp.card = 1 ∨ ∀ w ∈ comp, IsConnectedSubgraph G (comp.erase w) := by
      right; intro w hw
      rcases hPairOrBi with hPairComp | hBiComp
      · have hCardUnit : (comp.erase w).card = 1 := by
          rw [Finset.card_erase_of_mem hw]; omega
        obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp hCardUnit
        rw [haEq]
        exact ⟨⟨a, Finset.mem_singleton_self a⟩, fun p hp q hq => by
          rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hq]
          exact ⟨[a], ⟨isSimplePath_singleton G a, fun _ hz => by simp [List.mem_singleton.mp hz]⟩, rfl, rfl⟩⟩
      · simpa [Finset.sdiff_singleton_eq_erase] using hBiComp.2 {w} (by simp)
    have hBridgeBi : IsVertexConnected Gbridge 2 :=
      isVertexConnected_auxBridgeGraph huANeB huANotComp huBNotComp hComp.2.1 hNoCut
        (Or.inr hStrongAB) (fun _ => hStrongAB)
    have hBridgeCard : Fintype.card {v : V // v ∈ insert uA (insert uB comp)} = comp.card + 2 := by
      rw [Fintype.card_coe, Finset.card_insert_of_notMem (by simp [huANeB, huANotComp]),
        Finset.card_insert_of_notMem huBNotComp]
    have hBridgeLt : Fintype.card {v : V // v ∈ insert uA (insert uB comp)} < Fintype.card V := by
      have hDisjSub := Finset.card_union_of_disjoint hDisjCompCyc
      have hUnionLe : (comp ∪ cyc.toFinset).card ≤ Fintype.card V := Finset.card_le_univ _
      have hCL : cyc.toFinset.card = cyc.length := List.toFinset_card_of_nodup hAnc.1.2.1
      omega
    let uAN : {v : V // v ∈ insert uA (insert uB comp)} := ⟨uA, Finset.mem_insert_self _ _⟩
    let uBN : {v : V // v ∈ insert uA (insert uB comp)} :=
      ⟨uB, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    obtain ⟨bPath, hbPath, hbSumLe⟩ := hIHFan Gbridge hBridgeLt (by omega) hBridgeBi uAN uBN
      (fun h => huANeB (congrArg Subtype.val h))
    -- Prove `3 ≤ bPath.length` so `bPath.map Subtype.val` is a genuine through-path in `G`!
    have hbLenGe : 3 ≤ bPath.length := by
      have hMinD : ∀ w ∈ (Finset.univ : Finset {v : V // v ∈ insert uA (insert uB comp)}) \ {uAN, uBN},
          2 ≤ Gbridge.degree w := fun w _ => min_deg_ge_of_isVertexConnected hBridgeBi w
      have hCardIn : ((Finset.univ : Finset {v : V // v ∈ insert uA (insert uB comp)}) \ {uAN, uBN}).card =
          comp.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hBridgeCard,
          Finset.card_pair (fun h => huANeB (congrArg Subtype.val h))]
        omega
      have hAtLeastPair : comp.card * 2 ≤
          ∑ w ∈ (Finset.univ : Finset {v : V // v ∈ insert uA (insert uB comp)}) \ {uAN, uBN}, Gbridge.degree w := by
        calc
          comp.card * 2 = ∑ _w ∈ (Finset.univ : Finset {v : V // v ∈ insert uA (insert uB comp)}) \ {uAN, uBN}, 2 := by
            rw [Finset.sum_const, smul_eq_mul, hCardIn]
          _ ≤ _ := Finset.sum_le_sum hMinD
      have hMul : comp.card * 2 ≤ comp.card * (bPath.length - 1) := by
        have hEq : Fintype.card {v : V // v ∈ insert uA (insert uB comp)} - 2 = comp.card := by omega
        rw [hEq] at hbSumLe
        exact le_trans hAtLeastPair hbSumLe
      have := Nat.le_of_mul_le_mul_left hMul (by omega)
      omega
    have hThrough := through_path_of_auxBridgeGraph huANeB hbPath hbLenGe
    -- Exact inner degree sum in `Gbridge`: `S_bridge + e(comp, C \ {uA, uB}) = ∑_{v ∈ comp} deg(v)`
    have hBridgeSumId :
        (∑ w ∈ (Finset.univ : Finset {v : V // v ∈ insert uA (insert uB comp)}) \ {uAN, uBN},
          Gbridge.degree w) + edgesBetween G comp (cyc.toFinset \ {uA, uB}) =
        ∑ v ∈ comp, G.degree v := by
      have hLHS : ∑ w ∈ (Finset.univ : Finset {v : V // v ∈ insert uA (insert uB comp)}) \ {uAN, uBN},
          Gbridge.degree w = ∑ v ∈ comp, degIn G (insert uA (insert uB comp)) v := by
        refine Finset.sum_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
        · intro w hw
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases Finset.mem_insert.mp w.property with hA | hRest
          · exact absurd (Subtype.ext hA) (fun h => hw.2 (Or.inl h))
          · rcases Finset.mem_insert.mp hRest with hB | hInC
            · exact absurd (Subtype.ext hB) (fun h => hw.2 (Or.inr h))
            · exact hInC
        · intro _ _ _ _ hEq; exact Subtype.ext hEq
        · intro v hv
          refine ⟨⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)⟩, ?_, rfl⟩
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (hA | hB)
          · have hEq : v = uA := congrArg Subtype.val hA
            exact huANotComp (hEq ▸ hv)
          · have hEq : v = uB := congrArg Subtype.val hB
            exact huBNotComp (hEq ▸ hv)
        · intro w hw
          have hwComp : w.val ∈ comp := by
            rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases Finset.mem_insert.mp w.property with hA | hRest
            · exact absurd (Subtype.ext hA) (fun h => hw.2 (Or.inl h))
            · rcases Finset.mem_insert.mp hRest with hB | hInC
              · exact absurd (Subtype.ext hB) (fun h => hw.2 (Or.inr h))
              · exact hInC
          exact degree_auxBridgeGraph_inner G huANotComp huBNotComp hwComp
      rw [hLHS]
      unfold edgesBetween
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← G.card_neighborFinset_eq_degree]
      unfold degIn
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext w
        simp only [Finset.mem_union, mem_neighborsIn, SimpleGraph.mem_neighborFinset,
          Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro (⟨_, hAdj⟩ | ⟨_, hAdj⟩) <;> exact hAdj
        · intro hAdj
          rcases hNbrCompSub v hv w hAdj with hwC | hwCyc
          · exact Or.inl ⟨Or.inr (Or.inr hwC), hAdj⟩
          · by_cases hwA : w = uA
            · exact Or.inl ⟨Or.inl hwA, hAdj⟩
            · by_cases hwB : w = uB
              · exact Or.inl ⟨Or.inr (Or.inl hwB), hAdj⟩
              · exact Or.inr ⟨⟨hwCyc, by tauto⟩, hAdj⟩
      · rw [Finset.disjoint_left]
        intro w hwA hwB
        have hA := (mem_neighborsIn.mp hwA).1
        have hB := (mem_neighborsIn.mp hwB).1
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hB
        rcases Finset.mem_insert.mp hA with rfl | hRest
        · exact hB.2 (Or.inl rfl)
        · rcases Finset.mem_insert.mp hRest with rfl | hInC
          · exact hB.2 (Or.inr rfl)
          · exact Finset.disjoint_left.mp hDisjCompCyc hInC hB.1
    -- Edge upper bounds via `weak_attachment_deg_eq_unit`
    have hEdgeUpper : ∀ (excl : Finset V),
        edgesBetween G comp (cyc.toFinset \ excl) ≤
          (strongSet \ excl).card * comp.card + (weakSet \ excl).card := by
      intro excl
      rw [edgesBetween_comm]
      unfold edgesBetween
      have hSubNbr : (cyc.toFinset \ excl).filter (fun w => 0 < degIn G comp w) ⊆
          (strongSet \ excl) ∪ (weakSet \ excl) := by
        intro w hw
        rw [Finset.mem_filter, Finset.mem_sdiff] at hw
        obtain ⟨xW, hxW⟩ := Finset.card_pos.mp hw.2
        rw [mem_neighborsIn] at hxW
        have hwOpen : w ∈ openNeighborhood G comp cyc.toFinset :=
          mem_openNeighborhood.mpr ⟨hw.1.1, xW, hxW.1, SimpleGraph.Adj.symm hxW.2⟩
        by_cases hwS : w ∈ strongSet
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwS, hw.1.2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hwOpen, hwS⟩, hw.1.2⟩)
      calc
        ∑ w ∈ cyc.toFinset \ excl, degIn G comp w
            = ∑ w ∈ (cyc.toFinset \ excl).filter (fun w => 0 < degIn G comp w), degIn G comp w := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hwNot => ?_
              simp only [Finset.mem_filter, not_and] at hwNot
              by_contra hNe; exact hwNot ‹_› (Nat.pos_of_ne_zero hNe)
        _ ≤ ∑ w ∈ (strongSet \ excl) ∪ (weakSet \ excl), degIn G comp w :=
          Finset.sum_le_sum_of_subset hSubNbr
        _ = (∑ w ∈ strongSet \ excl, degIn G comp w) + (∑ w ∈ weakSet \ excl, degIn G comp w) :=
          Finset.sum_union (Finset.disjoint_of_subset_left Finset.sdiff_subset
            (Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.disjoint_sdiff))
        _ ≤ (strongSet \ excl).card * comp.card + (weakSet \ excl).card := by
          refine Nat.add_le_add ?_ ?_
          · calc
              ∑ w ∈ strongSet \ excl, degIn G comp w
                  ≤ ∑ _w ∈ strongSet \ excl, comp.card :=
                    Finset.sum_le_sum fun w _ => Finset.card_le_card (Finset.filter_subset _ _)
              _ = (strongSet \ excl).card * comp.card := by rw [Finset.sum_const, smul_eq_mul]
          · calc
              ∑ w ∈ weakSet \ excl, degIn G comp w
                  ≤ ∑ _w ∈ weakSet \ excl, 1 := Finset.sum_le_sum fun w hw => by
                    rw [weak_attachment_deg_eq_unit hAnc.1.2.1 hStrong hStrongMax (Finset.mem_sdiff.mp hw).1]
              _ = (weakSet \ excl).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hEExc := hEdgeUpper {x, y, z}
    have hEBridge := hEdgeUpper {uA, uB}
    -- Simplify card expressions for `strongSet \ {uA, uB}`, `weakSet \ {uA, uB}`, etc.
    have hSubPair : ({uA, uB} : Finset V) ⊆ strongSet := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hStrongDiffAB : (strongSet \ {uA, uB}).card = strongSet.card - 2 := by
      rw [Finset.card_sdiff_of_subset hSubPair, Finset.card_pair huANeB]
    have hWeakDiffAB : (weakSet \ {uA, uB}).card ≤ weakSet.card :=
      Finset.card_le_card Finset.sdiff_subset
    let thetaAll := (({x, y, z} : Finset V) ∩ strongSet).card
    let sigmaAll := (({x, y, z} : Finset V) ∩ weakSet).card
    have hStrongDiffExc : (strongSet \ {x, y, z}).card + thetaAll = strongSet.card := by
      dsimp only [thetaAll]; rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter _ _
    have hWeakDiffExc : (weakSet \ {x, y, z}).card + sigmaAll = weakSet.card := by
      dsimp only [sigmaAll]; rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter _ _
    -- Apply `anchored_cycle_len_ge_linear_and_wrap`
    obtain ⟨weakWrapVerts, hWrapSubWeak, hSegB⟩ := anchored_cycle_len_ge_linear_and_wrap hAnc hMax
      hComp.2.1 hDisjCompCyc hStrong hStrongGe (bPath.map Subtype.val) hThrough
    rw [List.length_map] at hSegB
    have hThetaLe : (({x, y} : Finset V) ∩ strongSet).card ≤ thetaAll := by
      dsimp only [thetaAll]
      refine Finset.card_le_card fun w hw => ?_
      rw [Finset.mem_inter] at hw ⊢
      refine ⟨?_, hw.2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw.1 with rfl | rfl <;> simp
    have hPhiLeSigma : (({x, y} : Finset V) ∩ weakWrapVerts).card ≤ sigmaAll := by
      dsimp only [sigmaAll]
      refine Finset.card_le_card fun w hw => ?_
      rw [Finset.mem_inter] at hw ⊢
      refine ⟨?_, hWrapSubWeak hw.2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw.1 with rfl | rfl <;> simp
    have hPhiLeWeak : (({x, y} : Finset V) ∩ weakWrapVerts).card ≤ weakSet.card :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (Finset.card_le_card hWrapSubWeak)
    have hPathBound : comp.card * (cyc.length - 1) <
        comp.card * (bPath.length - 1) +
        (strongSet \ {x, y, z}).card * comp.card + (weakSet \ {x, y, z}).card +
        ((strongSet.card - 2) * comp.card + weakSet.card) := by
      have hCardSub : Fintype.card {v : V // v ∈ insert uA (insert uB comp)} - 2 = comp.card := by omega
      rw [hCardSub] at hbSumLe
      rw [hStrongDiffAB] at hEBridge
      omega
    exact avg_deg_path_avoiding_arith hCompGe hCycGe hStrongGe hStrongDiffExc hWeakDiffExc
      hThetaLe hPhiLeSigma hPathBound hSegB

/-- Helper for Branch B (`Case 2` of `thm:24`): given an end-block `(cutV, blkInner)` of `comp`
avoiding `z`, contraction onto `cutV` plus Fan's theorem on `G[blk ∪ {u}] + u cutV` yields
nonemptiness of `N_C(blkInner)` and `N_C(comp \ blk)` and a long `(u, blkInner, cutV)`-path for
every `u ∈ N_C(blkInner)`. -/
private lemma endblock_contraction_paths {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y z : V} (hBi : IsVertexConnected G 2)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hAdjXY : G.Adj x y)
    {cyc : List V} (hAnc : IsAnchoredCycle G x y cyc)
    (hMax : ∀ other : List V, IsAnchoredCycle G x y other → other.length ≤ cyc.length)
    (hCycGe : 4 ≤ cyc.length)
    (hLt : (Fintype.card V - 3) * (cyc.length - 1) <
      ∑ v ∈ (Finset.univ : Finset V) \ {x, y, z}, G.degree v)
    {comp : Finset V} (hComp : IsComponentOf G (Finset.univ \ cyc.toFinset) comp)
    {cutV : V} {blkInner : Finset V} (hzNotInner : z ∉ blkInner)
    (hEndBlk : IsEndBlock G comp cutV blkInner)
    (hIHBJ : ∀ {W : Type u} [Fintype W] [DecidableEq W] (Gsub : SimpleGraph W) [DecidableRel Gsub.Adj],
      Fintype.card W < Fintype.card V → 4 ≤ Fintype.card W → IsVertexConnected Gsub 2 →
      ∀ a b c : W, a ≠ b → a ≠ c → b ≠ c →
        ∃ path : List W, IsSimplePathBetween Gsub a b path ∧
          ∑ v ∈ ((Finset.univ : Finset W) \ {a, b, c}), Gsub.degree v ≤
            (Fintype.card W - 3) * (path.length - 1))
    (hIHFan : ∀ {W : Type u} [Fintype W] [DecidableEq W] (Gsub : SimpleGraph W) [DecidableRel Gsub.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Fintype.card W → IsVertexConnected Gsub 2 →
      ∀ a b : W, a ≠ b →
        ∃ path : List W, IsSimplePathBetween Gsub a b path ∧
          ∑ v ∈ ((Finset.univ : Finset W) \ {a, b}), Gsub.degree v ≤
            (Fintype.card W - 2) * (path.length - 1)) :
    (openNeighborhood G blkInner cyc.toFinset).Nonempty ∧
    (openNeighborhood G (comp \ insert cutV blkInner) cyc.toFinset).Nonempty ∧
    ∀ u ∈ openNeighborhood G blkInner cyc.toFinset, ∃ path : List V,
      IsThroughPath G blkInner u cutV path ∧
      cyc.length + (({x, y, z} : Finset V) ∩ openNeighborhood G blkInner cyc.toFinset).card ≤
        (path.length - 1) + 2 * (openNeighborhood G blkInner cyc.toFinset).card := by
  classical
  let blk : Finset V := insert cutV blkInner
  let restComp : Finset V := comp \ blk
  have hCutMem : cutV ∈ comp := hEndBlk.1
  have hInnerSubErase : blkInner ⊆ comp.erase cutV := hEndBlk.2.1
  have hCutNotInner : cutV ∉ blkInner := fun h => (Finset.mem_erase.mp (hInnerSubErase h)).1 rfl
  have hInnerSubComp : blkInner ⊆ comp := fun w hw => Finset.mem_of_mem_erase (hInnerSubErase hw)
  have hBlkSubComp : blk ⊆ comp := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hIn
    · exact hCutMem
    · exact hInnerSubComp hIn
  have hBlkComp : IsComponentOf G (comp \ {cutV}) blkInner := by
    simpa [Finset.sdiff_singleton_eq_erase] using hEndBlk.2.2.1
  have hBlkConn : IsConnectedSubgraph G blk := endBlock_connected hComp.2.1 hEndBlk
  have hInnerPos : 1 ≤ blkInner.card := Finset.card_pos.mpr hEndBlk.2.2.1.2.1.1
  have hBlkCard : blk.card = blkInner.card + 1 := Finset.card_insert_of_notMem hCutNotInner
  have hDisjCompCyc : Disjoint comp cyc.toFinset :=
    Finset.disjoint_of_subset_left hComp.1 Finset.sdiff_disjoint
  have hDisjBlkCyc : Disjoint blk cyc.toFinset := Finset.disjoint_of_subset_left hBlkSubComp hDisjCompCyc
  have hDisjInnerCyc : Disjoint blkInner cyc.toFinset :=
    Finset.disjoint_of_subset_left hInnerSubComp hDisjCompCyc
  have hxCyc : x ∈ cyc.toFinset := List.mem_toFinset.mpr (List.mem_of_head? hAnc.2.1)
  have hyCyc : y ∈ cyc.toFinset := List.mem_toFinset.mpr (List.mem_of_getLast? hAnc.2.2)
  have hxNotBlk : x ∉ blk := Finset.disjoint_right.mp hDisjBlkCyc hxCyc
  have hyNotBlk : y ∉ blk := Finset.disjoint_right.mp hDisjBlkCyc hyCyc
  have hxNeCut : x ≠ cutV := fun h => hxNotBlk (h ▸ Finset.mem_insert_self _ _)
  have hyNeCut : y ≠ cutV := fun h => hyNotBlk (h ▸ Finset.mem_insert_self _ _)
  -- Every neighbor of `blkInner` outside `blk` lies in `cyc.toFinset`
  have hNbrInnerSub : ∀ v ∈ blkInner, ∀ w : V, G.Adj v w → w ∈ blk ∨ w ∈ cyc.toFinset := by
    intro v hv w hadj
    by_cases hwC : w ∈ cyc.toFinset
    · exact Or.inr hwC
    · have hwComp : w ∈ comp :=
        hComp.2.2 v (hInnerSubComp hv) w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwC⟩) hadj
      by_cases hwCut : w = cutV
      · exact Or.inl (hwCut ▸ Finset.mem_insert_self _ _)
      · exact Or.inl (Finset.mem_insert_of_mem
          (hEndBlk.2.2.1.2.2 v hv w (Finset.mem_erase.mpr ⟨hwCut, hwComp⟩) hadj))
  -- Contract `blk` onto `cutV`: `Gc = contractSubGraph G blk cutV`
  let Vc := insert cutV (Finset.univ \ blk)
  let Gc := contractSubGraph G blk cutV
  have hCycSubDiff : cyc.toFinset ⊆ Finset.univ \ blk := fun w hw =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hDisjBlkCyc hw⟩
  have hDiffCardGe : 4 ≤ (Finset.univ \ blk).card := by
    have hCL : cyc.toFinset.card = cyc.length := List.toFinset_card_of_nodup hAnc.1.2.1
    have := Finset.card_le_card hCycSubDiff; omega
  have hVcCard : Fintype.card {v : V // v ∈ Vc} = Fintype.card V - blkInner.card := by
    rw [Fintype.card_coe, Finset.card_insert_of_notMem (by simp [blk]),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hBlkCard]
    have hBlkLe : blk.card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  have hVcLt : Fintype.card {v : V // v ∈ Vc} < Fintype.card V := by
    have hBlkLe : blk.card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  have hVcGe : 4 ≤ Fintype.card {v : V // v ∈ Vc} := by
    rw [Fintype.card_coe, Finset.card_insert_of_notMem (by simp [blk])]; omega
  have hRemConn : IsConnectedSubgraph G (Finset.univ \ blk) :=
    isConnectedSubgraph_sdiff_endBlock hBi hAnc.1 hComp hCutMem hBlkComp
  have hGcBi : IsVertexConnected Gc 2 :=
    isVertexConnected_contractSubGraph hBi (Finset.mem_insert_self _ _) (by omega) hRemConn
  have hzMemVc : z ∈ Vc := by
    by_cases hzc : z = cutV
    · exact hzc ▸ Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hIn => ?_⟩)
      rcases Finset.mem_insert.mp hIn with hEq | hInI
      · exact hzc hEq
      · exact hzNotInner hInI
  let xN : {v : V // v ∈ Vc} := ⟨x, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxNotBlk⟩)⟩
  let yN : {v : V // v ∈ Vc} := ⟨y, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyNotBlk⟩)⟩
  let zN : {v : V // v ∈ Vc} := ⟨z, hzMemVc⟩
  obtain ⟨pC, hpC, hSumCLe⟩ := hIHBJ Gc hVcLt hVcGe hGcBi xN yN zN
    (fun h => hxy (congrArg Subtype.val h))
    (fun h => hxz (congrArg Subtype.val h))
    (fun h => hyz (congrArg Subtype.val h))
  -- `pC.length ≥ 3`, lifts to an anchored cycle in `G`, hence `pC.length ≤ cyc.length`
  have hpCGe : 3 ≤ pC.length := by
    have hMinD : ∀ w ∈ (Finset.univ : Finset {v : V // v ∈ Vc}) \ {xN, yN, zN}, 2 ≤ Gc.degree w :=
      fun w _ => min_deg_ge_of_isVertexConnected hGcBi w
    have hCardSub : ((Finset.univ : Finset {v : V // v ∈ Vc}) \ {xN, yN, zN}).card =
        Fintype.card {v : V // v ∈ Vc} - 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have hTri : ({xN, yN, zN} : Finset {v : V // v ∈ Vc}).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [xN, yN, zN, hxy, hxz]),
          Finset.card_pair (fun h => hyz (congrArg Subtype.val h))]
      rw [hTri]
    have hAtLeastPair : (Fintype.card {v : V // v ∈ Vc} - 3) * 2 ≤
        ∑ w ∈ (Finset.univ : Finset {v : V // v ∈ Vc}) \ {xN, yN, zN}, Gc.degree w := by
      calc
        (Fintype.card {v : V // v ∈ Vc} - 3) * 2
            = ∑ _w ∈ (Finset.univ : Finset {v : V // v ∈ Vc}) \ {xN, yN, zN}, 2 := by
              rw [Finset.sum_const, smul_eq_mul, hCardSub]
        _ ≤ _ := Finset.sum_le_sum hMinD
    have hMul := le_trans hAtLeastPair hSumCLe
    have := Nat.le_of_mul_le_mul_left hMul (by omega)
    omega
  have hpCLenLe : pC.length ≤ cyc.length := by
    have hAdjC : Gc.Adj yN xN :=
      ⟨fun h => hxy (congrArg Subtype.val h).symm, Or.inl ⟨hyNeCut, hxNeCut, SimpleGraph.Adj.symm hAdjXY⟩⟩
    have hAncC : IsAnchoredCycle Gc xN yN pC :=
      ⟨isSimpleCycle_of_path_adj hpC hpCGe hAdjC, hpC.2.1, hpC.2.2⟩
    obtain ⟨lifted, hLiftedAnc, hLiftGe⟩ :=
      lift_anchoredCycle_of_contractSubGraph hBlkConn (Finset.mem_insert_self _ _) hxNotBlk hyNotBlk hAncC
    exact le_trans hLiftGe (hMax lifted hLiftedAnc)
  -- Degree-sum comparison between `G` and `Gc`:
  let nbrB := openNeighborhood G blkInner cyc.toFinset
  have hDegLeGc : ∀ (v : V) (hv : v ∈ (Finset.univ \ blk) \ {x, y, z}),
      G.degree v ≤ Gc.degree ⟨v, Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hv).1⟩ + degIn G blkInner v := by
    intro v hv
    have hvDiff := (Finset.mem_sdiff.mp hv).1
    have hvNotBlk : v ∉ blk := (Finset.mem_sdiff.mp hvDiff).2
    have hGcDeg := degree_contractSubGraph_of_notMem G (Finset.mem_insert_self cutV blkInner) hvNotBlk
    have hSplit : degIn G (Finset.univ \ blk) v + degIn G blk v = G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      unfold degIn
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext w
        simp only [Finset.mem_union, mem_neighborsIn, SimpleGraph.mem_neighborFinset,
          Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      · rw [Finset.disjoint_left]
        intro w hwA hwB
        exact (Finset.mem_sdiff.mp (mem_neighborsIn.mp hwA).1).2 (mem_neighborsIn.mp hwB).1
    have hBlkSplit : degIn G blk v = (if G.Adj v cutV then 1 else 0) + degIn G blkInner v := by
      unfold degIn
      by_cases hAdjC : G.Adj v cutV
      · have hEq : neighborsIn G blk v = insert cutV (neighborsIn G blkInner v) := by
          ext w; simp only [blk, mem_neighborsIn, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hwI, hAdj⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨hwI, hAdj⟩]
          · rintro (rfl | ⟨hwI, hAdj⟩) <;> [exact ⟨Or.inl rfl, hAdjC⟩; exact ⟨Or.inr hwI, hAdj⟩]
        rw [hEq, Finset.card_insert_of_notMem (fun h => hCutNotInner (mem_neighborsIn.mp h).1)]
        simp [hAdjC]; omega
      · have hEq : neighborsIn G blk v = neighborsIn G blkInner v := by
          ext w; simp only [blk, mem_neighborsIn, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hwI, hAdj⟩
            · exact absurd hAdj hAdjC
            · exact ⟨hwI, hAdj⟩
          · rintro ⟨hwI, hAdj⟩; exact ⟨Or.inr hwI, hAdj⟩
        rw [hEq]; simp [hAdjC]
    change G.degree v ≤ (contractSubGraph G blk cutV).degree
      ⟨v, Finset.mem_insert_of_mem hvDiff⟩ + degIn G blkInner v
    rw [hGcDeg]
    change degIn G (Finset.univ \ insert cutV blkInner) v + degIn G (insert cutV blkInner) v = G.degree v at hSplit
    change degIn G (insert cutV blkInner) v = (if G.Adj v cutV then 1 else 0) + degIn G blkInner v at hBlkSplit
    by_cases hPos : 0 < degIn G (insert cutV blkInner) v <;> by_cases hAdjC : G.Adj v cutV
    · simp only [hPos, hAdjC, ↓reduceIte] at hBlkSplit ⊢; omega
    · simp only [hPos, hAdjC, ↓reduceIte] at hBlkSplit ⊢; omega
    · simp only [hPos, hAdjC, ↓reduceIte] at hBlkSplit ⊢; omega
    · simp only [hPos, hAdjC, ↓reduceIte] at hBlkSplit ⊢; omega
  have hCutDegLe : G.degree cutV ≤ Gc.degree ⟨cutV, Finset.mem_insert_self _ _⟩ + blkInner.card := by
    let cutN : {v : V // v ∈ Vc} := ⟨cutV, Finset.mem_insert_self _ _⟩
    change G.degree cutV ≤ Gc.degree cutN + blkInner.card
    rw [← G.card_neighborFinset_eq_degree, ← Gc.card_neighborFinset_eq_degree]
    have hOutCard : (neighborsIn G (Finset.univ \ blk) cutV).card ≤ (Gc.neighborFinset cutN).card := by
      refine Finset.card_le_card_of_injOn
        (fun w => if hw : w ∈ Finset.univ \ blk then ⟨w, Finset.mem_insert_of_mem hw⟩ else cutN) ?_ ?_
      · intro w hw
        have hwMem := mem_neighborsIn.mp hw
        change (if hw' : w ∈ Finset.univ \ blk then ⟨w, Finset.mem_insert_of_mem hw'⟩ else cutN) ∈
          Gc.neighborFinset cutN
        simp only [hwMem.1, ↓reduceDIte]
        rw [SimpleGraph.mem_neighborFinset]
        have hwNeCut : w ≠ cutV := fun h => (Finset.mem_sdiff.mp hwMem.1).2 (h ▸ Finset.mem_insert_self _ _)
        refine ⟨fun h => hwNeCut (congrArg Subtype.val h).symm,
          Or.inr (Or.inl ⟨rfl, cutV, Finset.mem_insert_self _ _, hwMem.2⟩)⟩
      · intro wA hwA wB hwB hEq
        have hA := (mem_neighborsIn.mp hwA).1
        have hB := (mem_neighborsIn.mp hwB).1
        simp only [hA, hB, ↓reduceDIte] at hEq
        exact congrArg Subtype.val hEq
    have hSplitCut : (G.neighborFinset cutV).card =
        (neighborsIn G (Finset.univ \ blk) cutV).card + (neighborsIn G blkInner cutV).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext w
        simp only [Finset.mem_union, mem_neighborsIn, SimpleGraph.mem_neighborFinset,
          Finset.mem_sdiff, Finset.mem_univ, true_and, blk, Finset.mem_insert]
        constructor
        · intro hAdj
          by_cases hwI : w ∈ blkInner
          · exact Or.inr ⟨hwI, hAdj⟩
          · refine Or.inl ⟨fun hOr => ?_, hAdj⟩
            rcases hOr with hEq | hI
            · exact G.loopless.irrefl cutV (hEq ▸ hAdj)
            · exact hwI hI
        · rintro (⟨_, hAdj⟩ | ⟨_, hAdj⟩) <;> exact hAdj
      · rw [Finset.disjoint_left]
        intro w hwA hwB
        exact (Finset.mem_sdiff.mp (mem_neighborsIn.mp hwA).1).2
          (Finset.mem_insert_of_mem (mem_neighborsIn.mp hwB).1)
    have hInLe : (neighborsIn G blkInner cutV).card ≤ blkInner.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    omega
  -- Aggregate `S_deg ≤ S_c + ∑_{v ∈ blkInner} G.degree v + blkInner.card + edgesBetween G blkInner (cyc \ {x, y, z})`
  have hAggDeg : ∑ v ∈ (Finset.univ : Finset V) \ {x, y, z}, G.degree v ≤
      (∑ w ∈ (Finset.univ : Finset {v : V // v ∈ Vc}) \ {xN, yN, zN}, Gc.degree w) +
      (∑ v ∈ blkInner, G.degree v) + blkInner.card +
      edgesBetween G blkInner (cyc.toFinset \ {x, y, z}) := by
    let outSet := (Finset.univ \ blk) \ {x, y, z}
    have hEdgesOut : ∑ v ∈ outSet, degIn G blkInner v = edgesBetween G blkInner (cyc.toFinset \ {x, y, z}) := by
      rw [edgesBetween_comm]
      unfold edgesBetween
      symm
      refine Finset.sum_subset (Finset.sdiff_subset_sdiff hCycSubDiff (Finset.Subset.refl _)) ?_
      intro v hvOut hvNotC
      rw [Finset.mem_sdiff] at hvOut
      have hvNotCyc : v ∉ cyc.toFinset := fun hC => hvNotC (Finset.mem_sdiff.mpr ⟨hC, hvOut.2⟩)
      have hvNotBlk : v ∉ blk := (Finset.mem_sdiff.mp hvOut.1).2
      unfold degIn
      rw [Finset.card_eq_zero]
      ext w
      simp only [mem_neighborsIn, Finset.notMem_empty, iff_false, not_and]
      intro hwI hAdj
      rcases hNbrInnerSub w hwI v (SimpleGraph.Adj.symm hAdj) with hInB | hInC
      · exact hvNotBlk hInB
      · exact hvNotCyc hInC
    let outGc : Finset {v : V // v ∈ Vc} :=
      ((Finset.univ : Finset {v : V // v ∈ Vc}) \ {xN, yN, zN}).filter (fun w => w.val ≠ cutV)
    have hOutGcSum : ∑ v ∈ outSet, G.degree v ≤
        (∑ w ∈ outGc, Gc.degree w) + edgesBetween G blkInner (cyc.toFinset \ {x, y, z}) := by
      have hBij : ∑ w ∈ outGc, Gc.degree w =
          ∑ v ∈ outSet, if hv : v ∈ Finset.univ \ blk then
            Gc.degree ⟨v, Finset.mem_insert_of_mem hv⟩ else 0 := by
        refine Finset.sum_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
        · intro w hw
          rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
          have hwDiff : w.val ∈ Finset.univ \ blk := by
            rcases Finset.mem_insert.mp w.property with hEq | hD
            · exact absurd hEq hw.2
            · exact hD
          refine Finset.mem_sdiff.mpr ⟨hwDiff, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (hX | hY | hZ) <;> apply hw.1.2
          · exact Or.inl (Subtype.ext hX)
          · exact Or.inr (Or.inl (Subtype.ext hY))
          · exact Or.inr (Or.inr (Subtype.ext hZ))
        · intro _ _ _ _ hEq; exact Subtype.ext hEq
        · intro v hv
          have hvD := (Finset.mem_sdiff.mp hv).1
          have hvNotE := (Finset.mem_sdiff.mp hv).2
          have hvNeCut : v ≠ cutV := fun h => (Finset.mem_sdiff.mp hvD).2 (h ▸ Finset.mem_insert_self _ _)
          refine ⟨⟨v, Finset.mem_insert_of_mem hvD⟩, ?_, rfl⟩
          rw [Finset.mem_filter, Finset.mem_sdiff]
          refine ⟨⟨Finset.mem_univ _, ?_⟩, hvNeCut⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (hX | hY | hZ) <;> apply hvNotE <;> simp only [Finset.mem_insert, Finset.mem_singleton]
          · exact Or.inl (congrArg Subtype.val hX)
          · exact Or.inr (Or.inl (congrArg Subtype.val hY))
          · exact Or.inr (Or.inr (congrArg Subtype.val hZ))
        · intro w hw
          have hwNe : w.val ≠ cutV := (Finset.mem_filter.mp hw).2
          have hwD : w.val ∈ Finset.univ \ blk := by
            rcases Finset.mem_insert.mp w.property with hEq | hD
            · exact absurd hEq hwNe
            · exact hD
          simp only [hwD, ↓reduceDIte]
          rfl
      rw [hBij, ← hEdgesOut, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v hv => ?_
      have hvD := (Finset.mem_sdiff.mp hv).1
      simp only [hvD, ↓reduceDIte]
      exact hDegLeGc v hv
    by_cases hCutEqZ : cutV = z
    · have hPart : (Finset.univ : Finset V) \ {x, y, z} = outSet ∪ blkInner := by
        ext v; simp only [outSet, blk, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hNot
          by_cases hvI : v ∈ blkInner
          · exact Or.inr hvI
          · refine Or.inl ⟨fun hOr => ?_, hNot⟩
            rcases hOr with rfl | hI
            · exact hNot (Or.inr (Or.inr hCutEqZ))
            · exact hvI hI
        · rintro (⟨_, hNot⟩ | hvI)
          · exact hNot
          · rintro (rfl | rfl | rfl)
            · exact hxNotBlk (Finset.mem_insert_of_mem hvI)
            · exact hyNotBlk (Finset.mem_insert_of_mem hvI)
            · exact hzNotInner hvI
      have hDisjO : Disjoint outSet blkInner := by
        rw [Finset.disjoint_left]
        intro v hvO hvI
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvO).1).2 (Finset.mem_insert_of_mem hvI)
      have hOutSubAll : ∑ w ∈ outGc, Gc.degree w ≤
          ∑ w ∈ (Finset.univ : Finset {v : V // v ∈ Vc}) \ {xN, yN, zN}, Gc.degree w :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      rw [hPart, Finset.sum_union hDisjO]
      omega
    · let cutN : {v : V // v ∈ Vc} := ⟨cutV, Finset.mem_insert_self _ _⟩
      have hCutNIn : cutN ∈ (Finset.univ : Finset {v : V // v ∈ Vc}) \ {xN, yN, zN} := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (hX | hY | hZ)
        · exact hxNeCut (congrArg Subtype.val hX).symm
        · exact hyNeCut (congrArg Subtype.val hY).symm
        · exact hCutEqZ (congrArg Subtype.val hZ)
      have hOutGcEq : outGc = ((Finset.univ : Finset {v : V // v ∈ Vc}) \ {xN, yN, zN}).erase cutN := by
        ext w; simp only [outGc, cutN, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hw, hNe⟩; exact ⟨fun h => hNe (congrArg Subtype.val h), hw⟩
        · rintro ⟨hNe, hw⟩; exact ⟨hw, fun h => hNe (Subtype.ext h)⟩
      have hGcSumSplit : Gc.degree cutN + ∑ w ∈ outGc, Gc.degree w =
          ∑ w ∈ (Finset.univ : Finset {v : V // v ∈ Vc}) \ {xN, yN, zN}, Gc.degree w := by
        rw [hOutGcEq]; exact Finset.add_sum_erase _ (fun w => Gc.degree w) hCutNIn
      have hPart : (Finset.univ : Finset V) \ {x, y, z} = insert cutV (outSet ∪ blkInner) := by
        ext v; simp only [outSet, blk, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hNot
          by_cases hvC : v = cutV
          · exact Or.inl hvC
          · by_cases hvI : v ∈ blkInner
            · exact Or.inr (Or.inr hvI)
            · exact Or.inr (Or.inl ⟨by tauto, hNot⟩)
        · rintro (rfl | ⟨_, hNot⟩ | hvI)
          · rintro (hX | hY | hZ)
            · exact hxNeCut hX.symm
            · exact hyNeCut hY.symm
            · exact hCutEqZ hZ
          · exact hNot
          · rintro (rfl | rfl | rfl)
            · exact hxNotBlk (Finset.mem_insert_of_mem hvI)
            · exact hyNotBlk (Finset.mem_insert_of_mem hvI)
            · exact hzNotInner hvI
      have hCutNotOU : cutV ∉ outSet ∪ blkInner := by
        simp only [outSet, blk, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
        tauto
      have hDisjO : Disjoint outSet blkInner := by
        rw [Finset.disjoint_left]
        intro v hvO hvI
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvO).1).2 (Finset.mem_insert_of_mem hvI)
      have hCutDegLe' : G.degree cutV ≤ Gc.degree cutN + blkInner.card := hCutDegLe
      rw [hPart, Finset.sum_insert hCutNotOU, Finset.sum_union hDisjO]
      omega
  -- Bound `edgesBetween G blkInner (cyc \ excl) ≤ (nbrB \ excl).card * blkInner.card`
  have hEdgesBlkLe : ∀ excl : Finset V,
      edgesBetween G blkInner (cyc.toFinset \ excl) ≤ (nbrB \ excl).card * blkInner.card := by
    intro excl
    rw [edgesBetween_comm]
    unfold edgesBetween
    have hSub : (cyc.toFinset \ excl).filter (fun w => 0 < degIn G blkInner w) ⊆ nbrB \ excl := by
      intro w hw
      rw [Finset.mem_filter, Finset.mem_sdiff] at hw
      obtain ⟨xW, hxW⟩ := Finset.card_pos.mp hw.2
      rw [mem_neighborsIn] at hxW
      exact Finset.mem_sdiff.mpr ⟨mem_openNeighborhood.mpr ⟨hw.1.1, xW, hxW.1, SimpleGraph.Adj.symm hxW.2⟩, hw.1.2⟩
    calc
      ∑ w ∈ cyc.toFinset \ excl, degIn G blkInner w
          = ∑ w ∈ (cyc.toFinset \ excl).filter (fun w => 0 < degIn G blkInner w), degIn G blkInner w := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hwNot => ?_
            simp only [Finset.mem_filter, not_and] at hwNot
            by_contra hNe; exact hwNot ‹_› (Nat.pos_of_ne_zero hNe)
      _ ≤ ∑ w ∈ nbrB \ excl, degIn G blkInner w := Finset.sum_le_sum_of_subset hSub
      _ ≤ ∑ _w ∈ nbrB \ excl, blkInner.card :=
        Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)
      _ = (nbrB \ excl).card * blkInner.card := by rw [Finset.sum_const, smul_eq_mul]
  let thetaAll := (({x, y, z} : Finset V) ∩ nbrB).card
  have hNbrDiffExc : (nbrB \ {x, y, z}).card + thetaAll = nbrB.card := by
    dsimp only [thetaAll]; rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter _ _
  -- Key contraction inequality: `blkInner.card * (cyc.length - 1) < ∑_{v ∈ blkInner} deg(v) + blkInner.card + (nbrB \ {x,y,z}).card * blkInner.card`
  have hKeyLt : blkInner.card * (cyc.length - 1) <
      (∑ v ∈ blkInner, G.degree v) + blkInner.card + (nbrB \ {x, y, z}).card * blkInner.card := by
    have hGcBound : ∑ w ∈ (Finset.univ : Finset {v : V // v ∈ Vc}) \ {xN, yN, zN}, Gc.degree w ≤
        (Fintype.card V - blkInner.card - 3) * (cyc.length - 1) := by
      calc
        _ ≤ (Fintype.card {v : V // v ∈ Vc} - 3) * (pC.length - 1) := hSumCLe
        _ ≤ (Fintype.card {v : V // v ∈ Vc} - 3) * (cyc.length - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = (Fintype.card V - blkInner.card - 3) * (cyc.length - 1) := by rw [hVcCard]
    have hMulSplit : (Fintype.card V - 3) * (cyc.length - 1) =
        (Fintype.card V - blkInner.card - 3) * (cyc.length - 1) + blkInner.card * (cyc.length - 1) := by
      rw [← Nat.add_mul]; congr 1; omega
    have hE := hEdgesBlkLe {x, y, z}
    omega
  -- `nbrB` is nonempty (and `openNeighborhood G restComp cyc.toFinset` is nonempty!) by 2-connectedness of `G - {cutV}`
  have hReachCycFromSub : ∀ {sub : Finset V}, sub.Nonempty → sub ⊆ comp \ {cutV} →
      (∀ v ∈ sub, ∀ w ∈ comp \ {cutV}, G.Adj v w → w ∈ sub) →
      (openNeighborhood G sub cyc.toFinset).Nonempty := by
    intro sub hSubNe hSubComp hClosed
    obtain ⟨seed, hSeed⟩ := hSubNe
    have hGConn := hBi.2 {cutV} (by simp)
    have hSeedNotCut : seed ≠ cutV := by
      have := (Finset.mem_sdiff.mp (hSubComp hSeed)).2; simpa using this
    obtain ⟨p, hp, hH, hE⟩ := hGConn.2 seed
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hSeedNotCut]⟩)
      x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hxNeCut]⟩)
    have hHitEx : ∃ k : ℕ, ∃ hk : k < p.length, p[k]'hk ∉ sub := by
      have hPos := isSimplePath_length_pos hp.1
      refine ⟨p.length - 1, by omega, ?_⟩
      rw [isSimplePath_end_getElem ⟨hp.1, hH, hE⟩ hPos]
      intro hxSub
      exact Finset.disjoint_left.mp hDisjCompCyc (Finset.mem_sdiff.mp (hSubComp hxSub)).1 hxCyc
    let hit := Nat.find hHitEx
    obtain ⟨hHitLt, hHitOut⟩ := Nat.find_spec hHitEx
    have hHitPos : 0 < hit := by
      by_contra hLe
      have hZ : hit = 0 := by omega
      have hPathInit : p[0]'(by omega) = seed := isSimplePath_head_getElem ⟨hp.1, hH, hE⟩ (by omega)
      have hEqOrigin : p[0]'(by omega) = p[hit]'hHitLt := by congr 1; omega
      exact hHitOut (hEqOrigin ▸ hPathInit ▸ hSeed)
    have hBackIn : p[hit - 1]'(by omega) ∈ sub := by
      by_contra hNot
      exact Nat.find_min hHitEx (by omega) ⟨by omega, hNot⟩
    have hEdge : G.Adj (p[hit - 1]'(by omega)) (p[hit]'hHitLt) := by
      have hE' := hp.1.2.2 (hit - 1) (by omega)
      have hSucc : hit - 1 + 1 = hit := by omega
      simpa [hSucc] using hE'
    have hHitCyc : p[hit]'hHitLt ∈ cyc.toFinset := by
      by_contra hNotCyc
      have hHitComp : p[hit]'hHitLt ∈ comp :=
        hComp.2.2 _ (Finset.mem_sdiff.mp (hSubComp hBackIn)).1 _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNotCyc⟩) hEdge
      have hHitNeCut : p[hit]'hHitLt ≠ cutV := by
        have := (Finset.mem_sdiff.mp (hp.2 _ (List.getElem_mem hHitLt))).2; simpa using this
      exact hHitOut (hClosed _ hBackIn _
        (Finset.mem_sdiff.mpr ⟨hHitComp, by rw [Finset.mem_singleton]; exact hHitNeCut⟩) hEdge)
    exact ⟨p[hit]'hHitLt, mem_openNeighborhood.mpr ⟨hHitCyc, p[hit - 1]'(by omega), hBackIn, hEdge⟩⟩
  have hNbrBNe : nbrB.Nonempty := hReachCycFromSub hEndBlk.2.2.1.2.1.1 hBlkComp.1 hBlkComp.2.2
  have hRestCycNe : (openNeighborhood G restComp cyc.toFinset).Nonempty := by
    refine hReachCycFromSub hEndBlk.2.2.2.1 ?_ ?_
    · intro v hv
      rw [Finset.mem_sdiff] at hv
      refine Finset.mem_sdiff.mpr ⟨hv.1, ?_⟩
      rw [Finset.mem_singleton]
      exact fun h => hv.2 (h ▸ Finset.mem_insert_self _ _)
    · intro v hv w hw hAdj
      rw [Finset.mem_sdiff] at hv hw
      refine Finset.mem_sdiff.mpr ⟨hw.1, fun hInBlk => ?_⟩
      rcases Finset.mem_insert.mp hInBlk with rfl | hwI
      · exact hw.2 (Finset.mem_singleton_self _)
      · have hvNeCut : v ≠ cutV := fun h => hv.2 (h ▸ Finset.mem_insert_self _ _)
        exact hv.2 (Finset.mem_insert_of_mem (hBlkComp.2.2 w hwI v
          (Finset.mem_sdiff.mpr ⟨hv.1, by simp [hvNeCut]⟩) (SimpleGraph.Adj.symm hAdj)))
  -- Edge between `cutV` and `blkInner` (from `hBlkConn`)
  have hCutNbrInner : ∃ v ∈ blkInner, G.Adj cutV v := by
    obtain ⟨u, hu⟩ := hEndBlk.2.2.1.2.1.1
    obtain ⟨p, hp, hH, hE⟩ := hBlkConn.2 cutV (Finset.mem_insert_self _ _) u (Finset.mem_insert_of_mem hu)
    have hNe : cutV ≠ u := fun h => hCutNotInner (h ▸ hu)
    have hLen := isSimplePathBetween_length_ge_pair ⟨hp.1, hH, hE⟩ hNe
    have hPathInit : p[0]'(by omega) = cutV := isSimplePath_head_getElem ⟨hp.1, hH, hE⟩ (by omega)
    have hSuccMem := hp.2 _ (List.getElem_mem (n := 1) (by omega))
    have hAdjInitSucc := hp.1.2.2 0 (by omega)
    rw [hPathInit] at hAdjInitSucc
    rcases Finset.mem_insert.mp hSuccMem with hEq | hInI
    · rw [hEq] at hAdjInitSucc; exact absurd hAdjInitSucc (G.loopless.irrefl cutV)
    · exact ⟨p[1]'(by omega), hInI, hAdjInitSucc⟩
  -- For every `u ∈ nbrB`, Fan on `auxBridgeGraph G blkInner u cutV` gives `(u, blkInner, cutV)`-path of length `L` with `cyc.length + thetaAll ≤ L + 2 * nbrB.card`!
  have hBlkPath : ∀ u ∈ nbrB, ∃ path : List V, IsThroughPath G blkInner u cutV path ∧
      cyc.length + thetaAll ≤ (path.length - 1) + 2 * nbrB.card := by
    intro u hu
    obtain ⟨huCyc, xU, hxU, hAdjXU⟩ := mem_openNeighborhood.mp hu
    have huNeCut : u ≠ cutV := fun h => Finset.disjoint_left.mp hDisjCompCyc hCutMem (h ▸ huCyc)
    have huNotInner : u ∉ blkInner := Finset.disjoint_right.mp hDisjInnerCyc huCyc
    let Gu := auxBridgeGraph G blkInner u cutV
    have hBiOrSingle : blkInner.card = 1 ∨ IsVertexConnectedSubgraph G blk 2 := by
      by_cases hUnitCard : blkInner.card = 1
      · exact Or.inl hUnitCard
      · have hBlkGe : 3 ≤ (insert cutV blkInner).card := by change 3 ≤ blk.card; omega
        exact Or.inr (endBlock_biconnected hEndBlk hBlkGe)
    have hGuBi : IsVertexConnected Gu 2 :=
      isVertexConnected_auxBridgeGraph_of_endBlock huNeCut huNotInner hCutNotInner
        hEndBlk.2.2.1.2.1 hBiOrSingle ⟨xU, hxU, SimpleGraph.Adj.symm hAdjXU⟩ hCutNbrInner
    have hGuCard : Fintype.card {v : V // v ∈ insert u (insert cutV blkInner)} = blkInner.card + 2 := by
      rw [Fintype.card_coe, Finset.card_insert_of_notMem (by simp [huNeCut, huNotInner]),
        Finset.card_insert_of_notMem hCutNotInner]
    have hGuLt : Fintype.card {v : V // v ∈ insert u (insert cutV blkInner)} < Fintype.card V := by
      have hDisjU := Finset.card_union_of_disjoint hDisjBlkCyc
      have hLe : (blk ∪ cyc.toFinset).card ≤ Fintype.card V := Finset.card_le_univ _
      have hCL : cyc.toFinset.card = cyc.length := List.toFinset_card_of_nodup hAnc.1.2.1
      omega
    let uNode : {v : V // v ∈ insert u (insert cutV blkInner)} := ⟨u, Finset.mem_insert_self _ _⟩
    let cutNode : {v : V // v ∈ insert u (insert cutV blkInner)} :=
      ⟨cutV, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    obtain ⟨pU, hpU, hSumULe⟩ := hIHFan Gu hGuLt (by omega) hGuBi uNode cutNode
      (fun h => huNeCut (congrArg Subtype.val h))
    have hpUGe : 3 ≤ pU.length := by
      have hMinD : ∀ w ∈ (Finset.univ : Finset {v : V // v ∈ insert u (insert cutV blkInner)}) \ {uNode, cutNode},
          2 ≤ Gu.degree w := fun w _ => min_deg_ge_of_isVertexConnected hGuBi w
      have hCardIn : ((Finset.univ : Finset {v : V // v ∈ insert u (insert cutV blkInner)}) \ {uNode, cutNode}).card =
          blkInner.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hGuCard,
          Finset.card_pair (fun h => huNeCut (congrArg Subtype.val h))]
        omega
      have hAtLeastPair : blkInner.card * 2 ≤
          ∑ w ∈ (Finset.univ : Finset {v : V // v ∈ insert u (insert cutV blkInner)}) \ {uNode, cutNode}, Gu.degree w := by
        calc
          blkInner.card * 2 = ∑ _w ∈ (Finset.univ : Finset {v : V // v ∈ insert u (insert cutV blkInner)}) \ {uNode, cutNode}, 2 := by
            rw [Finset.sum_const, smul_eq_mul, hCardIn]
          _ ≤ _ := Finset.sum_le_sum hMinD
      have hSubEq : Fintype.card {v : V // v ∈ insert u (insert cutV blkInner)} - 2 = blkInner.card := by omega
      rw [hSubEq] at hSumULe
      have := Nat.le_of_mul_le_mul_left (le_trans hAtLeastPair hSumULe) (by omega)
      omega
    have hThroughU := through_path_of_auxBridgeGraph huNeCut hpU hpUGe
    -- Degree sum identity: `S_Gu + e(blkInner, C \ {u}) = ∑_{v ∈ blkInner} deg(v)`
    have hGuSumId :
        (∑ w ∈ (Finset.univ : Finset {v : V // v ∈ insert u (insert cutV blkInner)}) \ {uNode, cutNode},
          Gu.degree w) + edgesBetween G blkInner (cyc.toFinset \ {u}) =
        ∑ v ∈ blkInner, G.degree v := by
      have hLHS : ∑ w ∈ (Finset.univ : Finset {v : V // v ∈ insert u (insert cutV blkInner)}) \ {uNode, cutNode},
          Gu.degree w = ∑ v ∈ blkInner, degIn G (insert u (insert cutV blkInner)) v := by
        refine Finset.sum_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
        · intro w hw
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases Finset.mem_insert.mp w.property with hA | hR
          · exact absurd (Subtype.ext hA) (fun h => hw.2 (Or.inl h))
          · rcases Finset.mem_insert.mp hR with hB | hI
            · exact absurd (Subtype.ext hB) (fun h => hw.2 (Or.inr h))
            · exact hI
        · intro _ _ _ _ hEq; exact Subtype.ext hEq
        · intro v hv
          refine ⟨⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)⟩, ?_, rfl⟩
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (hA | hB)
          · have hEq : v = u := congrArg Subtype.val hA; exact huNotInner (hEq ▸ hv)
          · have hEq : v = cutV := congrArg Subtype.val hB; exact hCutNotInner (hEq ▸ hv)
        · intro w hw
          have hwI : w.val ∈ blkInner := by
            rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases Finset.mem_insert.mp w.property with hA | hR
            · exact absurd (Subtype.ext hA) (fun h => hw.2 (Or.inl h))
            · rcases Finset.mem_insert.mp hR with hB | hI
              · exact absurd (Subtype.ext hB) (fun h => hw.2 (Or.inr h))
              · exact hI
          exact degree_auxBridgeGraph_inner G huNotInner hCutNotInner hwI
      rw [hLHS]
      unfold edgesBetween
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← G.card_neighborFinset_eq_degree]
      unfold degIn
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext w
        simp only [Finset.mem_union, mem_neighborsIn, SimpleGraph.mem_neighborFinset,
          Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro (⟨_, hAdj⟩ | ⟨_, hAdj⟩) <;> exact hAdj
        · intro hAdj
          rcases hNbrInnerSub v hv w hAdj with hwB | hwC
          · rcases Finset.mem_insert.mp hwB with rfl | hwI
            · exact Or.inl ⟨Or.inr (Or.inl rfl), hAdj⟩
            · exact Or.inl ⟨Or.inr (Or.inr hwI), hAdj⟩
          · by_cases hwu : w = u
            · exact Or.inl ⟨Or.inl hwu, hAdj⟩
            · exact Or.inr ⟨⟨hwC, hwu⟩, hAdj⟩
      · rw [Finset.disjoint_left]
        intro w hwA hwB
        have hA := (mem_neighborsIn.mp hwA).1
        have hB := (mem_neighborsIn.mp hwB).1
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hB
        rcases Finset.mem_insert.mp hA with rfl | hR
        · exact hB.2 rfl
        · exact Finset.disjoint_left.mp hDisjBlkCyc hR hB.1
    have hEU := hEdgesBlkLe {u}
    have hNbrDiffU : (nbrB \ {u}).card = nbrB.card - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hu), Finset.card_singleton]
    have hSubEq : Fintype.card {v : V // v ∈ insert u (insert cutV blkInner)} - 2 = blkInner.card := by omega
    rw [hSubEq] at hSumULe
    have hMulStrict : blkInner.card * (cyc.length - 1) <
        blkInner.card * ((pU.length - 1) + (nbrB.card - 1) + 1 + (nbrB \ {x, y, z}).card) := by
      have hDist : blkInner.card * ((pU.length - 1) + (nbrB.card - 1) + 1 + (nbrB \ {x, y, z}).card) =
          blkInner.card * (pU.length - 1) + (nbrB.card - 1) * blkInner.card + blkInner.card +
          (nbrB \ {x, y, z}).card * blkInner.card := by ring
      rw [hDist]
      rw [hNbrDiffU] at hEU
      omega
    have hDiv := Nat.lt_of_mul_lt_mul_left hMulStrict
    refine ⟨pU.map Subtype.val, hThroughU, ?_⟩
    rw [List.length_map]
    have hNbrPos : 1 ≤ nbrB.card := Finset.card_pos.mpr hNbrBNe
    omega
  exact ⟨hNbrBNe, hRestCycNe, hBlkPath⟩

/-- Branch B (`Case 2` of `thm:24`): a component `comp` of `G - V(cyc)` of size `≥ 3` that is not
`2`-connected has an end-block avoiding `z`, contradicting `(order - 3) * (cyc.length - 1) < S_deg`. -/
lemma avg_deg_path_branch_nonbiconn {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y z : V} (hBi : IsVertexConnected G 2)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hAdjXY : G.Adj x y)
    {cyc : List V} (hAnc : IsAnchoredCycle G x y cyc)
    (hMax : ∀ other : List V, IsAnchoredCycle G x y other → other.length ≤ cyc.length)
    (hCycGe : 4 ≤ cyc.length)
    (hLt : (Fintype.card V - 3) * (cyc.length - 1) <
      ∑ v ∈ (Finset.univ : Finset V) \ {x, y, z}, G.degree v)
    {comp : Finset V} (hComp : IsComponentOf G (Finset.univ \ cyc.toFinset) comp)
    (hCompGe : 3 ≤ comp.card) (hNotBi : ¬ IsVertexConnectedSubgraph G comp 2)
    (hIHBJ : ∀ {W : Type u} [Fintype W] [DecidableEq W] (Gsub : SimpleGraph W) [DecidableRel Gsub.Adj],
      Fintype.card W < Fintype.card V → 4 ≤ Fintype.card W → IsVertexConnected Gsub 2 →
      ∀ a b c : W, a ≠ b → a ≠ c → b ≠ c →
        ∃ path : List W, IsSimplePathBetween Gsub a b path ∧
          ∑ v ∈ ((Finset.univ : Finset W) \ {a, b, c}), Gsub.degree v ≤
            (Fintype.card W - 3) * (path.length - 1))
    (hIHFan : ∀ {W : Type u} [Fintype W] [DecidableEq W] (Gsub : SimpleGraph W) [DecidableRel Gsub.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Fintype.card W → IsVertexConnected Gsub 2 →
      ∀ a b : W, a ≠ b →
        ∃ path : List W, IsSimplePathBetween Gsub a b path ∧
          ∑ v ∈ ((Finset.univ : Finset W) \ {a, b}), Gsub.degree v ≤
            (Fintype.card W - 2) * (path.length - 1)) : False := by
  classical
  obtain ⟨cutV, blkInner, hzNotInner, hEndBlk⟩ :=
    exists_endBlock_avoiding hComp.2.1 hCompGe hNotBi z
  obtain ⟨hNbrBNe, hRestCycNe, hBlkPath⟩ :=
    endblock_contraction_paths hBi hxy hxz hyz hAdjXY hAnc hMax hCycGe hLt hComp
      hzNotInner hEndBlk hIHBJ hIHFan
  let blk : Finset V := insert cutV blkInner
  let restComp : Finset V := comp \ blk
  let nbrB : Finset V := openNeighborhood G blkInner cyc.toFinset
  let thetaAll : ℕ := (({x, y, z} : Finset V) ∩ nbrB).card
  have hCutMem : cutV ∈ comp := hEndBlk.1
  have hInnerSubErase : blkInner ⊆ comp.erase cutV := hEndBlk.2.1
  have hCutNotInner : cutV ∉ blkInner := fun h => (Finset.mem_erase.mp (hInnerSubErase h)).1 rfl
  have hInnerSubComp : blkInner ⊆ comp := fun w hw => Finset.mem_of_mem_erase (hInnerSubErase hw)
  have hDisjCompCyc : Disjoint comp cyc.toFinset :=
    Finset.disjoint_of_subset_left hComp.1 Finset.sdiff_disjoint
  have hDisjInnerCyc : Disjoint blkInner cyc.toFinset :=
    Finset.disjoint_of_subset_left hInnerSubComp hDisjCompCyc
  -- Split into Claim (a) and Claim (b)
  by_cases hClaimA : ∃ w ∈ openNeighborhood G restComp cyc.toFinset, (nbrB \ {w}).Nonempty
  · -- Claim (a): pick `w ∈ N_C(restComp)` with `nbrB \ {w}` nonempty
    obtain ⟨w, hwRest, hDiffNe⟩ := hClaimA
    obtain ⟨hwCyc, wInner, hwInnerMem, hAdjW⟩ := mem_openNeighborhood.mp hwRest
    let tPlus : Finset V := insert w nbrB
    have hTPlusSub : tPlus ⊆ openNeighborhood G comp cyc.toFinset := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvB
      · exact mem_openNeighborhood.mpr ⟨hwCyc, wInner, (Finset.mem_sdiff.mp hwInnerMem).1, hAdjW⟩
      · obtain ⟨hvC, a, haI, hAdjA⟩ := mem_openNeighborhood.mp hvB
        exact mem_openNeighborhood.mpr ⟨hvC, a, hInnerSubComp haI, hAdjA⟩
    have hTPlusCyc : tPlus ⊆ cyc.toFinset := Finset.Subset.trans hTPlusSub openNeighborhood_subset
    have hTPlusGe : 2 ≤ tPlus.card := by
      obtain ⟨uPick, huPick⟩ := hDiffNe
      rw [Finset.mem_sdiff, Finset.mem_singleton] at huPick
      have hSub : ({w, uPick} : Finset V) ⊆ tPlus := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem huPick.1
      have hP := Finset.card_pair (Ne.symm huPick.2)
      have := Finset.card_le_card hSub; omega
    let idxs := sortedCycleIndices cyc tPlus
    have hIdxsLen : idxs.length = tPlus.card := sortedCycleIndices_length hAnc.1.2.1 hTPlusCyc
    have hIdxsLen' : (sortedCycleIndices cyc tPlus).length = tPlus.card := hIdxsLen
    have hPosLen : 0 < idxs.length := by omega
    obtain ⟨pW, hpW, hGetW⟩ := List.getElem_of_mem (List.mem_toFinset.mp hwCyc)
    have hpWIn : (⟨pW, hpW⟩ : Fin cyc.length) ∈ idxs :=
      sortedCycleIndices_mem.mpr (by rw [hGetW]; exact Finset.mem_insert_self w nbrB)
    obtain ⟨posW, hPosW, hIdxsW⟩ := List.getElem_of_mem hpWIn
    let rPickVal : ℕ := if posW + 1 < idxs.length then posW else posW - 1
    have hrPickLt : rPickVal + 1 < idxs.length := by dsimp [rPickVal]; split_ifs <;> omega
    let rPick : Fin idxs.length := ⟨rPickVal, by omega⟩
    let rWrap : Fin idxs.length := ⟨idxs.length - 1, Nat.sub_lt hPosLen Nat.zero_lt_one⟩
    have hrPickNeWrap : rPick ≠ rWrap := by
      intro hEq; have := congrArg Fin.val hEq; dsimp [rPick, rWrap] at this; omega
    let endA := cyc[(idxs[rPick.val]'rPick.isLt).val]'(idxs[rPick.val]'rPick.isLt).isLt
    let endB := cyc[(idxs[rPick.val + 1]'hrPickLt).val]'(idxs[rPick.val + 1]'hrPickLt).isLt
    have hEndNe : endA ≠ endB := by
      intro hEq
      have hLt := sortedCycleIndices_getElem_lt (rPick.isLt) (by omega : rPick.val + 1 < (sortedCycleIndices cyc tPlus).length) (by omega)
      have hEqIdx := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hEq
      dsimp only [idxs] at hEqIdx
      omega
    have hEndPair : (endA = w ∧ endB ∈ nbrB) ∨ (endB = w ∧ endA ∈ nbrB) := by
      by_cases hBranch : posW + 1 < idxs.length
      · left
        have hEqA : endA = w := by
          dsimp only [endA, rPick, rPickVal]; simp only [hBranch, ↓reduceIte, hIdxsW]; exact hGetW
        have hMemB : endB ∈ tPlus := sortedCycleIndices_mem.mp (List.getElem_mem hrPickLt)
        rcases Finset.mem_insert.mp hMemB with hEqB | hInB
        · exact absurd (hEqA.trans hEqB.symm) hEndNe
        · exact ⟨hEqA, hInB⟩
      · right
        have hEqB : endB = w := by
          dsimp only [endB, rPick, rPickVal]; simp only [hBranch, ↓reduceIte]
          have hSucc : posW - 1 + 1 = posW := by omega
          simp only [hSucc, hIdxsW]; exact hGetW
        have hMemA : endA ∈ tPlus := sortedCycleIndices_mem.mp (List.getElem_mem rPick.isLt)
        rcases Finset.mem_insert.mp hMemA with hEqA | hInA
        · exact absurd (hEqA.trans hEqB.symm) hEndNe
        · exact ⟨hEqB, hInA⟩
    have hGlueLong : ∀ u ∈ nbrB, u ≠ w → ∃ longP : List V,
        IsThroughPath G comp u w longP ∧ cyc.length + thetaAll + 2 ≤ (longP.length - 1) + 2 * nbrB.card := by
      intro u hu huNeW
      obtain ⟨pU, hpU, hLenU⟩ := hBlkPath u hu
      have hRestConn : IsConnectedSubgraph G (comp \ blkInner) :=
        isConnectedSubgraph_sdiff_cut_component hComp.2.1 hCutMem hEndBlk.2.2.1
      have hWInDiff : wInner ∈ comp \ blkInner := by
        rw [Finset.mem_sdiff] at hwInnerMem ⊢
        exact ⟨hwInnerMem.1, fun hIn => hwInnerMem.2 (Finset.mem_insert_of_mem hIn)⟩
      obtain ⟨qR, hqR, hqH, hqE⟩ := hRestConn.2 cutV
        (Finset.mem_sdiff.mpr ⟨hCutMem, hCutNotInner⟩) wInner hWInDiff
      have hCutNeW : cutV ≠ wInner := fun h => (Finset.mem_sdiff.mp hwInnerMem).2 (h ▸ Finset.mem_insert_self _ _)
      have hqLenGe : 2 ≤ qR.length := isSimplePathBetween_length_ge_pair ⟨hqR.1, hqH, hqE⟩ hCutNeW
      let longP := pU.dropLast ++ qR ++ [w]
      have hpULenGe : 3 ≤ pU.length := hpU.2.2.1
      have hDropLen : pU.dropLast.length = pU.length - 1 := List.length_dropLast
      have hLongLen : longP.length = pU.length - 1 + qR.length + 1 := by simp [longP, hDropLen]; omega
      have hDropNodup : pU.dropLast.Nodup := hpU.1.1.2.1.sublist (List.dropLast_sublist _)
      have hDropMem : ∀ (k : ℕ) (hk : k < pU.dropLast.length), pU.dropLast[k]'hk = pU[k]'(by omega) := by
        intro k hk; exact List.getElem_dropLast hk
      have hDropIn : ∀ v ∈ pU.dropLast, v = u ∨ v ∈ blkInner := by
        intro v hv
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
        rw [hDropMem k hk]
        by_cases hkZ : k = 0
        · subst hkZ; left; exact isSimplePath_head_getElem hpU.1 (by omega)
        · right; exact hpU.2.2.2 k (by omega) (by omega)
      have huCyc : u ∈ cyc.toFinset := openNeighborhood_subset hu
      have hLongNodup : longP.Nodup := by
        simp only [longP, List.nodup_append, List.nodup_singleton, List.mem_singleton, true_and]
        refine ⟨⟨hDropNodup, hqR.1.2.1, fun a ha b hb hEq => ?_⟩, fun a ha b hb hEq => ?_⟩
        · subst hEq
          have hbDiff := Finset.mem_sdiff.mp (hqR.2 a hb)
          rcases hDropIn a ha with rfl | haI
          · exact Finset.disjoint_left.mp hDisjCompCyc hbDiff.1 huCyc
          · exact hbDiff.2 haI
        · subst hb; subst hEq
          rcases List.mem_append.mp ha with haD | haQ
          · rcases hDropIn a haD with rfl | haI
            · exact huNeW rfl
            · exact Finset.disjoint_left.mp hDisjInnerCyc haI hwCyc
          · exact Finset.disjoint_left.mp hDisjCompCyc (Finset.mem_sdiff.mp (hqR.2 a haQ)).1 hwCyc
      have hLongGetDrop : ∀ (k : ℕ) (hk : k < pU.dropLast.length), longP[k]'(by omega) = pU[k]'(by omega) := by
        intro k hk
        simp only [longP, List.append_assoc]
        rw [List.getElem_append_left hk, hDropMem k hk]
      have hLongGetQ : ∀ (k : ℕ) (hk : k < qR.length), longP[pU.dropLast.length + k]'(by omega) = qR[k]'hk := by
        intro k hk
        simp only [longP]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        simp
      have hLongPath : IsSimplePathBetween G u w longP := by
        refine ⟨⟨by intro hNil; have := congrArg List.length hNil; simp [hLongLen] at this,
          hLongNodup, fun idx hIdx => ?_⟩, ?_, by simp [longP]⟩
        · by_cases hInD : idx + 1 < pU.dropLast.length
          · rw [hLongGetDrop idx (by omega), hLongGetDrop (idx + 1) hInD]
            exact hpU.1.1.2.2 idx (by omega)
          · by_cases hBrD : idx + 1 = pU.dropLast.length
            · rw [hLongGetDrop idx (by omega)]
              have hB : longP[idx + 1]'hIdx = cutV := by
                have hEq : longP[idx + 1]'hIdx = longP[pU.dropLast.length + 0]'(by omega) := by congr 1
                rw [hEq, hLongGetQ 0 (by omega)]
                exact isSimplePath_head_getElem ⟨hqR.1, hqH, hqE⟩ (by omega)
              rw [hB]
              have hEndU : pU[idx + 1]'(by omega) = cutV := by
                have hEq : pU[idx + 1]'(by omega) = pU[pU.length - 1]'(by omega) := by congr 1; omega
                rw [hEq]; exact isSimplePath_end_getElem hpU.1 (by omega)
              have hEdge := hpU.1.1.2.2 idx (by omega)
              rwa [hEndU] at hEdge
            · by_cases hInQ : idx + 1 < pU.dropLast.length + qR.length
              · have hA : longP[idx]'(by omega) = qR[idx - pU.dropLast.length]'(by omega) := by
                  rw [← hLongGetQ (idx - pU.dropLast.length) (by omega)]; congr 1; omega
                have hB : longP[idx + 1]'hIdx = qR[idx - pU.dropLast.length + 1]'(by omega) := by
                  rw [← hLongGetQ (idx - pU.dropLast.length + 1) (by omega)]; congr 1; omega
                rw [hA, hB]
                exact hqR.1.2.2 (idx - pU.dropLast.length) (by omega)
              · have hA : longP[idx]'(by omega) = wInner := by
                  have hEq : longP[idx]'(by omega) = longP[pU.dropLast.length + (qR.length - 1)]'(by omega) := by
                    congr 1; omega
                  rw [hEq, hLongGetQ (qR.length - 1) (by omega)]
                  exact isSimplePath_end_getElem ⟨hqR.1, hqH, hqE⟩ (by omega)
                have hB : longP[idx + 1]'hIdx = w := by
                  simp only [longP]
                  rw [List.getElem_append_right (by simp; omega)]
                  simp
                rw [hA, hB]; exact hAdjW
        · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), hLongGetDrop 0 (by omega)]
          exact congrArg some (isSimplePath_head_getElem hpU.1 (by omega))
      refine ⟨longP, ⟨hLongPath, huNeW, by omega, fun idx hLo hHi => ?_⟩, by dsimp only [thetaAll, nbrB]; omega⟩
      by_cases hInD : idx < pU.dropLast.length
      · rw [hLongGetDrop idx hInD]
        exact hInnerSubComp (hpU.2.2.2 idx hLo (by omega))
      · have hEq : longP[idx]'(by omega) = qR[idx - pU.dropLast.length]'(by omega) := by
          rw [← hLongGetQ (idx - pU.dropLast.length) (by omega)]; congr 1; omega
        rw [hEq]
        exact (Finset.mem_sdiff.mp (hqR.2 _ (List.getElem_mem (n := idx - pU.dropLast.length) (by omega)))).1
    have hPickBound : cyc.length + thetaAll + 2 ≤
        cycleDist cyc.length (idxs[rPick.val]'rPick.isLt).val
          (idxs[(rPick.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val + 2 * nbrB.card := by
      have hMod : (rPick.val + 1) % idxs.length = rPick.val + 1 := Nat.mod_eq_of_lt hrPickLt
      have hLtVal : (idxs[rPick.val]'rPick.isLt).val < (idxs[rPick.val + 1]'hrPickLt).val :=
        sortedCycleIndices_getElem_lt rPick.isLt (by omega : rPick.val + 1 < (sortedCycleIndices cyc tPlus).length) (by omega)
      have hDistEq : cycleDist cyc.length (idxs[rPick.val]'rPick.isLt).val
          (idxs[(rPick.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val =
          (idxs[rPick.val + 1]'hrPickLt).val - (idxs[rPick.val]'rPick.isLt).val := by
        simp only [hMod]; unfold cycleDist; simp [Nat.le_of_lt hLtVal]
      rw [hDistEq]
      rcases hEndPair with ⟨hEqA, hMemB⟩ | ⟨hEqB, hMemA⟩
      · obtain ⟨longP, hLongP, hLenB⟩ := hGlueLong endB hMemB (Ne.symm (hEqA ▸ hEndNe))
        have hRev := isThroughPath_reverse hLongP
        rw [← hEqA] at hRev
        have hLB := linear_dist_ge_through_of_longest_anchored hAnc hMax hDisjCompCyc hLtVal hRev
        rw [List.length_reverse] at hLB; omega
      · obtain ⟨longP, hLongP, hLenB⟩ := hGlueLong endA hMemA (hEqB ▸ hEndNe)
        rw [← hEqB] at hLongP
        have hLB := linear_dist_ge_through_of_longest_anchored hAnc hMax hDisjCompCyc hLtVal hLongP
        omega
    have hOtherBound : ∀ r : Fin idxs.length, r ≠ rPick → r ≠ rWrap →
        2 ≤ cycleDist cyc.length (idxs[r.val]'r.isLt).val
          (idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val := by
      intro r _ hrW
      have hrLt : r.val + 1 < idxs.length := by
        have := r.isLt; have : r.val ≠ idxs.length - 1 := fun h => hrW (Fin.ext h); omega
      have hMod : (r.val + 1) % idxs.length = r.val + 1 := Nat.mod_eq_of_lt hrLt
      have hLtVal : (idxs[r.val]'r.isLt).val < (idxs[r.val + 1]'hrLt).val :=
        sortedCycleIndices_getElem_lt r.isLt (by omega : r.val + 1 < (sortedCycleIndices cyc tPlus).length) (by omega)
      have hDistEq : cycleDist cyc.length (idxs[r.val]'r.isLt).val
          (idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val =
          (idxs[r.val + 1]'hrLt).val - (idxs[r.val]'r.isLt).val := by
        simp only [hMod]; unfold cycleDist; simp [Nat.le_of_lt hLtVal]
      rw [hDistEq]
      have hMemA : cyc[(idxs[r.val]'r.isLt).val]'(idxs[r.val]'r.isLt).isLt ∈ openNeighborhood G comp cyc.toFinset :=
        hTPlusSub (sortedCycleIndices_mem.mp (List.getElem_mem r.isLt))
      have hMemB : cyc[(idxs[r.val + 1]'hrLt).val]'(idxs[r.val + 1]'hrLt).isLt ∈ openNeighborhood G comp cyc.toFinset :=
        hTPlusSub (sortedCycleIndices_mem.mp (List.getElem_mem hrLt))
      obtain ⟨_, a, haComp, hAdjA⟩ := mem_openNeighborhood.mp hMemA
      obtain ⟨_, b, hbComp, hAdjB⟩ := mem_openNeighborhood.mp hMemB
      obtain ⟨innerP, hInnerP, hIH, hIE⟩ := hComp.2.1.2 a haComp b hbComp
      have hUNe : cyc[(idxs[r.val]'r.isLt).val]'(idxs[r.val]'r.isLt).isLt ≠
          cyc[(idxs[r.val + 1]'hrLt).val]'(idxs[r.val + 1]'hrLt).isLt := fun hEq => by
        have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hEq; omega
      have hANot : cyc[(idxs[r.val]'r.isLt).val]'(idxs[r.val]'r.isLt).isLt ∉ comp :=
        Finset.disjoint_right.mp hDisjCompCyc (List.mem_toFinset.mpr (List.getElem_mem (idxs[r.val]'r.isLt).isLt))
      have hBNot : cyc[(idxs[r.val + 1]'hrLt).val]'(idxs[r.val + 1]'hrLt).isLt ∉ comp :=
        Finset.disjoint_right.mp hDisjCompCyc (List.mem_toFinset.mpr (List.getElem_mem (idxs[r.val + 1]'hrLt).isLt))
      have hThrough := isThroughPath_of_inner_path hUNe hANot hBNot
        (SimpleGraph.Adj.symm hAdjA) (SimpleGraph.Adj.symm hAdjB) hInnerP hIH hIE
      have hLB := linear_dist_ge_through_of_longest_anchored hAnc hMax hDisjCompCyc hLtVal hThrough
      have hPos := isSimplePath_length_pos hInnerP.1
      simp only [List.length_append, List.length_singleton] at hLB; omega
    have hWrapB := wrap_segment_bound_of_longest_anchored hAnc hMax hComp.2.1 hDisjCompCyc
      hTPlusSub hTPlusGe (Finset.empty_subset _) (Finset.disjoint_empty_right _)
    have hModW : (rWrap.val + 1) % idxs.length = 0 := by
      dsimp [rWrap]; have : idxs.length - 1 + 1 = idxs.length := by omega
      rw [this, Nat.mod_self]
    have hWrapDist : 3 ≤ cycleDist cyc.length (idxs[rWrap.val]'rWrap.isLt).val
        (idxs[(rWrap.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val +
        (({x, y} : Finset V) ∩ tPlus).card := by
      dsimp only at hWrapB
      simp only [hModW]
      have hEmpC : ((Finset.univ : Finset (Fin cyc.length)).filter (fun pos : Fin cyc.length =>
          cyc[pos.val]'pos.isLt ∈ (∅ : Finset V) ∧
          inOpenCycleArc cyc.length (idxs[idxs.length - 1]'(Nat.sub_lt hPosLen Nat.zero_lt_one)).val
            (idxs[0]'hPosLen).val pos.val)).card = 0 := by simp
      have hEmpI : (((Finset.univ : Finset (Fin cyc.length)).filter (fun pos : Fin cyc.length =>
          cyc[pos.val]'pos.isLt ∈ (∅ : Finset V) ∧
          inOpenCycleArc cyc.length (idxs[idxs.length - 1]'(Nat.sub_lt hPosLen Nat.zero_lt_one)).val
            (idxs[0]'hPosLen).val pos.val)).image (fun pos : Fin cyc.length => cyc[pos.val]'pos.isLt)) = ∅ := by simp
      rw [hEmpC, hEmpI, Finset.inter_empty, Finset.card_empty] at hWrapB
      exact (by omega : 3 ≤ cycleDist cyc.length (idxs[rWrap.val]'rWrap.isLt).val (idxs[0]'hPosLen).val +
        (({x, y} : Finset V) ∩ tPlus).card)
    have hSegSum := cycle_len_eq_sum_segments hAnc.1.2.1 hTPlusCyc hTPlusGe
    let segF : Fin idxs.length → ℕ := fun r =>
      cycleDist cyc.length (idxs[r.val]'r.isLt).val
        (idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val
    let restIdx : Finset (Fin idxs.length) := Finset.univ \ {rPick, rWrap}
    have hRestCard : restIdx.card = tPlus.card - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
        Finset.card_pair hrPickNeWrap, hIdxsLen]
    have hSumEq : segF rPick + segF rWrap + ∑ r ∈ restIdx, segF r = cyc.length := by
      have hU : Finset.univ = ({rPick, rWrap} : Finset (Fin idxs.length)) ∪ restIdx := by
        ext r; simp [restIdx]
      have hEq : ∑ r : Fin idxs.length, segF r = cyc.length := hSegSum
      trans (∑ r : Fin idxs.length, segF r)
      · conv_rhs => rw [hU]
        rw [Finset.sum_union Finset.disjoint_sdiff, Finset.sum_pair hrPickNeWrap]
      · exact hEq
    have hRestGe : 2 * (tPlus.card - 2) ≤ ∑ r ∈ restIdx, segF r := by
      calc
        2 * (tPlus.card - 2) = ∑ _r ∈ restIdx, 2 := by
          rw [Finset.sum_const, smul_eq_mul, hRestCard, Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun r hr => by
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hr
          exact hOtherBound r (fun h => hr.2 (Or.inl h)) (fun h => hr.2 (Or.inr h))
    by_cases hwInNbrB : w ∈ nbrB
    · have hTPlusEq : tPlus = nbrB := Finset.insert_eq_of_mem hwInNbrB
      have hEtaLe : (({x, y} : Finset V) ∩ tPlus).card ≤ thetaAll := by
        rw [hTPlusEq]; dsimp only [thetaAll]
        refine Finset.card_le_card fun v hv => ?_
        rw [Finset.mem_inter] at hv ⊢
        refine ⟨?_, hv.2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv.1 with rfl | rfl <;> simp
      have hNbrGe : 2 ≤ nbrB.card := by rw [← hTPlusEq]; exact hTPlusGe
      rw [hTPlusEq] at hRestGe
      dsimp only [segF] at hSumEq hRestGe
      omega
    · have hTPlusCard : tPlus.card = nbrB.card + 1 := Finset.card_insert_of_notMem hwInNbrB
      have hEtaLe : (({x, y} : Finset V) ∩ tPlus).card ≤ 2 :=
        le_trans (Finset.card_le_card Finset.inter_subset_left) Finset.card_le_two
      have hNbrPos : 1 ≤ nbrB.card := Finset.card_pos.mpr hNbrBNe
      rw [hTPlusCard] at hRestGe
      dsimp only [segF] at hSumEq hRestGe
      omega
  · -- Claim (b): `nbrB = {u}` and `openNeighborhood G restComp cyc.toFinset ⊆ {u}`
    push Not at hClaimA
    obtain ⟨u, huRest⟩ := hRestCycNe
    have hDiffEmpty : nbrB \ {u} = ∅ := hClaimA u huRest
    have hNbrBSub : nbrB ⊆ {u} := Finset.sdiff_eq_empty_iff_subset.mp hDiffEmpty
    have hNbrBEq : nbrB = {u} := by
      obtain ⟨v, hv⟩ := hNbrBNe
      have hvEq : v = u := Finset.mem_singleton.mp (hNbrBSub hv)
      subst hvEq
      exact Finset.Subset.antisymm hNbrBSub (Finset.singleton_subset_iff.mpr hv)
    have hRestSubU : openNeighborhood G restComp cyc.toFinset ⊆ {u} := by
      intro w hw
      have hEmpty : nbrB \ {w} = ∅ := hClaimA w hw
      have hSub := Finset.sdiff_eq_empty_iff_subset.mp hEmpty
      have huIn : u ∈ nbrB := hNbrBEq ▸ Finset.mem_singleton_self u
      have : u = w := Finset.mem_singleton.mp (hSub huIn)
      exact this ▸ Finset.mem_singleton_self u
    -- Since `G` is 2-connected, `openNeighborhood G comp cyc.toFinset` has a vertex `w ≠ u`
    have hOtherNbr : ∃ w ∈ openNeighborhood G comp cyc.toFinset, w ≠ u := by
      have hGConn := hBi.2 {u} (by simp)
      have hCutNeU : cutV ≠ u := fun h =>
        Finset.disjoint_left.mp hDisjCompCyc hCutMem (h ▸ openNeighborhood_subset huRest)
      have hCycRem : (cyc.toFinset \ {u}).Nonempty := by
        apply Finset.card_pos.mp
        have hCL : cyc.toFinset.card = cyc.length := List.toFinset_card_of_nodup hAnc.1.2.1
        have hSum := Finset.card_sdiff_add_card_inter cyc.toFinset {u}
        have hIntLe : (cyc.toFinset ∩ {u}).card ≤ 1 :=
          le_trans (Finset.card_le_card Finset.inter_subset_right) (by simp)
        omega
      obtain ⟨cSeed, hcSeed⟩ := hCycRem
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hcSeed
      obtain ⟨p, hp, hH, hE⟩ := hGConn.2 cutV
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hCutNeU]⟩)
        cSeed (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hcSeed.2]⟩)
      have hHitEx : ∃ k : ℕ, ∃ hk : k < p.length, p[k]'hk ∈ cyc.toFinset := by
        have hPos := isSimplePath_length_pos hp.1
        exact ⟨p.length - 1, by omega, by
          rw [isSimplePath_end_getElem ⟨hp.1, hH, hE⟩ hPos]; exact hcSeed.1⟩
      let hit := Nat.find hHitEx
      obtain ⟨hHitLt, hHitCyc⟩ := Nat.find_spec hHitEx
      have hHitPos : 0 < hit := by
        by_contra hLe
        have hZ : hit = 0 := by omega
        have hPathInit : p[0]'(by omega) = cutV := isSimplePath_head_getElem ⟨hp.1, hH, hE⟩ (by omega)
        have hEqOrigin : p[0]'(by omega) = p[hit]'hHitLt := by congr 1; omega
        exact Finset.disjoint_left.mp hDisjCompCyc hCutMem (hPathInit ▸ hEqOrigin ▸ hHitCyc)
      have hWalkInComp : ∀ (j : ℕ) (hj : j < hit), p[j]'(by omega) ∈ comp := by
        intro j
        induction j with
        | zero => intro _; rw [isSimplePath_head_getElem ⟨hp.1, hH, hE⟩ (by omega)]; exact hCutMem
        | succ m ih =>
          intro hm
          have hNotCyc : p[m + 1]'(by omega) ∉ cyc.toFinset :=
            fun hC => Nat.find_min hHitEx hm ⟨by omega, hC⟩
          exact hComp.2.2 _ (ih (by omega)) _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNotCyc⟩)
            (hp.1.2.2 m (by omega))
      have hEdge : G.Adj (p[hit - 1]'(by omega)) (p[hit]'hHitLt) := by
        have hE' := hp.1.2.2 (hit - 1) (by omega)
        have hSucc : hit - 1 + 1 = hit := by omega
        simpa [hSucc] using hE'
      have hHitNeU : p[hit]'hHitLt ≠ u := by
        have hM := (Finset.mem_sdiff.mp (hp.2 _ (List.getElem_mem hHitLt))).2
        simpa [hit] using hM
      exact ⟨p[hit]'hHitLt, mem_openNeighborhood.mpr ⟨hHitCyc, p[hit - 1]'(by omega),
        hWalkInComp (hit - 1) (by omega), hEdge⟩, hHitNeU⟩
    obtain ⟨w, hwOpen, hwNeU⟩ := hOtherNbr
    obtain ⟨hwCyc, aW, haWComp, hAdjAW⟩ := mem_openNeighborhood.mp hwOpen
    have hAdjCutW : G.Adj cutV w := by
      by_cases hInI : aW ∈ blkInner
      · have hwB : w ∈ nbrB := mem_openNeighborhood.mpr ⟨hwCyc, aW, hInI, hAdjAW⟩
        exact absurd (Finset.mem_singleton.mp (hNbrBEq ▸ hwB)) hwNeU
      · by_cases hEqC : aW = cutV
        · exact hEqC ▸ hAdjAW
        · have hInR : aW ∈ restComp := Finset.mem_sdiff.mpr ⟨haWComp, fun hIn => by
            rcases Finset.mem_insert.mp hIn with rfl | hI <;> [exact hEqC rfl; exact hInI hI]⟩
          have hwR : w ∈ openNeighborhood G restComp cyc.toFinset :=
            mem_openNeighborhood.mpr ⟨hwCyc, aW, hInR, hAdjAW⟩
          exact absurd (Finset.mem_singleton.mp (hRestSubU hwR)) hwNeU
    have huInNbrB : u ∈ openNeighborhood G blkInner cyc.toFinset := by
      change u ∈ nbrB; rw [hNbrBEq]; exact Finset.mem_singleton_self u
    obtain ⟨pU, hpU, hLenU⟩ := hBlkPath u huInNbrB
    let longP := pU ++ [w]
    have hpULenGe : 3 ≤ pU.length := hpU.2.2.1
    have hLongLen : longP.length = pU.length + 1 := by simp [longP]
    have hLongNodup : longP.Nodup := by
      rw [List.nodup_append]
      refine ⟨hpU.1.1.2.1, List.nodup_singleton w, fun a ha b hb hEq => ?_⟩
      rw [List.mem_singleton.mp hb] at hEq; subst hEq
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      by_cases hkZ : k = 0
      · subst hkZ; exact hwNeU (isSimplePath_head_getElem hpU.1 (by omega))
      · by_cases hkE : k = pU.length - 1
        · subst hkE
          have hEqC := isSimplePath_end_getElem hpU.1 (by omega)
          exact Finset.disjoint_left.mp hDisjCompCyc (hEqC ▸ hCutMem) hwCyc
        · exact Finset.disjoint_left.mp hDisjInnerCyc (hpU.2.2.2 k (by omega) (by omega)) hwCyc
    have hLongPath : IsSimplePathBetween G u w longP := by
      refine ⟨⟨by simp [longP], hLongNodup, fun idx hIdx => ?_⟩,
        by rw [List.head?_append_of_ne_nil _ hpU.1.1.1]; exact hpU.1.2.1,
        by simp [longP]⟩
      rw [hLongLen] at hIdx
      by_cases hInP : idx + 1 < pU.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hInP]
        exact hpU.1.1.2.2 idx hInP
      · have hA : longP[idx]'(by omega) = cutV := by
          rw [List.getElem_append_left (by omega)]
          have hEq : pU[idx]'(by omega) = pU[pU.length - 1]'(by omega) := by congr 1; omega
          rw [hEq]; exact isSimplePath_end_getElem hpU.1 (by omega)
        have hB : longP[idx + 1]'(by omega) = w := by
          rw [List.getElem_append_right (by omega)]
          have hZ : idx + 1 - pU.length = 0 := by omega
          simp [hZ]
        rw [hA, hB]; exact hAdjCutW
    have hThroughUW : IsThroughPath G comp u w longP := by
      refine ⟨hLongPath, Ne.symm hwNeU, by omega, fun idx hLo hHi => ?_⟩
      rw [hLongLen] at hHi
      rw [List.getElem_append_left (by omega)]
      by_cases hAtEnd : idx = pU.length - 1
      · subst hAtEnd
        have hEqC := isSimplePath_end_getElem hpU.1 (by omega)
        exact hEqC ▸ hCutMem
      · exact hInnerSubComp (hpU.2.2.2 idx hLo (by omega))
    let pairUW : Finset V := {u, w}
    have hPairSub : pairUW ⊆ openNeighborhood G comp cyc.toFinset := by
      intro v hv; simp only [pairUW, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hEqU | hEqW
      · rw [hEqU]
        obtain ⟨huC, a, haI, hAdjA⟩ := mem_openNeighborhood.mp huInNbrB
        exact mem_openNeighborhood.mpr ⟨huC, a, hInnerSubComp haI, hAdjA⟩
      · rw [hEqW]; exact hwOpen
    have hPairCyc : pairUW ⊆ cyc.toFinset := Finset.Subset.trans hPairSub openNeighborhood_subset
    have hPairCard : pairUW.card = 2 := Finset.card_pair (Ne.symm hwNeU)
    let idxs := sortedCycleIndices cyc pairUW
    have hIdxsLen : idxs.length = 2 := by
      rw [sortedCycleIndices_length hAnc.1.2.1 hPairCyc, hPairCard]
    have hIdxsLen' : (sortedCycleIndices cyc pairUW).length = 2 := hIdxsLen
    have hPosLen : 0 < idxs.length := by omega
    have hLtVal : (idxs[0]'hPosLen).val < (idxs[1]'(by omega)).val :=
      sortedCycleIndices_getElem_lt hPosLen (by omega : 1 < (sortedCycleIndices cyc pairUW).length) (by omega)
    have hLinGe : longP.length - 1 ≤ (idxs[1]'(by omega)).val - (idxs[0]'hPosLen).val := by
      have hMemInit : cyc[(idxs[0]'hPosLen).val]'(idxs[0]'hPosLen).isLt ∈ pairUW :=
        sortedCycleIndices_mem.mp (List.getElem_mem hPosLen)
      have hMemSucc : cyc[(idxs[1]'(by omega)).val]'(idxs[1]'(by omega)).isLt ∈ pairUW :=
        sortedCycleIndices_mem.mp (List.getElem_mem (by omega))
      have hNeInitSucc : cyc[(idxs[0]'hPosLen).val]'(idxs[0]'hPosLen).isLt ≠
          cyc[(idxs[1]'(by omega)).val]'(idxs[1]'(by omega)).isLt := fun hEq => by
        have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hEq; omega
      simp only [pairUW, Finset.mem_insert, Finset.mem_singleton] at hMemInit hMemSucc
      rcases hMemInit with hInitU | hInitW <;> rcases hMemSucc with hOtherU | hOtherW
      · exact absurd (hInitU.trans hOtherU.symm) hNeInitSucc
      · rw [← hInitU, ← hOtherW] at hThroughUW
        exact linear_dist_ge_through_of_longest_anchored hAnc hMax hDisjCompCyc hLtVal hThroughUW
      · have hRev := isThroughPath_reverse hThroughUW
        rw [← hInitW, ← hOtherU] at hRev
        have hLB := linear_dist_ge_through_of_longest_anchored hAnc hMax hDisjCompCyc hLtVal hRev
        rw [List.length_reverse] at hLB; exact hLB
      · exact absurd (hInitW.trans hOtherW.symm) hNeInitSucc
    have hWrapB := wrap_segment_bound_of_longest_anchored hAnc hMax hComp.2.1 hDisjCompCyc
      hPairSub (by omega) (Finset.empty_subset _) (Finset.disjoint_empty_right _)
    have hWrapGe : 3 ≤ cycleDist cyc.length (idxs[1]'(by omega)).val (idxs[0]'hPosLen).val +
        (({x, y} : Finset V) ∩ pairUW).card := by
      dsimp only at hWrapB
      have hEmpC : ((Finset.univ : Finset (Fin cyc.length)).filter (fun pos : Fin cyc.length =>
          cyc[pos.val]'pos.isLt ∈ (∅ : Finset V) ∧
          inOpenCycleArc cyc.length (idxs[idxs.length - 1]'(Nat.sub_lt hPosLen Nat.zero_lt_one)).val
            (idxs[0]'hPosLen).val pos.val)).card = 0 := by simp
      have hEmpI : (((Finset.univ : Finset (Fin cyc.length)).filter (fun pos : Fin cyc.length =>
          cyc[pos.val]'pos.isLt ∈ (∅ : Finset V) ∧
          inOpenCycleArc cyc.length (idxs[idxs.length - 1]'(Nat.sub_lt hPosLen Nat.zero_lt_one)).val
            (idxs[0]'hPosLen).val pos.val)).image (fun pos : Fin cyc.length => cyc[pos.val]'pos.isLt)) = ∅ := by simp
      rw [hEmpC, hEmpI, Finset.inter_empty, Finset.card_empty] at hWrapB
      have hIdxEq : (idxs[idxs.length - 1]'(Nat.sub_lt hPosLen Nat.zero_lt_one)).val =
          (idxs[1]'(by omega)).val := by congr 2; omega
      rw [hIdxEq] at hWrapB
      omega
    have hCycSplit : ((idxs[1]'(by omega)).val - (idxs[0]'hPosLen).val) +
        cycleDist cyc.length (idxs[1]'(by omega)).val (idxs[0]'hPosLen).val = cyc.length := by
      unfold cycleDist
      have hNotLe : ¬ (idxs[1]'(by omega)).val ≤ (idxs[0]'hPosLen).val := by omega
      have := (idxs[1]'(by omega)).isLt
      simp [hNotLe]; omega
    have hEtaLe : (({x, y} : Finset V) ∩ pairUW).card ≤ thetaAll + 1 := by
      have hSub : ({x, y} : Finset V) ∩ pairUW ⊆ insert w (({x, y, z} : Finset V) ∩ nbrB) := by
        intro v hv
        rw [Finset.mem_inter] at hv
        simp only [pairUW, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv.2 with hEqU | hEqW
        · rw [hEqU]
          refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨?_, huInNbrB⟩)
          have hInXY : u = x ∨ u = y := hEqU ▸ hv.1
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        · rw [hEqW]; exact Finset.mem_insert_self _ _
      exact le_trans (Finset.card_le_card hSub) (Finset.card_insert_le _ _)
    have hNbrCardEq : (openNeighborhood G blkInner cyc.toFinset).card = 1 := by
      change nbrB.card = 1; rw [hNbrBEq, Finset.card_singleton]
    rw [hNbrCardEq] at hLenU
    dsimp only [thetaAll, nbrB] at hEtaLe
    omega

/-- Pure `ℕ` arithmetic closing Branch C (`Case 3, h ≥ 2`) of `thm:24`. -/
private lemma avg_deg_path_unique_multi_arith {h c lenP t s sDiff thAnc ph : ℕ}
    (hh : 2 ≤ h) (hc : 4 ≤ c) (ht : 2 ≤ t)
    (hSD : sDiff + thAnc = t) (hPW : ph ≤ s)
    (hPB : (h - 1) * (c - 1) < (h - 1) * lenP + sDiff * (h - 1) + (t - 2) * (h - 1) + s)
    (hSB : 3 * (t - 2) + lenP + 3 + 2 * s ≤ c + thAnc + ph) : False := by
  have hMul := Nat.mul_le_mul_left (h - 1) hSB
  have hcPos : 1 ≤ c := by omega
  have hCompGeUnit : 1 ≤ h := by omega
  have hh' : 2 ≤ h := hh
  have ht' : 2 ≤ t := ht
  zify [hcPos, ht, hCompGeUnit] at hPB hMul hSD hPW hh' ht'
  nlinarith

/-- Key contraction inequality for Branch C (`Case 3, h ≥ 2`): contracting the unique component
`comp = Finset.univ \ cyc.toFinset` onto `z ∈ comp` yields
`(comp.card - 1) * (cyc.length - 1) + ν < ∑_{v ∈ comp.erase z} G.degree v + e(comp, C \ {x, y})`. -/
private lemma unique_comp_contraction_key_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y z : V} (hBi : IsVertexConnected G 2)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hAdjXY : G.Adj x y)
    {cyc : List V} (hAnc : IsAnchoredCycle G x y cyc)
    (hMax : ∀ other : List V, IsAnchoredCycle G x y other → other.length ≤ cyc.length)
    (hCycGe : 4 ≤ cyc.length)
    (hLt : (Fintype.card V - 3) * (cyc.length - 1) <
      ∑ v ∈ (Finset.univ : Finset V) \ {x, y, z}, G.degree v)
    {comp : Finset V} (hCompEq : comp = Finset.univ \ cyc.toFinset)
    (hCompConn : IsConnectedSubgraph G comp) (hzComp : z ∈ comp) (hCompGe : 2 ≤ comp.card)
    (hIHBJ : ∀ {W : Type u} [Fintype W] [DecidableEq W] (Gsub : SimpleGraph W) [DecidableRel Gsub.Adj],
      Fintype.card W < Fintype.card V → 4 ≤ Fintype.card W → IsVertexConnected Gsub 2 →
      ∀ a b c : W, a ≠ b → a ≠ c → b ≠ c →
        ∃ path : List W, IsSimplePathBetween Gsub a b path ∧
          ∑ v ∈ ((Finset.univ : Finset W) \ {a, b, c}), Gsub.degree v ≤
            (Fintype.card W - 3) * (path.length - 1)) :
    (comp.card - 1) * (cyc.length - 1) + (openNeighborhood G comp cyc.toFinset \ {x, y}).card <
      (∑ v ∈ comp.erase z, G.degree v) + edgesBetween G comp (cyc.toFinset \ {x, y}) := by
  classical
  have hDiffEq : Finset.univ \ comp = cyc.toFinset := by
    rw [hCompEq]; ext v; simp
  have hDisjCompCyc : Disjoint comp cyc.toFinset := by
    rw [hCompEq]; exact Finset.sdiff_disjoint
  have hxCyc : x ∈ cyc.toFinset := List.mem_toFinset.mpr (List.mem_of_head? hAnc.2.1)
  have hyCyc : y ∈ cyc.toFinset := List.mem_toFinset.mpr (List.mem_of_getLast? hAnc.2.2)
  have hxNotComp : x ∉ comp := Finset.disjoint_right.mp hDisjCompCyc hxCyc
  have hyNotComp : y ∉ comp := Finset.disjoint_right.mp hDisjCompCyc hyCyc
  have hCycConn : IsConnectedSubgraph G (Finset.univ \ comp) := by
    rw [hDiffEq]
    have hPos : 0 < cyc.length := by omega
    refine ⟨⟨cyc[0]'hPos, List.mem_toFinset.mpr (List.getElem_mem hPos)⟩, fun u hu v hv => ?_⟩
    obtain ⟨pU, hpU, hEqU⟩ := List.getElem_of_mem (List.mem_toFinset.mp hu)
    obtain ⟨pV, hpV, hEqV⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
    have hArc := isSimplePathBetween_cycleArc hAnc.1 hpU hpV
    rw [hEqU, hEqV] at hArc
    exact ⟨cycleArc cyc pU pV, ⟨hArc.1, fun w hw => List.mem_toFinset.mpr (cycleArc_mem hw)⟩,
      hArc.2.1, hArc.2.2⟩
  let Vc := insert z (Finset.univ \ comp)
  let Gc := contractSubGraph G comp z
  have hCL : cyc.toFinset.card = cyc.length := List.toFinset_card_of_nodup hAnc.1.2.1
  have hCompCard : comp.card + cyc.length = Fintype.card V := by
    rw [← hCL, hCompEq]
    have hS := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) cyc.toFinset
    simp only [Finset.univ_inter, Finset.card_univ] at hS
    exact hS
  have hVcCard : Fintype.card {v : V // v ∈ Vc} = cyc.length + 1 := by
    rw [Fintype.card_coe, Finset.card_insert_of_notMem (by simp [hzComp]), hDiffEq, hCL]
  have hVcLt : Fintype.card {v : V // v ∈ Vc} < Fintype.card V := by omega
  have hVcGe : 4 ≤ Fintype.card {v : V // v ∈ Vc} := by omega
  have hGcBi : IsVertexConnected Gc 2 :=
    isVertexConnected_contractSubGraph hBi hzComp (by rw [hDiffEq, hCL]; omega) hCycConn
  let xN : {v : V // v ∈ Vc} := ⟨x, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxNotComp⟩)⟩
  let yN : {v : V // v ∈ Vc} := ⟨y, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyNotComp⟩)⟩
  let zN : {v : V // v ∈ Vc} := ⟨z, Finset.mem_insert_self _ _⟩
  obtain ⟨pC, hpC, hSumCLe⟩ := hIHBJ Gc hVcLt hVcGe hGcBi xN yN zN
    (fun h => hxy (congrArg Subtype.val h))
    (fun h => hxz (congrArg Subtype.val h))
    (fun h => hyz (congrArg Subtype.val h))
  have hpCGe : 3 ≤ pC.length := by
    have hMinD : ∀ w ∈ (Finset.univ : Finset {v : V // v ∈ Vc}) \ {xN, yN, zN}, 2 ≤ Gc.degree w :=
      fun w _ => min_deg_ge_of_isVertexConnected hGcBi w
    have hCardSub : ((Finset.univ : Finset {v : V // v ∈ Vc}) \ {xN, yN, zN}).card =
        Fintype.card {v : V // v ∈ Vc} - 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have hTri : ({xN, yN, zN} : Finset {v : V // v ∈ Vc}).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [xN, yN, zN, hxy, hxz]),
          Finset.card_pair (fun h => hyz (congrArg Subtype.val h))]
      rw [hTri]
    have hAtLeastPair : (Fintype.card {v : V // v ∈ Vc} - 3) * 2 ≤
        ∑ w ∈ (Finset.univ : Finset {v : V // v ∈ Vc}) \ {xN, yN, zN}, Gc.degree w := by
      calc
        (Fintype.card {v : V // v ∈ Vc} - 3) * 2
            = ∑ _w ∈ (Finset.univ : Finset {v : V // v ∈ Vc}) \ {xN, yN, zN}, 2 := by
              rw [Finset.sum_const, smul_eq_mul, hCardSub]
        _ ≤ _ := Finset.sum_le_sum hMinD
    have := Nat.le_of_mul_le_mul_left (le_trans hAtLeastPair hSumCLe) (by omega)
    omega
  have hpCLenLe : pC.length ≤ cyc.length := by
    have hAdjC : Gc.Adj yN xN :=
      ⟨fun h => hxy (congrArg Subtype.val h).symm, Or.inl ⟨hyz, hxz, SimpleGraph.Adj.symm hAdjXY⟩⟩
    have hAncC : IsAnchoredCycle Gc xN yN pC :=
      ⟨isSimpleCycle_of_path_adj hpC hpCGe hAdjC, hpC.2.1, hpC.2.2⟩
    obtain ⟨lifted, hLiftedAnc, hLiftGe⟩ :=
      lift_anchoredCycle_of_contractSubGraph hCompConn hzComp hxNotComp hyNotComp hAncC
    exact le_trans hLiftGe (hMax lifted hLiftedAnc)
  -- Exact degree-sum identity: `S_c + ∑_{v ∈ comp.erase z} deg(v) + e(comp, C \ {x, y}) = S_deg + ν`
  let cycRem := cyc.toFinset \ {x, y}
  have hGcSumEq : ∑ w ∈ (Finset.univ : Finset {v : V // v ∈ Vc}) \ {xN, yN, zN}, Gc.degree w =
      ∑ v ∈ cycRem, (degIn G cyc.toFinset v + if 0 < degIn G comp v then 1 else 0) := by
    refine Finset.sum_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
      have hwNeZ : w.val ≠ z := fun h => hw.2 (Or.inr (Or.inr (Subtype.ext h)))
      have hwCyc : w.val ∈ cyc.toFinset := by
        rcases Finset.mem_insert.mp w.property with hEq | hD
        · exact absurd hEq hwNeZ
        · rwa [hDiffEq] at hD
      refine Finset.mem_sdiff.mpr ⟨hwCyc, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (hX | hY) <;> apply hw.2
      · exact Or.inl (Subtype.ext hX)
      · exact Or.inr (Or.inl (Subtype.ext hY))
    · intro _ _ _ _ hEq; exact Subtype.ext hEq
    · intro v hv
      rw [Finset.mem_sdiff] at hv
      have hvNotComp : v ∉ comp := Finset.disjoint_right.mp hDisjCompCyc hv.1
      have hvNeZ : v ≠ z := fun h => hvNotComp (h ▸ hzComp)
      refine ⟨⟨v, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvNotComp⟩)⟩, ?_, rfl⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (hX | hY | hZ)
      · have hEq : v = x := congrArg Subtype.val hX
        exact hv.2 (hEq ▸ Finset.mem_insert_self _ _)
      · have hEq : v = y := congrArg Subtype.val hY
        exact hv.2 (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact hvNeZ (congrArg Subtype.val hZ)
    · intro w hw
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
      have hwNeZ : w.val ≠ z := fun h => hw.2 (Or.inr (Or.inr (Subtype.ext h)))
      have hwNotComp : w.val ∉ comp := by
        rcases Finset.mem_insert.mp w.property with hEq | hD
        · exact absurd hEq hwNeZ
        · exact (Finset.mem_sdiff.mp hD).2
      have hDeg : Gc.degree w = degIn G (Finset.univ \ comp) w.val + (if 0 < degIn G comp w.val then 1 else 0) :=
        degree_contractSubGraph_of_notMem G hzComp hwNotComp
      rw [hDeg, hDiffEq]
  have hIndSum : ∑ v ∈ cycRem, (if 0 < degIn G comp v then 1 else 0) =
      (openNeighborhood G comp cyc.toFinset \ {x, y}).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext v
    simp only [cycRem, Finset.mem_filter, Finset.mem_sdiff, mem_openNeighborhood]
    constructor
    · rintro ⟨⟨hvC, hvNotXY⟩, hPos⟩
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hPos
      rw [mem_neighborsIn] at hw
      exact ⟨⟨hvC, w, hw.1, SimpleGraph.Adj.symm hw.2⟩, hvNotXY⟩
    · rintro ⟨⟨hvC, w, hwComp, hAdj⟩, hvNotXY⟩
      exact ⟨⟨hvC, hvNotXY⟩, Finset.card_pos.mpr ⟨w, mem_neighborsIn.mpr ⟨hwComp, SimpleGraph.Adj.symm hAdj⟩⟩⟩
  have hDegSplitCyc : ∀ v : V, degIn G cyc.toFinset v + degIn G comp v = G.degree v := by
    intro v
    rw [← G.card_neighborFinset_eq_degree]
    unfold degIn
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext w
      simp only [Finset.mem_union, mem_neighborsIn, SimpleGraph.mem_neighborFinset, hCompEq,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]
      intro w hwA hwB
      exact Finset.disjoint_right.mp hDisjCompCyc (mem_neighborsIn.mp hwA).1 (mem_neighborsIn.mp hwB).1
  have hPartAll : (Finset.univ : Finset V) \ {x, y, z} = cycRem ∪ comp.erase z := by
    ext v
    simp only [cycRem, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, hCompEq]
    constructor
    · intro hNot
      by_cases hvC : v ∈ cyc.toFinset
      · exact Or.inl ⟨hvC, by tauto⟩
      · exact Or.inr ⟨by tauto, hvC⟩
    · rintro (⟨_, hNotXY⟩ | ⟨hvNeZ, hvNotC⟩)
      · rintro (rfl | rfl | rfl)
        · exact hNotXY (Or.inl rfl)
        · exact hNotXY (Or.inr rfl)
        · exact (Finset.mem_sdiff.mp (hCompEq ▸ hzComp)).2 ‹_›
      · rintro (rfl | rfl | rfl)
        · exact hvNotC hxCyc
        · exact hvNotC hyCyc
        · exact hvNeZ rfl
  have hDisjAll : Disjoint cycRem (comp.erase z) :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hDisjCompCyc.symm)
  have hDegId :
      (∑ w ∈ (Finset.univ : Finset {v : V // v ∈ Vc}) \ {xN, yN, zN}, Gc.degree w) +
        (∑ v ∈ comp.erase z, G.degree v) + edgesBetween G comp cycRem =
      (∑ v ∈ (Finset.univ : Finset V) \ {x, y, z}, G.degree v) +
        (openNeighborhood G comp cyc.toFinset \ {x, y}).card := by
    rw [hGcSumEq, Finset.sum_add_distrib, hIndSum, hPartAll, Finset.sum_union hDisjAll]
    rw [edgesBetween_comm]
    unfold edgesBetween
    have hAdd : (∑ v ∈ cycRem, degIn G cyc.toFinset v) + (∑ v ∈ cycRem, degIn G comp v) =
        ∑ v ∈ cycRem, G.degree v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => hDegSplitCyc v
    omega
  have hGcBound : ∑ w ∈ (Finset.univ : Finset {v : V // v ∈ Vc}) \ {xN, yN, zN}, Gc.degree w ≤
      (cyc.length - 2) * (cyc.length - 1) := by
    calc
      _ ≤ (Fintype.card {v : V // v ∈ Vc} - 3) * (pC.length - 1) := hSumCLe
      _ ≤ (Fintype.card {v : V // v ∈ Vc} - 3) * (cyc.length - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = (cyc.length - 2) * (cyc.length - 1) := by rw [hVcCard]; rfl
  have hMulSplit : (Fintype.card V - 3) * (cyc.length - 1) =
      (cyc.length - 2) * (cyc.length - 1) + (comp.card - 1) * (cyc.length - 1) := by
    rw [← Nat.add_mul]; congr 1; omega
  dsimp only [cycRem] at hDegId
  omega

/-- Branch C (`Case 3, h ≥ 2` of `thm:24`): the unique component `comp = univ \ cyc` contains `z`,
has `2 ≤ comp.card`, and is an edge or `2`-connected. -/
lemma avg_deg_path_branch_unique_exc_multi {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y z : V} (hBi : IsVertexConnected G 2)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hAdjXY : G.Adj x y)
    {cyc : List V} (hAnc : IsAnchoredCycle G x y cyc)
    (hMax : ∀ other : List V, IsAnchoredCycle G x y other → other.length ≤ cyc.length)
    (hCycGe : 4 ≤ cyc.length)
    (hLt : (Fintype.card V - 3) * (cyc.length - 1) <
      ∑ v ∈ (Finset.univ : Finset V) \ {x, y, z}, G.degree v)
    {comp : Finset V} (hComp : IsComponentOf G (Finset.univ \ cyc.toFinset) comp)
    (hCompEq : comp = Finset.univ \ cyc.toFinset) (hzComp : z ∈ comp)
    (hPairOrBi : comp.card = 2 ∨ IsVertexConnectedSubgraph G comp 2)
    (hIHBJ : ∀ {W : Type u} [Fintype W] [DecidableEq W] (Gsub : SimpleGraph W) [DecidableRel Gsub.Adj],
      Fintype.card W < Fintype.card V → 4 ≤ Fintype.card W → IsVertexConnected Gsub 2 →
      ∀ a b c : W, a ≠ b → a ≠ c → b ≠ c →
        ∃ path : List W, IsSimplePathBetween Gsub a b path ∧
          ∑ v ∈ ((Finset.univ : Finset W) \ {a, b, c}), Gsub.degree v ≤
            (Fintype.card W - 3) * (path.length - 1)) : False := by
  classical
  have hCompGe : 2 ≤ comp.card := by
    rcases hPairOrBi with hPairComp | hBiC
    · omega
    · have := hBiC.1; omega
  have hDisjCompCyc : Disjoint comp cyc.toFinset := by
    rw [hCompEq]; exact Finset.sdiff_disjoint
  have hKeyLt := unique_comp_contraction_key_lt hBi hxy hxz hyz hAdjXY hAnc hMax hCycGe hLt
    hCompEq hComp.2.1 hzComp hCompGe hIHBJ
  obtain ⟨strongSet, hStrong, hStrongGe, hStrongMax⟩ :=
    exists_max_strongAttachment_of_biconnected_comp hBi hAnc.1 hComp hCompGe
  let weakSet := openNeighborhood G comp cyc.toFinset \ strongSet
  let idxs := sortedCycleIndices cyc strongSet
  have hStrongCyc : strongSet ⊆ cyc.toFinset :=
    Finset.Subset.trans hStrong.1 openNeighborhood_subset
  have hIdxsLen : idxs.length = strongSet.card :=
    sortedCycleIndices_length hAnc.1.2.1 hStrongCyc
  have hIdxsLen' : (sortedCycleIndices cyc strongSet).length = strongSet.card := hIdxsLen
  have hPosLen : 0 < idxs.length := by omega
  let uA := cyc[(idxs[0]'hPosLen).val]'(idxs[0]'hPosLen).isLt
  let uB := cyc[(idxs[1]'(by omega)).val]'(idxs[1]'(by omega)).isLt
  have hStrongAB : IsStronglyAttached G comp uA uB := by
    have hPair := hStrong.2.2 ⟨0, hPosLen⟩
    have hMod : (0 + 1) % idxs.length = 1 := Nat.mod_eq_of_lt (by omega)
    simpa only [uA, uB, idxs, hMod] using hPair
  have huANeB : uA ≠ uB := hStrongAB.1
  have huAMem : uA ∈ strongSet := sortedCycleIndices_mem.mp (List.getElem_mem hPosLen)
  have huBMem : uB ∈ strongSet := sortedCycleIndices_mem.mp (List.getElem_mem (by omega))
  have huANotComp : uA ∉ comp := Finset.disjoint_right.mp hDisjCompCyc (hStrongCyc huAMem)
  have huBNotComp : uB ∉ comp := Finset.disjoint_right.mp hDisjCompCyc (hStrongCyc huBMem)
  -- Build `Gbridge = auxBridgeGraph G comp uA uB`, apply `hIHBJ` with exception `z ∈ comp`!
  let Gbridge := auxBridgeGraph G comp uA uB
  have hNoCut : comp.card = 1 ∨ ∀ w ∈ comp, IsConnectedSubgraph G (comp.erase w) := by
    right; intro w hw
    rcases hPairOrBi with hPairComp | hBiC
    · have hCardUnit : (comp.erase w).card = 1 := by rw [Finset.card_erase_of_mem hw]; omega
      obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp hCardUnit
      rw [haEq]
      exact ⟨⟨a, Finset.mem_singleton_self a⟩, fun p hp q hq => by
        rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hq]
        exact ⟨[a], ⟨isSimplePath_singleton G a, fun _ hz => by simp [List.mem_singleton.mp hz]⟩, rfl, rfl⟩⟩
    · simpa [Finset.sdiff_singleton_eq_erase] using hBiC.2 {w} (by simp)
  have hBridgeBi : IsVertexConnected Gbridge 2 :=
    isVertexConnected_auxBridgeGraph huANeB huANotComp huBNotComp hComp.2.1 hNoCut
      (Or.inr hStrongAB) (fun _ => hStrongAB)
  have hBridgeCard : Fintype.card {v : V // v ∈ insert uA (insert uB comp)} = comp.card + 2 := by
    rw [Fintype.card_coe, Finset.card_insert_of_notMem (by simp [huANeB, huANotComp]),
      Finset.card_insert_of_notMem huBNotComp]
  have hBridgeLt : Fintype.card {v : V // v ∈ insert uA (insert uB comp)} < Fintype.card V := by
    have hDisjSub := Finset.card_union_of_disjoint hDisjCompCyc
    have hUnionLe : (comp ∪ cyc.toFinset).card ≤ Fintype.card V := Finset.card_le_univ _
    have hCL : cyc.toFinset.card = cyc.length := List.toFinset_card_of_nodup hAnc.1.2.1
    omega
  let uAN : {v : V // v ∈ insert uA (insert uB comp)} := ⟨uA, Finset.mem_insert_self _ _⟩
  let uBN : {v : V // v ∈ insert uA (insert uB comp)} :=
    ⟨uB, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  let zN : {v : V // v ∈ insert uA (insert uB comp)} :=
    ⟨z, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzComp)⟩
  have huANeZ : uA ≠ z := fun h => huANotComp (h ▸ hzComp)
  have huBNeZ : uB ≠ z := fun h => huBNotComp (h ▸ hzComp)
  obtain ⟨bPath, hbPath, hbSumLe⟩ := hIHBJ Gbridge hBridgeLt (by omega) hBridgeBi uAN uBN zN
    (fun h => huANeB (congrArg Subtype.val h))
    (fun h => huANeZ (congrArg Subtype.val h))
    (fun h => huBNeZ (congrArg Subtype.val h))
  have hbLenGe : 3 ≤ bPath.length := by
    have hMinD : ∀ w ∈ (Finset.univ : Finset {v : V // v ∈ insert uA (insert uB comp)}) \ {uAN, uBN, zN},
        2 ≤ Gbridge.degree w := fun w _ => min_deg_ge_of_isVertexConnected hBridgeBi w
    have hCardIn : ((Finset.univ : Finset {v : V // v ∈ insert uA (insert uB comp)}) \ {uAN, uBN, zN}).card =
        comp.card - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hBridgeCard]
      have hTri : ({uAN, uBN, zN} : Finset {v : V // v ∈ insert uA (insert uB comp)}).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [uAN, uBN, zN, huANeB, huANeZ]),
          Finset.card_pair (fun h => huBNeZ (congrArg Subtype.val h))]
      rw [hTri]; omega
    have hAtLeastPair : (comp.card - 1) * 2 ≤
        ∑ w ∈ (Finset.univ : Finset {v : V // v ∈ insert uA (insert uB comp)}) \ {uAN, uBN, zN}, Gbridge.degree w := by
      calc
        (comp.card - 1) * 2 = ∑ _w ∈ (Finset.univ : Finset {v : V // v ∈ insert uA (insert uB comp)}) \ {uAN, uBN, zN}, 2 := by
          rw [Finset.sum_const, smul_eq_mul, hCardIn]
        _ ≤ _ := Finset.sum_le_sum hMinD
    have hSubEq : Fintype.card {v : V // v ∈ insert uA (insert uB comp)} - 3 = comp.card - 1 := by omega
    rw [hSubEq] at hbSumLe
    have := Nat.le_of_mul_le_mul_left (le_trans hAtLeastPair hbSumLe) (by omega)
    omega
  have hThrough := through_path_of_auxBridgeGraph huANeB hbPath hbLenGe
  -- Exact inner degree sum in `Gbridge`: `S_bridge + e(comp.erase z, C \ {uA, uB}) = ∑_{v ∈ comp.erase z} deg(v)`
  have hBridgeSumId :
      (∑ w ∈ (Finset.univ : Finset {v : V // v ∈ insert uA (insert uB comp)}) \ {uAN, uBN, zN},
        Gbridge.degree w) + edgesBetween G (comp.erase z) (cyc.toFinset \ {uA, uB}) =
      ∑ v ∈ comp.erase z, G.degree v := by
    have hLHS : ∑ w ∈ (Finset.univ : Finset {v : V // v ∈ insert uA (insert uB comp)}) \ {uAN, uBN, zN},
        Gbridge.degree w = ∑ v ∈ comp.erase z, degIn G (insert uA (insert uB comp)) v := by
      refine Finset.sum_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
        have hwNeZ : w.val ≠ z := fun h => hw.2 (Or.inr (Or.inr (Subtype.ext h)))
        refine Finset.mem_erase.mpr ⟨hwNeZ, ?_⟩
        rcases Finset.mem_insert.mp w.property with hA | hR
        · exact absurd (Subtype.ext hA) (fun h => hw.2 (Or.inl h))
        · rcases Finset.mem_insert.mp hR with hB | hInC
          · exact absurd (Subtype.ext hB) (fun h => hw.2 (Or.inr (Or.inl h)))
          · exact hInC
      · intro _ _ _ _ hEq; exact Subtype.ext hEq
      · intro v hv
        rw [Finset.mem_erase] at hv
        refine ⟨⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv.2)⟩, ?_, rfl⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (hA | hB | hZ)
        · have hEq : v = uA := congrArg Subtype.val hA; exact huANotComp (hEq ▸ hv.2)
        · have hEq : v = uB := congrArg Subtype.val hB; exact huBNotComp (hEq ▸ hv.2)
        · exact hv.1 (congrArg Subtype.val hZ)
      · intro w hw
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
        have hwComp : w.val ∈ comp := by
          rcases Finset.mem_insert.mp w.property with hA | hR
          · exact absurd (Subtype.ext hA) (fun h => hw.2 (Or.inl h))
          · rcases Finset.mem_insert.mp hR with hB | hInC
            · exact absurd (Subtype.ext hB) (fun h => hw.2 (Or.inr (Or.inl h)))
            · exact hInC
        exact degree_auxBridgeGraph_inner G huANotComp huBNotComp hwComp
    rw [hLHS]
    unfold edgesBetween
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← G.card_neighborFinset_eq_degree]
    unfold degIn
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext w
      simp only [Finset.mem_union, mem_neighborsIn, SimpleGraph.mem_neighborFinset,
        Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro (⟨_, hAdj⟩ | ⟨_, hAdj⟩) <;> exact hAdj
      · intro hAdj
        by_cases hwC : w ∈ comp
        · exact Or.inl ⟨Or.inr (Or.inr hwC), hAdj⟩
        · have hwCyc : w ∈ cyc.toFinset := by
            rw [hCompEq] at hwC; simp at hwC; exact List.mem_toFinset.mpr hwC
          by_cases hwA : w = uA
          · exact Or.inl ⟨Or.inl hwA, hAdj⟩
          · by_cases hwB : w = uB
            · exact Or.inl ⟨Or.inr (Or.inl hwB), hAdj⟩
            · exact Or.inr ⟨⟨hwCyc, by tauto⟩, hAdj⟩
    · rw [Finset.disjoint_left]
      intro w hwA hwB
      have hA := (mem_neighborsIn.mp hwA).1
      have hB := (mem_neighborsIn.mp hwB).1
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases Finset.mem_insert.mp hA with rfl | hR
      · exact hB.2 (Or.inl rfl)
      · rcases Finset.mem_insert.mp hR with rfl | hInC
        · exact hB.2 (Or.inr rfl)
        · exact Finset.disjoint_left.mp hDisjCompCyc hInC hB.1
  -- Two clean edge bounds replacing TeX `eq:24-case3-combined-edgecount`:
  -- (i) `e(comp, C \ {x, y}) ≤ ν + (strongSet \ {x, y}).card * (comp.card - 1)`
  have hBoundXY : edgesBetween G comp (cyc.toFinset \ {x, y}) ≤
      (openNeighborhood G comp cyc.toFinset \ {x, y}).card +
      (strongSet \ {x, y}).card * (comp.card - 1) := by
    rw [edgesBetween_comm]
    unfold edgesBetween
    have hSub : openNeighborhood G comp cyc.toFinset \ {x, y} ⊆ cyc.toFinset \ {x, y} :=
      Finset.sdiff_subset_sdiff openNeighborhood_subset (Finset.Subset.refl _)
    have hEqSum : ∑ w ∈ cyc.toFinset \ {x, y}, degIn G comp w =
        ∑ w ∈ openNeighborhood G comp cyc.toFinset \ {x, y}, degIn G comp w := by
      symm
      refine Finset.sum_subset hSub fun w hwC hwNot => ?_
      rw [Finset.mem_sdiff] at hwC
      unfold degIn; rw [Finset.card_eq_zero]; ext a
      simp only [mem_neighborsIn, Finset.notMem_empty, iff_false, not_and]
      intro haComp hAdj
      exact hwNot (Finset.mem_sdiff.mpr ⟨mem_openNeighborhood.mpr ⟨hwC.1, a, haComp, SimpleGraph.Adj.symm hAdj⟩, hwC.2⟩)
    rw [hEqSum]
    have hPart : openNeighborhood G comp cyc.toFinset \ {x, y} =
        (strongSet \ {x, y}) ∪ (weakSet \ {x, y}) := by
      ext w; simp only [weakSet, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hwO, hwN⟩
        by_cases hwS : w ∈ strongSet
        · exact Or.inl ⟨hwS, hwN⟩
        · exact Or.inr ⟨⟨hwO, hwS⟩, hwN⟩
      · rintro (⟨hwS, hwN⟩ | ⟨⟨hwO, _⟩, hwN⟩)
        · exact ⟨hStrong.1 hwS, hwN⟩
        · exact ⟨hwO, hwN⟩
    have hDisjSW : Disjoint (strongSet \ {x, y}) (weakSet \ {x, y}) :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.disjoint_sdiff)
    rw [hPart, Finset.sum_union hDisjSW, Finset.card_union_of_disjoint hDisjSW]
    have hSumStrong : ∑ w ∈ strongSet \ {x, y}, degIn G comp w ≤
        (strongSet \ {x, y}).card + (strongSet \ {x, y}).card * (comp.card - 1) := by
      calc
        ∑ w ∈ strongSet \ {x, y}, degIn G comp w
            ≤ ∑ _w ∈ strongSet \ {x, y}, comp.card :=
              Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)
        _ = (strongSet \ {x, y}).card * comp.card := by rw [Finset.sum_const, smul_eq_mul]
        _ = (strongSet \ {x, y}).card + (strongSet \ {x, y}).card * (comp.card - 1) := by
          have : comp.card = 1 + (comp.card - 1) := by omega
          conv_lhs => rw [this]
          rw [Nat.mul_add, mul_one]
    have hSumWeak : ∑ w ∈ weakSet \ {x, y}, degIn G comp w = (weakSet \ {x, y}).card := by
      calc
        ∑ w ∈ weakSet \ {x, y}, degIn G comp w
            = ∑ _w ∈ weakSet \ {x, y}, 1 := Finset.sum_congr rfl fun w hw =>
              weak_attachment_deg_eq_unit hAnc.1.2.1 hStrong hStrongMax (Finset.mem_sdiff.mp hw).1
        _ = (weakSet \ {x, y}).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    omega
  -- (ii) `e(comp.erase z, C \ {uA, uB}) ≤ (strongSet.card - 2) * (comp.card - 1) + weakSet.card`
  have hBoundAB : edgesBetween G (comp.erase z) (cyc.toFinset \ {uA, uB}) ≤
      (strongSet.card - 2) * (comp.card - 1) + weakSet.card := by
    rw [edgesBetween_comm]
    unfold edgesBetween
    have hSub : (cyc.toFinset \ {uA, uB}).filter (fun w => 0 < degIn G (comp.erase z) w) ⊆
        (strongSet \ {uA, uB}) ∪ weakSet := by
      intro w hw
      rw [Finset.mem_filter, Finset.mem_sdiff] at hw
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hw.2
      rw [mem_neighborsIn] at ha
      have hwO : w ∈ openNeighborhood G comp cyc.toFinset :=
        mem_openNeighborhood.mpr ⟨hw.1.1, a, Finset.mem_of_mem_erase ha.1, SimpleGraph.Adj.symm ha.2⟩
      by_cases hwS : w ∈ strongSet
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwS, hw.1.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwO, hwS⟩)
    have hDisjSW : Disjoint (strongSet \ {uA, uB}) weakSet :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.disjoint_sdiff
    have hCardErase : (comp.erase z).card = comp.card - 1 := Finset.card_erase_of_mem hzComp
    have hSubPair : ({uA, uB} : Finset V) ⊆ strongSet := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hCardDiff : (strongSet \ {uA, uB}).card = strongSet.card - 2 := by
      rw [Finset.card_sdiff_of_subset hSubPair, Finset.card_pair huANeB]
    calc
      ∑ w ∈ cyc.toFinset \ {uA, uB}, degIn G (comp.erase z) w
          = ∑ w ∈ (cyc.toFinset \ {uA, uB}).filter (fun w => 0 < degIn G (comp.erase z) w),
              degIn G (comp.erase z) w := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hwNot => ?_
            simp only [Finset.mem_filter, not_and] at hwNot
            by_contra hNe; exact hwNot ‹_› (Nat.pos_of_ne_zero hNe)
      _ ≤ ∑ w ∈ (strongSet \ {uA, uB}) ∪ weakSet, degIn G (comp.erase z) w :=
        Finset.sum_le_sum_of_subset hSub
      _ = (∑ w ∈ strongSet \ {uA, uB}, degIn G (comp.erase z) w) +
          (∑ w ∈ weakSet, degIn G (comp.erase z) w) := Finset.sum_union hDisjSW
      _ ≤ (strongSet.card - 2) * (comp.card - 1) + weakSet.card := by
        refine Nat.add_le_add ?_ ?_
        · calc
            ∑ w ∈ strongSet \ {uA, uB}, degIn G (comp.erase z) w
                ≤ ∑ _w ∈ strongSet \ {uA, uB}, (comp.erase z).card :=
                  Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)
            _ = (strongSet.card - 2) * (comp.card - 1) := by
              rw [Finset.sum_const, smul_eq_mul, hCardDiff, hCardErase]
        · calc
            ∑ w ∈ weakSet, degIn G (comp.erase z) w
                ≤ ∑ w ∈ weakSet, degIn G comp w :=
                  Finset.sum_le_sum fun w _ =>
                    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
            _ = ∑ _w ∈ weakSet, 1 := Finset.sum_congr rfl fun w hw =>
              weak_attachment_deg_eq_unit hAnc.1.2.1 hStrong hStrongMax hw
            _ = weakSet.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  -- Apply `anchored_cycle_len_ge_linear_and_wrap` and close by `avg_deg_path_unique_multi_arith`
  obtain ⟨weakWrapVerts, hWrapSubWeak, hSegB⟩ := anchored_cycle_len_ge_linear_and_wrap hAnc hMax
    hComp.2.1 hDisjCompCyc hStrong hStrongGe (bPath.map Subtype.val) hThrough
  rw [List.length_map] at hSegB
  have hStrongDiffXY : (strongSet \ {x, y}).card + (({x, y} : Finset V) ∩ strongSet).card = strongSet.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter _ _
  have hPhiLeWeak : (({x, y} : Finset V) ∩ weakWrapVerts).card ≤ weakSet.card :=
    le_trans (Finset.card_le_card Finset.inter_subset_right) (Finset.card_le_card hWrapSubWeak)
  have hPathBound : (comp.card - 1) * (cyc.length - 1) <
      (comp.card - 1) * (bPath.length - 1) +
      (strongSet \ {x, y}).card * (comp.card - 1) +
      (strongSet.card - 2) * (comp.card - 1) + weakSet.card := by
    have hSubEq : Fintype.card {v : V // v ∈ insert uA (insert uB comp)} - 3 = comp.card - 1 := by omega
    rw [hSubEq] at hbSumLe
    omega
  exact avg_deg_path_unique_multi_arith hCompGe hCycGe hStrongGe hStrongDiffXY hPhiLeWeak
    hPathBound hSegB

/-- Splicing helper for `Case 3, h = 1`: given an anchored `(a, b)`-cycle `cyc` (`G.Adj a b`),
a vertex `z ∉ cyc`, and indices `kLo < kHi` with `kHi + 1 < cyc.length`, if `G.Adj cyc[kLo] cyc[kHi]`,
`G.Adj cyc[kLo + 1] z`, and `G.Adj z cyc[kHi + 1]`, then `cyc[0..kLo] ++ (cyc[kLo+1..kHi]).reverse ++ [z] ++ cyc[kHi+1..end]`
is an anchored `(a, b)`-cycle of length `cyc.length + 1`, contradicting maximality `hMax`. -/
private lemma splice_rev_then_singleton_absurd {G : SimpleGraph V}
    {a b z : V} (hAdjAB : G.Adj a b)
    {cyc : List V} (hAnc : IsAnchoredCycle G a b cyc)
    (hMax : ∀ other : List V, IsAnchoredCycle G a b other → other.length ≤ cyc.length)
    (hzNotCyc : z ∉ cyc) {kLo kHi : ℕ} (hLoLtHi : kLo < kHi) (hHiSucc : kHi + 1 < cyc.length)
    (hAdjLH : G.Adj (cyc[kLo]'(by omega)) (cyc[kHi]'(by omega)))
    (hAdjLoZ : G.Adj (cyc[kLo + 1]'(by omega)) z)
    (hAdjZHi : G.Adj z (cyc[kHi + 1]'hHiSucc)) : False := by
  have hCycGe := hAnc.1.1
  have hStart : cyc[0]'(by omega) = a :=
    isSimplePath_head_getElem ⟨isSimpleCycle_to_path hAnc.1, hAnc.2.1, hAnc.2.2⟩ (by omega)
  have hStop : cyc[cyc.length - 1]'(by omega) = b :=
    isSimplePath_end_getElem ⟨isSimpleCycle_to_path hAnc.1, hAnc.2.1, hAnc.2.2⟩ (by omega)
  let segA := subpath cyc 0 kLo
  let segB := (subpath cyc (kLo + 1) kHi).reverse
  let segC := subpath cyc (kHi + 1) (cyc.length - 1)
  let bigCyc := segA ++ segB ++ [z] ++ segC
  have hLenA : segA.length = kLo + 1 := by
    simpa [segA] using subpath_length (Nat.zero_le kLo) (by omega)
  have hLenB : segB.length = kHi - kLo := by
    simp only [segB, List.length_reverse, subpath_length (by omega : kLo + 1 ≤ kHi) (by omega : kHi < cyc.length)]
    omega
  have hLenC : segC.length = cyc.length - 1 - kHi := by
    simp only [segC, subpath_length (by omega : kHi + 1 ≤ cyc.length - 1) (by omega : cyc.length - 1 < cyc.length)]
    omega
  have hBigLen : bigCyc.length = cyc.length + 1 := by simp [bigCyc, hLenA, hLenB, hLenC]; omega
  have hGetA : ∀ (j : ℕ) (hj : j < segA.length), segA[j]'hj = cyc[j]'(by omega) := by
    intro j hj
    simpa [segA] using subpath_getElem (path := cyc) (lo := 0) (hi := kLo) (idx := j)
      (by simpa [segA] using hj)
  have hGetB : ∀ (j : ℕ) (hj : j < segB.length), segB[j]'hj = cyc[kHi - j]'(by omega) := by
    intro j hj
    simp only [segB, List.getElem_reverse]
    have hSubLen : (subpath cyc (kLo + 1) kHi).length = kHi - kLo := by
      rw [subpath_length (by omega) (by omega)]; omega
    have hSub := subpath_getElem (path := cyc) (lo := kLo + 1) (hi := kHi)
      (idx := (subpath cyc (kLo + 1) kHi).length - 1 - j) (by omega)
    rw [hSub]; congr 1; omega
  have hGetC : ∀ (j : ℕ) (hj : j < segC.length), segC[j]'hj = cyc[kHi + 1 + j]'(by omega) := by
    intro j hj
    have hSub := subpath_getElem (path := cyc) (lo := kHi + 1) (hi := cyc.length - 1) (idx := j)
      (by rw [subpath_length (by omega) (by omega)]; omega)
    simpa [segC, Nat.add_comm] using hSub
  have hNodupA : segA.Nodup :=
    (isSimplePathBetween_subpath (isSimpleCycle_to_path hAnc.1) (Nat.zero_le _) (by omega)).1.2.1
  have hNodupB : segB.Nodup := List.nodup_reverse.mpr
    (isSimplePathBetween_subpath (isSimpleCycle_to_path hAnc.1) (by omega) (by omega)).1.2.1
  have hNodupC : segC.Nodup :=
    (isSimplePathBetween_subpath (isSimpleCycle_to_path hAnc.1) (by omega) (by omega)).1.2.1
  have hBigNodup : bigCyc.Nodup := by
    simp only [bigCyc, List.nodup_append, List.nodup_singleton, List.mem_singleton, true_and]
    refine ⟨⟨⟨hNodupA, hNodupB, fun u hu v hv hEq => ?_⟩, fun u hu v hv hEq => ?_⟩, hNodupC, fun u hu v hv hEq => ?_⟩
    · obtain ⟨jA, hjA, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨jB, hjB, rfl⟩ := List.getElem_of_mem hv
      rw [hGetA jA hjA, hGetB jB hjB] at hEq
      have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hEq; omega
    · subst hv; subst hEq
      rcases List.mem_append.mp hu with huA | huB
      · exact hzNotCyc (subpath_mem huA)
      · exact hzNotCyc (subpath_mem (List.mem_reverse.mp huB))
    · obtain ⟨jC, hjC, rfl⟩ := List.getElem_of_mem hv
      rw [hGetC jC hjC] at hEq
      rcases List.mem_append.mp hu with huAB | huZ
      · rcases List.mem_append.mp huAB with huA | huB
        · obtain ⟨jA, hjA, rfl⟩ := List.getElem_of_mem huA
          rw [hGetA jA hjA] at hEq
          have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hEq; omega
        · obtain ⟨jB, hjB, rfl⟩ := List.getElem_of_mem huB
          rw [hGetB jB hjB] at hEq
          have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hEq; omega
      · exact hzNotCyc ((List.mem_singleton.mp huZ) ▸ hEq ▸ List.getElem_mem (by omega))
  have hBG_A : ∀ (j : ℕ) (hj : j < segA.length), bigCyc[j]'(by omega) = segA[j]'hj := by
    intro j hj; simp only [bigCyc, List.append_assoc]; exact List.getElem_append_left hj
  have hBG_B : ∀ (j : ℕ) (hj : j < segB.length), bigCyc[segA.length + j]'(by omega) = segB[j]'hj := by
    intro j hj
    simp only [bigCyc]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by omega)]
    simp
  have hBG_Z : bigCyc[segA.length + segB.length]'(by omega) = z := by
    simp only [bigCyc]
    rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
    simp
  have hBG_C : ∀ (j : ℕ) (hj : j < segC.length), bigCyc[segA.length + segB.length + 1 + j]'(by omega) = segC[j]'hj := by
    intro j hj
    simp only [bigCyc]
    rw [List.getElem_append_right (by simp; omega)]
    congr 1; simp; omega
  have hBigPath : IsSimplePathBetween G a b bigCyc := by
    refine ⟨⟨by intro hNil; have := congrArg List.length hNil; simp [hBigLen] at this,
      hBigNodup, fun idx hIdx => ?_⟩, ?_, ?_⟩
    · by_cases hInA : idx + 1 < segA.length
      · rw [hBG_A idx (by omega), hBG_A (idx + 1) hInA, hGetA idx (by omega), hGetA (idx + 1) hInA]
        exact (isSimpleCycle_to_path hAnc.1).2.2 idx (by omega)
      · by_cases hBrAB : idx + 1 = segA.length
        · rw [hBG_A idx (by omega), hGetA idx (by omega)]
          have hEqB : bigCyc[idx + 1]'hIdx = cyc[kHi]'(by omega) := by
            have hE : bigCyc[idx + 1]'hIdx = bigCyc[segA.length + 0]'(by omega) := by congr 1
            rw [hE, hBG_B 0 (by omega), hGetB 0 (by omega)]; simp
          rw [hEqB]
          have hEqA : cyc[idx]'(by omega) = cyc[kLo]'(by omega) := by congr 1; omega
          rw [hEqA]; exact hAdjLH
        · by_cases hInB : idx + 1 < segA.length + segB.length
          · have hElemA : bigCyc[idx]'(by omega) = segB[idx - segA.length]'(by omega) := by
              rw [← hBG_B (idx - segA.length) (by omega)]; congr 1; omega
            have hElemB : bigCyc[idx + 1]'hIdx = segB[idx - segA.length + 1]'(by omega) := by
              rw [← hBG_B (idx - segA.length + 1) (by omega)]; congr 1; omega
            rw [hElemA, hElemB, hGetB (idx - segA.length) (by omega), hGetB (idx - segA.length + 1) (by omega)]
            have hRev := (isSimpleCycle_to_path hAnc.1).2.2 (kHi - (idx - segA.length + 1)) (by omega)
            have hSucc : kHi - (idx - segA.length + 1) + 1 = kHi - (idx - segA.length) := by omega
            simp only [hSucc] at hRev
            exact SimpleGraph.Adj.symm hRev
          · by_cases hBrBZ : idx + 1 = segA.length + segB.length
            · have hElemA : bigCyc[idx]'(by omega) = cyc[kLo + 1]'(by omega) := by
                have hE : bigCyc[idx]'(by omega) = bigCyc[segA.length + (segB.length - 1)]'(by omega) := by
                  congr 1; omega
                rw [hE, hBG_B (segB.length - 1) (by omega), hGetB (segB.length - 1) (by omega)]
                congr 1; omega
              have hElemB : bigCyc[idx + 1]'hIdx = z := by
                have hE : bigCyc[idx + 1]'hIdx = bigCyc[segA.length + segB.length]'(by omega) := by congr 1
                rw [hE, hBG_Z]
              rw [hElemA, hElemB]; exact hAdjLoZ
            · by_cases hBrZC : idx = segA.length + segB.length
              · have hElemA : bigCyc[idx]'(by omega) = z := by
                  have hE : bigCyc[idx]'(by omega) = bigCyc[segA.length + segB.length]'(by omega) := by congr 1
                  rw [hE, hBG_Z]
                have hElemB : bigCyc[idx + 1]'hIdx = cyc[kHi + 1]'hHiSucc := by
                  have hE : bigCyc[idx + 1]'hIdx = bigCyc[segA.length + segB.length + 1 + 0]'(by omega) := by
                    congr 1; omega
                  rw [hE, hBG_C 0 (by omega), hGetC 0 (by omega)]
                rw [hElemA, hElemB]; exact hAdjZHi
              · have hElemA : bigCyc[idx]'(by omega) = segC[idx - (segA.length + segB.length + 1)]'(by omega) := by
                  rw [← hBG_C (idx - (segA.length + segB.length + 1)) (by omega)]; congr 1; omega
                have hElemB : bigCyc[idx + 1]'hIdx = segC[idx - (segA.length + segB.length + 1) + 1]'(by omega) := by
                  rw [← hBG_C (idx - (segA.length + segB.length + 1) + 1) (by omega)]; congr 1; omega
                rw [hElemA, hElemB, hGetC _ (by omega), hGetC _ (by omega)]
                have hSucc : kHi + 1 + (idx - (segA.length + segB.length + 1) + 1) =
                    kHi + 1 + (idx - (segA.length + segB.length + 1)) + 1 := by omega
                simp only [hSucc]
                exact (isSimpleCycle_to_path hAnc.1).2.2 (kHi + 1 + (idx - (segA.length + segB.length + 1))) (by omega)
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), hBG_A 0 (by omega), hGetA 0 (by omega), hStart]
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      have hE : bigCyc[bigCyc.length - 1]'(by omega) = bigCyc[segA.length + segB.length + 1 + (segC.length - 1)]'(by omega) := by
        congr 1; omega
      rw [hE, hBG_C (segC.length - 1) (by omega), hGetC (segC.length - 1) (by omega)]
      have hEndI : kHi + 1 + (segC.length - 1) = cyc.length - 1 := by omega
      simp only [hEndI, hStop]
  have hBigAnc : IsAnchoredCycle G a b bigCyc :=
    ⟨isSimpleCycle_of_path_adj hBigPath (by omega) (SimpleGraph.Adj.symm hAdjAB), hBigPath.2.1, hBigPath.2.2⟩
  have := hMax bigCyc hBigAnc; omega

/-- Pure integer arithmetic helper for `unique_singleton_oriented_bound`. -/
private lemma unique_singleton_orient_arith {n u p uC pC rC uI pI : ℕ}
    (hOrder : 5 ≤ n) (hU : 2 ≤ u) (hPLe : p + 1 ≤ n)
    (hSplit : uC + pC + rC = n - 3)
    (hUC : uC = u - uI) (hPC : pC = p - pI)
    (hIUL : uI ≤ u) (hIPL : pI ≤ p)
    (hBranch : (p = u ∧ pI ≤ 1 ∧ (3 ≤ u ∨ 1 ≤ uI)) ∨ (p = u - 1 ∧ pI = 0 ∧ uI = 2)) :
    uC * (n - 1) + pC * (n - 1 - p) + rC * (n - 2) ≤ (n - 3) * (n - 2) := by
  have hQuad : uC ≤ pC * (p - 1) := by
    rcases hBranch with ⟨hPEq, hPILe, hUGe | hUIGe⟩ | ⟨hPEq, hPIEq, hUIEq⟩
    · have hMul : (u - 1) * 2 ≤ pC * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    · have hMul : (u - 1) * 1 ≤ pC * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    · have hMul : 1 * (u - 2) ≤ pC * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
  have hSubA : 1 ≤ n := by omega
  have hSubB : 2 ≤ n := by omega
  have hSubC : 3 ≤ n := by omega
  have hPSub : p ≤ n - 1 := by omega
  have hPPos : 1 ≤ p := by
    rcases hBranch with ⟨hPEq, _, _⟩ | ⟨hPEq, _, _⟩ <;> omega
  have hIdU : uC * (n - 1) = uC * (n - 2) + uC := by
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this, Nat.mul_add, mul_one]
  have hIdP : pC * (n - 1 - p) + pC * (p - 1) = pC * (n - 2) := by
    rw [← Nat.mul_add]; congr 1; omega
  have hTotal : (uC + pC + rC) * (n - 2) = (n - 3) * (n - 2) := by rw [hSplit]
  rw [Nat.add_mul, Nat.add_mul] at hTotal
  omega

/-- Helper for Branch C (`Case 3, h = 1`): given a longest anchored cycle `cyc` of length `n - 1`
missing only `z`, with `uSet = N_G(z)` (`2 ≤ uSet.card`), if `3 ≤ uSet.card ∨ (uSet ∩ {x, y}).Nonempty`,
then `∑_{v ∉ {x, y, z}} G.degree v ≤ (n - 3) * (n - 2)`. -/
private lemma unique_singleton_oriented_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b z : V} (hBi : IsVertexConnected G 2)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) (hAdjAB : G.Adj a b)
    {cyc : List V} (hAnc : IsAnchoredCycle G a b cyc)
    (hMax : ∀ other : List V, IsAnchoredCycle G a b other → other.length ≤ cyc.length)
    (hCycGe : 4 ≤ cyc.length) (hCycEq : cyc.toFinset = (Finset.univ : Finset V).erase z)
    (hBranchOr : 3 ≤ (G.neighborFinset z).card ∨ (a ∈ G.neighborFinset z ∧ b ∈ G.neighborFinset z) ∨
      (a ∉ G.neighborFinset z ∧ b ∈ G.neighborFinset z))
    (hOrient : a ∉ G.neighborFinset z ∨ (a ∈ G.neighborFinset z ∧ b ∈ G.neighborFinset z)) :
    ∑ v ∈ (Finset.univ : Finset V) \ {a, b, z}, G.degree v ≤
      (Fintype.card V - 3) * (Fintype.card V - 2) := by
  classical
  let uSet := G.neighborFinset z
  have hzNotCyc : z ∉ cyc := by
    intro hIn
    have := List.mem_toFinset.mpr hIn
    rw [hCycEq] at this
    exact (Finset.mem_erase.mp this).1 rfl
  have hCycLen : cyc.length = Fintype.card V - 1 := by
    rw [← List.toFinset_card_of_nodup hAnc.1.2.1, hCycEq, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  have hUCardGe : 2 ≤ uSet.card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact min_deg_ge_of_isVertexConnected hBi z
  have hStart : cyc[0]'(by omega) = a :=
    isSimplePath_head_getElem ⟨isSimpleCycle_to_path hAnc.1, hAnc.2.1, hAnc.2.2⟩ (by omega)
  have hStop : cyc[cyc.length - 1]'(by omega) = b :=
    isSimplePath_end_getElem ⟨isSimpleCycle_to_path hAnc.1, hAnc.2.1, hAnc.2.2⟩ (by omega)
  -- `pIdxSet`: indices `k ∈ {0, ..., c - 2}` such that `cyc[k + 1] ∈ uSet`!
  -- Notice edge `(cyc[k], cyc[k + 1])` is NEVER the wrap edge `b → a`!
  let pIdxSet : Finset (Fin cyc.length) :=
    (Finset.univ : Finset (Fin cyc.length)).filter (fun k : Fin cyc.length =>
      ∃ hk : k.val + 1 < cyc.length, cyc[k.val + 1]'hk ∈ uSet)
  let pSet : Finset V := pIdxSet.image (fun k : Fin cyc.length => cyc[k.val]'k.isLt)
  -- Helper: replacing linear edge `cyc[k] - cyc[k + 1]` by `cyc[k] - z - cyc[k + 1]` gives an anchored cycle of length `c + 1`!
  have hNoConsec : ∀ (k : ℕ) (hk : k + 1 < cyc.length),
      cyc[k]'(by omega) ∈ uSet → cyc[k + 1]'hk ∈ uSet → False := by
    intro k hk hA hB
    have hAdjA : G.Adj (cyc[k]'(by omega)) z := SimpleGraph.Adj.symm ((SimpleGraph.mem_neighborFinset _ _ _).mp hA)
    have hAdjB : G.Adj z (cyc[k + 1]'hk) := (SimpleGraph.mem_neighborFinset _ _ _).mp hB
    have hTh : IsThroughPath G {z} (cyc[k]'(by omega)) (cyc[k + 1]'hk)
        ([cyc[k]'(by omega)] ++ [z] ++ [cyc[k + 1]'hk]) := by
      refine isThroughPath_of_inner_path ?_ ?_ ?_ hAdjA (SimpleGraph.Adj.symm hAdjB)
        ⟨isSimplePath_singleton G z, fun _ hw => by simp [List.mem_singleton.mp hw]⟩ rfl rfl
      · intro hEq; have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hEq; omega
      · intro hIn; exact hzNotCyc ((Finset.mem_singleton.mp hIn) ▸ List.getElem_mem (by omega))
      · intro hIn; exact hzNotCyc ((Finset.mem_singleton.mp hIn) ▸ List.getElem_mem hk)
    have hDisjZ : Disjoint ({z} : Finset V) cyc.toFinset := by
      rw [Finset.disjoint_singleton_left, List.mem_toFinset]; exact hzNotCyc
    have hLB := linear_dist_ge_through_of_longest_anchored hAnc hMax hDisjZ (posA := ⟨k, by omega⟩)
      (posB := ⟨k + 1, hk⟩) (Nat.lt_succ_self k) hTh
    simp at hLB
  -- `pSet` is disjoint from `uSet`!
  have hDisjPU : Disjoint pSet uSet := by
    rw [Finset.disjoint_left]
    intro v hvP hvU
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hvP
    obtain ⟨hSuccLt, hSuccU⟩ := (Finset.mem_filter.mp hk).2
    exact hNoConsec k.val hSuccLt hvU hSuccU
  -- `pSet` is independent! (If `G.Adj cyc[kA] cyc[kB]` with `kA < kB`, splice `cyc[0..kA] ++ (cyc[kA+1..kB]).reverse ++ [z] ++ cyc[kB+1..c-1]`?
  -- Wait: check endpoints of `cyc[kA] - cyc[kB]` and `cyc[kA+1] - z - cyc[kB+1]`!
  -- `cyc[0..kA]` (from `a` to `cyc[kA]`) ++ `(cyc[kA+1..kB]).reverse` (from `cyc[kB]` down to `cyc[kA+1]`) ++ `[z]` ++ `cyc[kB+1..c-1]` (from `cyc[kB+1]` to `b`)!!
  -- Check edges: `cyc[kA] - cyc[kB]` (given!), `cyc[kA+1] - z` (`kA ∈ pIdxSet`!), `z - cyc[kB+1]` (`kB ∈ pIdxSet`!)!
  -- Length = `(kA + 1) + (kB - kA) + 1 + (c - 1 - kB) = c + 1`! Anchored at `a, b`!)
  have hPIndep : ∀ pA ∈ pSet, ∀ pB ∈ pSet, ¬ G.Adj pA pB := by
    intro pA hpA pB hpB hAdjP
    obtain ⟨kA, hkA, rfl⟩ := Finset.mem_image.mp hpA
    obtain ⟨kB, hkB, rfl⟩ := Finset.mem_image.mp hpB
    have hkANeB : kA.val ≠ kB.val := fun h =>
      G.loopless.irrefl _ ((by congr 1 : cyc[kA.val]'kA.isLt = cyc[kB.val]'kB.isLt) ▸ hAdjP)
    -- WLOG `kLo < kHi`
    have hOrdered : ∃ kLo kHi : Fin cyc.length, kLo.val < kHi.val ∧ kLo ∈ pIdxSet ∧ kHi ∈ pIdxSet ∧
        G.Adj (cyc[kLo.val]'kLo.isLt) (cyc[kHi.val]'kHi.isLt) := by
      by_cases hLt : kA.val < kB.val
      · exact ⟨kA, kB, hLt, hkA, hkB, hAdjP⟩
      · exact ⟨kB, kA, by omega, hkB, hkA, SimpleGraph.Adj.symm hAdjP⟩
    obtain ⟨kLo, kHi, hLoLtHi, hkLo, hkHi, hAdjLH⟩ := hOrdered
    obtain ⟨hLoSucc, hLoU⟩ := (Finset.mem_filter.mp hkLo).2
    obtain ⟨hHiSucc, hHiU⟩ := (Finset.mem_filter.mp hkHi).2
    have hAdjLoZ : G.Adj (cyc[kLo.val + 1]'hLoSucc) z :=
      SimpleGraph.Adj.symm ((G.mem_neighborFinset z _).mp hLoU)
    have hAdjZHi : G.Adj z (cyc[kHi.val + 1]'hHiSucc) :=
      (G.mem_neighborFinset z _).mp hHiU
    exact splice_rev_then_singleton_absurd hAdjAB hAnc hMax hzNotCyc hLoLtHi hHiSucc
      hAdjLH hAdjLoZ hAdjZHi
  -- Size of `pSet`: `pSet.card = uSet.card - (if a ∈ uSet then 1 else 0)`
  have hPCard : pSet.card = uSet.card - (if a ∈ uSet then 1 else 0) := by
    have hInj : Set.InjOn (fun k : Fin cyc.length => cyc[k.val]'k.isLt) (pIdxSet : Set (Fin cyc.length)) := by
      intro kA _ kB _ hEq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hEq)
    rw [Finset.card_image_of_injOn hInj]
    have hBij : pIdxSet.card = (uSet.erase a).card := by
      refine Finset.card_bij (fun k hk => cyc[k.val + 1]'(Finset.mem_filter.mp hk).2.choose) ?_ ?_ ?_
      · intro k hk
        have hSpec := (Finset.mem_filter.mp hk).2.choose_spec
        refine Finset.mem_erase.mpr ⟨?_, hSpec⟩
        intro hEqA
        have hEqOrigin : cyc[k.val + 1]'(Finset.mem_filter.mp hk).2.choose = cyc[0]'(by omega) :=
          hEqA.trans hStart.symm
        have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hEqOrigin
        omega
      · intro kA hkA kB hkB hEq
        have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hEq
        exact Fin.ext (by omega)
      · intro u hu
        rw [Finset.mem_erase] at hu
        have huCyc : u ∈ cyc := by
          have huNeZ : u ≠ z := fun h => G.loopless.irrefl z (h ▸ (G.mem_neighborFinset z u).mp hu.2)
          have : u ∈ cyc.toFinset := by rw [hCycEq]; exact Finset.mem_erase.mpr ⟨huNeZ, Finset.mem_univ _⟩
          exact List.mem_toFinset.mp this
        obtain ⟨j, hj, hGetJ⟩ := List.getElem_of_mem huCyc
        have hjPos : 0 < j := by
          by_contra hLe; have hZ : j = 0 := by omega
          subst hZ; exact hu.1 (hGetJ.symm.trans hStart)
        refine ⟨⟨j - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; omega, ?_⟩⟩, ?_⟩
        · have hS : j - 1 + 1 = j := by omega
          dsimp only; simp only [hS, hGetJ]; exact hu.2
        · have hS : j - 1 + 1 = j := by omega
          dsimp only; simp only [hS, hGetJ]
    rw [hBij]
    by_cases haU : a ∈ uSet
    · simp only [haU, ↓reduceIte]; exact Finset.card_erase_of_mem haU
    · simp only [haU, ↓reduceIte, Nat.sub_zero, Finset.erase_eq_of_notMem haU]
  have hbNotP : b ∉ pSet := by
    intro hIn
    obtain ⟨k, hk, hGetK⟩ := Finset.mem_image.mp hIn
    obtain ⟨hSucc, _⟩ := (Finset.mem_filter.mp hk).2
    have hEqEnd : cyc[k.val]'k.isLt = cyc[cyc.length - 1]'(by omega) := hGetK.trans hStop.symm
    have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hEqEnd
    omega
  have hzNotU : z ∉ uSet := fun h => G.loopless.irrefl z ((G.mem_neighborFinset z z).mp h)
  have hzNotP : z ∉ pSet := by
    intro hIn; obtain ⟨k, _, hEq⟩ := Finset.mem_image.mp hIn
    exact hzNotCyc (hEq ▸ List.getElem_mem k.isLt)
  let allExc : Finset V := (Finset.univ : Finset V) \ {a, b, z}
  let uClass : Finset V := uSet \ {a, b}
  let pClass : Finset V := pSet \ {a, b}
  let rClass : Finset V := allExc \ (uClass ∪ pClass)
  have huClassSub : uClass ⊆ allExc := by
    intro v hv; rw [Finset.mem_sdiff] at hv ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rintro (rfl | rfl | rfl) <;> [exact hv.2 (Or.inl rfl); exact hv.2 (Or.inr rfl); exact hzNotU hv.1]
  have hpClassSub : pClass ⊆ allExc := by
    intro v hv; rw [Finset.mem_sdiff] at hv ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rintro (rfl | rfl | rfl) <;> [exact hv.2 (Or.inl rfl); exact hv.2 (Or.inr rfl); exact hzNotP hv.1]
  have hDisjUP : Disjoint uClass pClass :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_of_subset_right Finset.sdiff_subset hDisjPU.symm)
  have hPartExc : allExc = (uClass ∪ pClass) ∪ rClass := by
    rw [Finset.union_sdiff_of_subset (Finset.union_subset huClassSub hpClassSub)]
  have hDegU : ∀ v ∈ uClass, G.degree v ≤ Fintype.card V - 1 := fun v _ => by
    rw [← G.card_neighborFinset_eq_degree]
    have hSub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw => by
      have hAdj := (G.mem_neighborFinset v w).mp hw
      exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl v (h ▸ hAdj), Finset.mem_univ _⟩
    have := Finset.card_le_card hSub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at this
  have hDegP : ∀ v ∈ pClass, G.degree v ≤ Fintype.card V - 1 - pSet.card := by
    intro v hv
    have hvP : v ∈ pSet := (Finset.mem_sdiff.mp hv).1
    rw [← G.card_neighborFinset_eq_degree]
    have hSub : G.neighborFinset v ⊆ (Finset.univ : Finset V) \ insert z pSet := by
      intro w hw
      have hAdj := (G.mem_neighborFinset v w).mp hw
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hIn => ?_⟩
      rcases Finset.mem_insert.mp hIn with hEqZ | hwP
      · exact Finset.disjoint_left.mp hDisjPU hvP ((G.mem_neighborFinset z v).mpr (SimpleGraph.Adj.symm (hEqZ ▸ hAdj)))
      · exact hPIndep v hvP w hwP hAdj
    have hLe := Finset.card_le_card hSub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_insert_of_notMem hzNotP] at hLe
    omega
  have hDegR : ∀ v ∈ rClass, G.degree v ≤ Fintype.card V - 2 := by
    intro v hv
    have hvAll := (Finset.mem_sdiff.mp hv).1
    have hvNotUP := (Finset.mem_sdiff.mp hv).2
    have hvNeZ : v ≠ z := fun h => by
      have := (Finset.mem_sdiff.mp hvAll).2; simp [h] at this
    have hvNotU : v ∉ uSet := fun hIn => by
      apply hvNotUP; apply Finset.mem_union_left
      refine Finset.mem_sdiff.mpr ⟨hIn, fun hAB => (Finset.mem_sdiff.mp hvAll).2 ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hAB ⊢; tauto
    rw [← G.card_neighborFinset_eq_degree]
    have hSub : G.neighborFinset v ⊆ (Finset.univ : Finset V) \ {v, z} := by
      intro w hw
      have hAdj := (G.mem_neighborFinset v w).mp hw
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hIn => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
      rcases hIn with hEqV | hEqZ
      · exact G.loopless.irrefl v (hEqV ▸ hAdj)
      · exact hvNotU ((G.mem_neighborFinset z v).mpr (SimpleGraph.Adj.symm (hEqZ ▸ hAdj)))
    have hLe := Finset.card_le_card hSub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hvNeZ] at hLe
    exact hLe
  -- Sum over the 3 disjoint classes
  have hCardAll : allExc.card = Fintype.card V - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have hTri : ({a, b, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, haz]), Finset.card_pair hbz]
    rw [hTri]
  have hCardSplit : uClass.card + pClass.card + rClass.card = Fintype.card V - 3 := by
    rw [← hCardAll]
    have hDisjR : Disjoint (uClass ∪ pClass) rClass := Finset.disjoint_sdiff
    have hUnionCard := Finset.card_union_of_disjoint hDisjR
    rw [← hPartExc, Finset.card_union_of_disjoint hDisjUP] at hUnionCard
    exact hUnionCard.symm
  have hSumLe : ∑ v ∈ allExc, G.degree v ≤
      uClass.card * (Fintype.card V - 1) + pClass.card * (Fintype.card V - 1 - pSet.card) +
      rClass.card * (Fintype.card V - 2) := by
    rw [hPartExc, Finset.sum_union Finset.disjoint_sdiff, Finset.sum_union hDisjUP]
    refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
    · calc
        ∑ v ∈ uClass, G.degree v ≤ ∑ _v ∈ uClass, (Fintype.card V - 1) := Finset.sum_le_sum hDegU
        _ = uClass.card * (Fintype.card V - 1) := by rw [Finset.sum_const, smul_eq_mul]
    · calc
        ∑ v ∈ pClass, G.degree v ≤ ∑ _v ∈ pClass, (Fintype.card V - 1 - pSet.card) := Finset.sum_le_sum hDegP
        _ = pClass.card * (Fintype.card V - 1 - pSet.card) := by rw [Finset.sum_const, smul_eq_mul]
    · calc
        ∑ v ∈ rClass, G.degree v ≤ ∑ _v ∈ rClass, (Fintype.card V - 2) := Finset.sum_le_sum hDegR
        _ = rClass.card * (Fintype.card V - 2) := by rw [Finset.sum_const, smul_eq_mul]
  -- Express `uClass.card` and `pClass.card` via `a, b` membership, and finish via `unique_singleton_orient_arith`!
  have hUClassCard : uClass.card = uSet.card - (({a, b} : Finset V) ∩ uSet).card := by
    have := Finset.card_sdiff_add_card_inter uSet {a, b}
    rw [Finset.inter_comm] at this; dsimp only [uClass]; omega
  have hPClassCard : pClass.card = pSet.card - (({a, b} : Finset V) ∩ pSet).card := by
    have := Finset.card_sdiff_add_card_inter pSet {a, b}
    rw [Finset.inter_comm] at this; dsimp only [pClass]; omega
  have hQLe : (({a, b} : Finset V) ∩ pSet).card ≤ if a ∈ uSet then 0 else 1 := by
    by_cases haU : a ∈ uSet
    · simp only [haU, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv.1 with hEqA | hEqB
      · exact Finset.disjoint_left.mp hDisjPU (hEqA ▸ hv.2) haU
      · exact hbNotP (hEqB ▸ hv.2)
    · simp only [haU, ↓reduceIte]
      have hSub : ({a, b} : Finset V) ∩ pSet ⊆ {a} := by
        intro v hv
        rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv.1 with hEqA | hEqB
        · exact hEqA ▸ Finset.mem_singleton_self a
        · exact absurd (hEqB ▸ hv.2) hbNotP
      exact le_trans (Finset.card_le_card hSub) (by simp)
  have hPLeN : pSet.card + 1 ≤ Fintype.card V := by
    have hSub : insert z pSet ⊆ Finset.univ := Finset.subset_univ _
    have := Finset.card_le_card hSub
    rw [Finset.card_insert_of_notMem hzNotP, Finset.card_univ] at this
    exact this
  have hOrderGe : 5 ≤ Fintype.card V := by omega
  have hInterLeU : (({a, b} : Finset V) ∩ uSet).card ≤ uSet.card :=
    Finset.card_le_card Finset.inter_subset_right
  have hInterLeP : (({a, b} : Finset V) ∩ pSet).card ≤ pSet.card :=
    Finset.card_le_card Finset.inter_subset_right
  have hBranchArith :
      (pSet.card = uSet.card ∧ (({a, b} : Finset V) ∩ pSet).card ≤ 1 ∧
        (3 ≤ uSet.card ∨ 1 ≤ (({a, b} : Finset V) ∩ uSet).card)) ∨
      (pSet.card = uSet.card - 1 ∧ (({a, b} : Finset V) ∩ pSet).card = 0 ∧
        (({a, b} : Finset V) ∩ uSet).card = 2) := by
    dsimp only [uSet] at hPCard hQLe
    rcases hOrient with haNotU | ⟨haU, hbU⟩
    · left
      have hPC : pSet.card = uSet.card := by
        have := hPCard; simp only [haNotU, ↓reduceIte, Nat.sub_zero] at this; exact this
      have hQL : (({a, b} : Finset V) ∩ pSet).card ≤ 1 := by
        have := hQLe; simp only [haNotU, ↓reduceIte] at this; exact this
      have hAVal : 3 ≤ uSet.card ∨ 1 ≤ (({a, b} : Finset V) ∩ uSet).card := by
        rcases hBranchOr with hDGe | ⟨hA, _⟩ | ⟨_, hB⟩
        · exact Or.inl hDGe
        · exact absurd hA haNotU
        · right; exact Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr ⟨by simp, hB⟩⟩
      exact ⟨hPC, hQL, hAVal⟩
    · right
      have hPC : pSet.card = uSet.card - 1 := by
        have := hPCard; simp only [haU, ↓reduceIte] at this; exact this
      have hQL : (({a, b} : Finset V) ∩ pSet).card = 0 := by
        have := hQLe; simp only [haU, ↓reduceIte] at this; omega
      have hACard : (({a, b} : Finset V) ∩ uSet).card = 2 := by
        have hEq : ({a, b} : Finset V) ∩ uSet = {a, b} :=
          Finset.inter_eq_left.mpr fun v hv => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl <;> assumption
        rw [hEq, Finset.card_pair hab]
      exact ⟨hPC, hQL, hACard⟩
  exact le_trans hSumLe
    (unique_singleton_orient_arith hOrderGe hUCardGe hPLeN hCardSplit hUClassCard hPClassCard
      hInterLeU hInterLeP hBranchArith)

/-- Branch C (`Case 3, h = 1` of `thm:24`): `cyc` has length `n - 1` missing only `z`. -/
lemma avg_deg_path_branch_unique_exc_single {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y z : V} (hBi : IsVertexConnected G 2)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hAdjXY : G.Adj x y)
    {cyc : List V} (hAnc : IsAnchoredCycle G x y cyc)
    (hMax : ∀ other : List V, IsAnchoredCycle G x y other → other.length ≤ cyc.length)
    (hCycGe : 4 ≤ cyc.length) (hCycEq : cyc.toFinset = (Finset.univ : Finset V).erase z)
    (hLt : (Fintype.card V - 3) * (cyc.length - 1) <
      ∑ v ∈ (Finset.univ : Finset V) \ {x, y, z}, G.degree v) : False := by
  classical
  have hCycLen : cyc.length = Fintype.card V - 1 := by
    rw [← List.toFinset_card_of_nodup hAnc.1.2.1, hCycEq, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  have hTargetLt : (Fintype.card V - 3) * (Fintype.card V - 2) <
      ∑ v ∈ (Finset.univ : Finset V) \ {x, y, z}, G.degree v := by
    have : cyc.length - 1 = Fintype.card V - 2 := by omega
    rwa [this] at hLt
  let uSet := G.neighborFinset z
  have hUCardGe : 2 ≤ uSet.card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact min_deg_ge_of_isVertexConnected hBi z
  by_cases hBranch : 3 ≤ uSet.card ∨ x ∈ uSet ∨ y ∈ uSet
  · -- Orient `cyc` (or `cyc.reverse`) so `unique_singleton_oriented_bound` applies!
    by_cases hxU : x ∈ uSet
    · by_cases hyU : y ∈ uSet
      · have hB := unique_singleton_oriented_bound hBi hxy hxz hyz hAdjXY hAnc hMax hCycGe hCycEq
          (Or.inr (Or.inl ⟨hxU, hyU⟩)) (Or.inr ⟨hxU, hyU⟩)
        omega
      · -- `x ∈ uSet`, `y ∉ uSet`: use `cyc.reverse` (anchored at `y, x`)!
        have hMaxRev : ∀ other : List V, IsAnchoredCycle G y x other → other.length ≤ cyc.reverse.length := by
          intro other hO
          rw [List.length_reverse]
          have := hMax other.reverse (isAnchoredCycle_reverse hO)
          simpa using this
        have hCycRevEq : cyc.reverse.toFinset = (Finset.univ : Finset V).erase z := by
          simpa [List.toFinset_reverse] using hCycEq
        have hB := unique_singleton_oriented_bound hBi hxy.symm hyz hxz (SimpleGraph.Adj.symm hAdjXY)
          (isAnchoredCycle_reverse hAnc) hMaxRev (by simp [hCycGe]) hCycRevEq
          (Or.inr (Or.inr ⟨hyU, hxU⟩)) (Or.inl hyU)
        have hSetEq : ({y, x, z} : Finset V) = {x, y, z} := by ext v; simp; tauto
        rw [hSetEq] at hB
        omega
    · have hBranchOr : 3 ≤ uSet.card ∨ (x ∈ uSet ∧ y ∈ uSet) ∨ (x ∉ uSet ∧ y ∈ uSet) := by
        rcases hBranch with hDegTri | hX | hY
        · exact Or.inl hDegTri
        · exact absurd hX hxU
        · exact Or.inr (Or.inr ⟨hxU, hY⟩)
      have hB := unique_singleton_oriented_bound hBi hxy hxz hyz hAdjXY hAnc hMax hCycGe hCycEq
        hBranchOr (Or.inl hxU)
      omega
  · -- Remaining subcase: `uSet.card = 2` and `x ∉ uSet` and `y ∉ uSet`!
    push Not at hBranch
    obtain ⟨hULtTri, hxNotU, hyNotU⟩ := hBranch
    have hUCardEq : uSet.card = 2 := by omega
    obtain ⟨uA, uB, huNe, huSetEq⟩ := Finset.card_eq_two.mp hUCardEq
    have hzNotCyc : z ∉ cyc := by
      intro hIn; have := List.mem_toFinset.mpr hIn; rw [hCycEq] at this
      exact (Finset.mem_erase.mp this).1 rfl
    have hMemCyc : ∀ v ∈ uSet, v ∈ cyc := by
      intro v hv
      have hvNeZ : v ≠ z := fun h => G.loopless.irrefl z (h ▸ (G.mem_neighborFinset z v).mp hv)
      exact List.mem_toFinset.mp (hCycEq ▸ Finset.mem_erase.mpr ⟨hvNeZ, Finset.mem_univ _⟩)
    obtain ⟨pA, hpA, hGetA⟩ := List.getElem_of_mem (hMemCyc uA (huSetEq ▸ Finset.mem_insert_self _ _))
    obtain ⟨pB, hpB, hGetB⟩ := List.getElem_of_mem (hMemCyc uB (huSetEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hpNe : pA ≠ pB := fun h => huNe (hGetA.symm.trans (by simp [h, hGetB]))
    -- Order `posLo < posHi` for the two neighbors of `z` on `cyc`
    let posLo : ℕ := min pA pB
    let posHi : ℕ := max pA pB
    have hLoLtHi : posLo < posHi := by dsimp [posLo, posHi]; omega
    have hHiLt : posHi < cyc.length := by dsimp [posHi]; omega
    have hLoInU : cyc[posLo]'(by omega) ∈ uSet := by
      dsimp only [posLo]; by_cases hLe : pA ≤ pB
      · simp [Nat.min_eq_left hLe, hGetA, huSetEq]
      · simp [Nat.min_eq_right (le_of_not_ge hLe), hGetB, huSetEq]
    have hHiInU : cyc[posHi]'hHiLt ∈ uSet := by
      dsimp only [posHi]; by_cases hLe : pA ≤ pB
      · simp [Nat.max_eq_right hLe, hGetB, huSetEq]
      · simp [Nat.max_eq_left (le_of_not_ge hLe), hGetA, huSetEq]
    have hStart : cyc[0]'(by omega) = x :=
      isSimplePath_head_getElem ⟨isSimpleCycle_to_path hAnc.1, hAnc.2.1, hAnc.2.2⟩ (by omega)
    have hStop : cyc[cyc.length - 1]'(by omega) = y :=
      isSimplePath_end_getElem ⟨isSimpleCycle_to_path hAnc.1, hAnc.2.1, hAnc.2.2⟩ (by omega)
    have hLoPos : 0 < posLo := by
      by_contra hLe; have hZ : posLo = 0 := by omega
      have hEq : cyc[posLo]'(by omega) = x := by rw [← hStart]; congr 1
      exact hxNotU (hEq ▸ hLoInU)
    have hHiLtEnd : posHi + 1 < cyc.length := by
      by_contra hGe; have hE : posHi = cyc.length - 1 := by omega
      have hEq : cyc[posHi]'hHiLt = y := by rw [← hStop]; congr 1
      exact hyNotU (hEq ▸ hHiInU)
    -- `2 ≤ posHi - posLo` (otherwise replacing edge `cyc[posLo] - cyc[posHi]` by `z` lengthens `cyc`!)
    have hGapGe : 2 ≤ posHi - posLo := by
      have hAdjL : G.Adj (cyc[posLo]'(by omega)) z := SimpleGraph.Adj.symm ((SimpleGraph.mem_neighborFinset _ _ _).mp hLoInU)
      have hAdjH : G.Adj (cyc[posHi]'hHiLt) z := SimpleGraph.Adj.symm ((SimpleGraph.mem_neighborFinset _ _ _).mp hHiInU)
      have hTh : IsThroughPath G {z} (cyc[posLo]'(by omega)) (cyc[posHi]'hHiLt)
          ([cyc[posLo]'(by omega)] ++ [z] ++ [cyc[posHi]'hHiLt]) := by
        refine isThroughPath_of_inner_path ?_ ?_ ?_ hAdjL hAdjH
          ⟨isSimplePath_singleton G z, fun _ hw => by simp [List.mem_singleton.mp hw]⟩ rfl rfl
        · intro hEq; have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hEq; omega
        · intro hIn; exact hzNotCyc ((Finset.mem_singleton.mp hIn) ▸ List.getElem_mem (by omega))
        · intro hIn; exact hzNotCyc ((Finset.mem_singleton.mp hIn) ▸ List.getElem_mem hHiLt)
      have hDisjZ : Disjoint ({z} : Finset V) cyc.toFinset := by
        rw [Finset.disjoint_singleton_left, List.mem_toFinset]; exact hzNotCyc
      have hLB := linear_dist_ge_through_of_longest_anchored hAnc hMax hDisjZ
        (posA := ⟨posLo, by omega⟩) (posB := ⟨posHi, hHiLt⟩) hLoLtHi hTh
      simp at hLB; exact hLB
    -- Define `pR = cyc[posLo + 1]`, `qR = cyc[posHi - 1]`, `sQ = cyc[posLo - 1]`, `tQ = cyc[posHi + 1]`
    let pR := cyc[posLo + 1]'(by omega)
    let qR := cyc[posHi - 1]'(by omega)
    let sQ := cyc[posLo - 1]'(by omega)
    let tQ := cyc[posHi + 1]'hHiLtEnd
    -- Prove `¬ G.Adj pR tQ` via `splice_rev_then_singleton_absurd` on `cyc.reverse`!
    have hNoEdgePT : ¬ G.Adj pR tQ := by
      intro hAdjPT
      have hMaxRev : ∀ other : List V, IsAnchoredCycle G y x other → other.length ≤ cyc.reverse.length := by
        intro other hO
        rw [List.length_reverse]
        have := hMax other.reverse (isAnchoredCycle_reverse hO)
        simpa using this
      have hzNotRev : z ∉ cyc.reverse := fun h => hzNotCyc (List.mem_reverse.mp h)
      let rLo := cyc.length - 1 - (posHi + 1)
      let rHi := cyc.length - 1 - (posLo + 1)
      have hRLoLtHi : rLo < rHi := by dsimp [rLo, rHi]; omega
      have hRHiSucc : rHi + 1 < cyc.reverse.length := by rw [List.length_reverse]; dsimp [rHi]; omega
      have hRevGet : ∀ (k : ℕ) (hk : k < cyc.length),
          cyc.reverse[cyc.length - 1 - k]'(by rw [List.length_reverse]; omega) = cyc[k]'hk := by
        intro k hk
        rw [List.getElem_reverse]
        congr 1; omega
      have hAdjLH : G.Adj (cyc.reverse[rLo]'(by rw [List.length_reverse]; dsimp [rLo]; omega))
          (cyc.reverse[rHi]'(by rw [List.length_reverse]; dsimp [rHi]; omega)) := by
        dsimp only [rLo, rHi]
        rw [hRevGet (posHi + 1) hHiLtEnd, hRevGet (posLo + 1) (by omega)]
        exact SimpleGraph.Adj.symm hAdjPT
      have hAdjLoZ : G.Adj (cyc.reverse[rLo + 1]'(by rw [List.length_reverse]; dsimp [rLo]; omega)) z := by
        have hIdx : rLo + 1 = cyc.length - 1 - posHi := by dsimp [rLo]; omega
        simp only [hIdx, hRevGet posHi hHiLt]
        exact SimpleGraph.Adj.symm ((G.mem_neighborFinset z _).mp hHiInU)
      have hAdjZHi : G.Adj z (cyc.reverse[rHi + 1]'hRHiSucc) := by
        have hIdx : rHi + 1 = cyc.length - 1 - posLo := by dsimp [rHi]; omega
        simp only [hIdx, hRevGet posLo (by omega)]
        exact (G.mem_neighborFinset z _).mp hLoInU
      exact splice_rev_then_singleton_absurd (SimpleGraph.Adj.symm hAdjXY) (isAnchoredCycle_reverse hAnc)
        hMaxRev hzNotRev hRLoLtHi hRHiSucc hAdjLH hAdjLoZ hAdjZHi
    -- Prove `¬ G.Adj qR sQ` via `splice_rev_then_singleton_absurd` directly on `cyc`!
    have hNoEdgeQS : ¬ G.Adj qR sQ := by
      intro hAdjQS
      have hAdjLoZ : G.Adj (cyc[(posLo - 1) + 1]'(by omega)) z := by
        have hS : posLo - 1 + 1 = posLo := by omega
        simp only [hS]; exact SimpleGraph.Adj.symm ((G.mem_neighborFinset z _).mp hLoInU)
      have hAdjZHi : G.Adj z (cyc[(posHi - 1) + 1]'(by omega)) := by
        have hS : posHi - 1 + 1 = posHi := by omega
        simp only [hS]; exact (G.mem_neighborFinset z _).mp hHiInU
      exact splice_rev_then_singleton_absurd hAdjXY hAnc hMax hzNotCyc (kLo := posLo - 1)
        (kHi := posHi - 1) (by omega) (by omega) (SimpleGraph.Adj.symm hAdjQS) hAdjLoZ hAdjZHi
    -- Count degrees on `allExc = Finset.univ \ {x, y, z}`:
    -- `uSet ⊆ allExc`, `pR ∈ allExc \ uSet`, `qR ∈ allExc \ uSet`.
    -- `uSet` has 2 vertices of degree `≤ n - 1`; every other vertex has degree `≤ n - 2`;
    -- and `{pR, qR}` reduces the total by 2 (either 2 distinct vertices each `≤ n - 3`, or `pR = qR` with degree `≤ n - 4`)!
    let allExc : Finset V := (Finset.univ : Finset V) \ {x, y, z}
    have hCardAll : allExc.card = Fintype.card V - 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have hTri : ({x, y, z} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
      rw [hTri]
    have hUSubAll : uSet ⊆ allExc := by
      intro v hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (hEqX | hEqY | hEqZ)
      · exact hxNotU (hEqX ▸ hv)
      · exact hyNotU (hEqY ▸ hv)
      · exact G.loopless.irrefl z (hEqZ ▸ (G.mem_neighborFinset z v).mp hv)
    have hInAllOfInner : ∀ (j : ℕ) (hj : j < cyc.length), 0 < j → j + 1 < cyc.length →
        cyc[j]'hj ∈ allExc := by
      intro j hj hLo hHi
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (hX | hY | hZ)
      · have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp (hX.trans hStart.symm); omega
      · have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp (hY.trans hStop.symm); omega
      · exact hzNotCyc (hZ ▸ List.getElem_mem hj)
    have hNotUOfBetween : ∀ (j : ℕ) (hj : j < cyc.length), posLo < j → j < posHi →
        cyc[j]'hj ∉ uSet := by
      intro j hj hLo hHi hInU
      have hEq : cyc[j]'hj = cyc[posLo]'(by omega) ∨ cyc[j]'hj = cyc[posHi]'hHiLt := by
        have hPairEq : uSet = {cyc[posLo]'(by omega), cyc[posHi]'hHiLt} := by
          have hSub : ({cyc[posLo]'(by omega), cyc[posHi]'hHiLt} : Finset V) ⊆ uSet := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
          have hNeLH : cyc[posLo]'(by omega) ≠ cyc[posHi]'hHiLt := fun hEq => by
            have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hEq; omega
          exact (Finset.eq_of_subset_of_card_le hSub (by rw [Finset.card_pair hNeLH, hUCardEq])).symm
        rw [hPairEq] at hInU
        simpa using hInU
      rcases hEq with hL | hH
      · have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hL; omega
      · have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hH; omega
    have hpRIn : pR ∈ allExc \ uSet := Finset.mem_sdiff.mpr
      ⟨hInAllOfInner (posLo + 1) (by omega) (by omega) (by omega), hNotUOfBetween (posLo + 1) (by omega) (by omega) (by omega)⟩
    have hqRIn : qR ∈ allExc \ uSet := Finset.mem_sdiff.mpr
      ⟨hInAllOfInner (posHi - 1) (by omega) (by omega) (by omega), hNotUOfBetween (posHi - 1) (by omega) (by omega) (by omega)⟩
    have hDegLeAny : ∀ v ∈ allExc, G.degree v ≤ Fintype.card V - 1 := fun v _ => by
      rw [← G.card_neighborFinset_eq_degree]
      have hSub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw => by
        have hAdj := (G.mem_neighborFinset v w).mp hw
        exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl v (h ▸ hAdj), Finset.mem_univ _⟩
      have := Finset.card_le_card hSub
      rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at this
    have hDegLeNonU : ∀ v ∈ allExc \ uSet, G.degree v ≤ Fintype.card V - 2 := by
      intro v hv
      rw [Finset.mem_sdiff] at hv
      have hvNeZ : v ≠ z := fun h => (Finset.mem_sdiff.mp hv.1).2 (by simp [h])
      rw [← G.card_neighborFinset_eq_degree]
      have hSub : G.neighborFinset v ⊆ Finset.univ \ {v, z} := fun w hw => by
        have hAdj := (G.mem_neighborFinset v w).mp hw
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hIn => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
        rcases hIn with hEqV | hEqZ
        · exact G.loopless.irrefl v (hEqV ▸ hAdj)
        · exact hv.2 ((G.mem_neighborFinset z v).mpr (SimpleGraph.Adj.symm (hEqZ ▸ hAdj)))
      have hLe := Finset.card_le_card hSub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hvNeZ] at hLe
      exact hLe
    -- Split `allExc = uSet ∪ (allExc \ uSet)`
    have hSplitU : ∑ v ∈ allExc, G.degree v = (∑ v ∈ uSet, G.degree v) + ∑ v ∈ allExc \ uSet, G.degree v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hUSubAll]
    have hSumU : ∑ v ∈ uSet, G.degree v ≤ 2 * (Fintype.card V - 1) := by
      calc
        ∑ v ∈ uSet, G.degree v ≤ ∑ _v ∈ uSet, (Fintype.card V - 1) :=
          Finset.sum_le_sum fun v hv => hDegLeAny v (hUSubAll hv)
        _ = 2 * (Fintype.card V - 1) := by rw [Finset.sum_const, smul_eq_mul, hUCardEq]
    have hNonUCard : (allExc \ uSet).card = Fintype.card V - 5 := by
      rw [Finset.card_sdiff_of_subset hUSubAll, hCardAll, hUCardEq]; omega
    have hSumNonU : ∑ v ∈ allExc \ uSet, G.degree v + 2 ≤ (allExc \ uSet).card * (Fintype.card V - 2) := by
      have hpNeZ : pR ≠ z := fun h => hzNotCyc (h ▸ List.getElem_mem (by omega))
      have hqNeZ : qR ≠ z := fun h => hzNotCyc (h ▸ List.getElem_mem (by omega))
      have htNeZ : tQ ≠ z := fun h => hzNotCyc (h ▸ List.getElem_mem hHiLtEnd)
      have hsNeZ : sQ ≠ z := fun h => hzNotCyc (h ▸ List.getElem_mem (by omega))
      have hpNeT : pR ≠ tQ := fun hEq => by have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hEq; omega
      have hqNeS : qR ≠ sQ := fun hEq => by have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hEq; omega
      have hsNeT : sQ ≠ tQ := fun hEq => by have := (List.Nodup.getElem_inj_iff hAnc.1.2.1).mp hEq; omega
      by_cases hpEqQ : pR = qR
      · -- `pR = qR`: misses 4 distinct vertices `{pR, z, sQ, tQ}`, so `G.degree pR ≤ n - 4`!
        have hpDeg : G.degree pR ≤ Fintype.card V - 4 := by
          rw [← G.card_neighborFinset_eq_degree]
          have hSub : G.neighborFinset pR ⊆ Finset.univ \ {pR, z, sQ, tQ} := fun w hw => by
            have hAdj := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hIn => ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
            rcases hIn with rfl | rfl | rfl | rfl
            · exact G.loopless.irrefl pR hAdj
            · exact (Finset.mem_sdiff.mp hpRIn).2 ((SimpleGraph.mem_neighborFinset _ _ _).mpr (SimpleGraph.Adj.symm hAdj))
            · exact hNoEdgeQS (hpEqQ ▸ hAdj)
            · exact hNoEdgePT hAdj
          have hQuad : ({pR, z, sQ, tQ} : Finset V).card = 4 := by
            have hpNeS : pR ≠ sQ := hpEqQ.symm ▸ hqNeS
            rw [Finset.card_insert_of_notMem (by simp [hpNeZ, hpNeS, hpNeT]),
              Finset.card_insert_of_notMem (by simp [hsNeZ.symm, htNeZ.symm]),
              Finset.card_pair hsNeT]
          have hLe := Finset.card_le_card hSub
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hQuad] at hLe
          exact hLe
        have hEraseSum := Finset.add_sum_erase (s := allExc \ uSet) (f := fun v => G.degree v) hpRIn
        have hRestLe : ∑ v ∈ (allExc \ uSet).erase pR, G.degree v ≤
            ((allExc \ uSet).card - 1) * (Fintype.card V - 2) := by
          calc
            _ ≤ ∑ _v ∈ (allExc \ uSet).erase pR, (Fintype.card V - 2) :=
              Finset.sum_le_sum fun v hv => hDegLeNonU v (Finset.mem_of_mem_erase hv)
            _ = ((allExc \ uSet).card - 1) * (Fintype.card V - 2) := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hpRIn]
        have hNonUPos : 1 ≤ (allExc \ uSet).card := Finset.card_pos.mpr ⟨pR, hpRIn⟩
        have hCardShift : (allExc \ uSet).card * (Fintype.card V - 2) =
            ((allExc \ uSet).card - 1) * (Fintype.card V - 2) + (Fintype.card V - 2) := by
          have : (allExc \ uSet).card = ((allExc \ uSet).card - 1) + 1 := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mul, one_mul]
        omega
      · -- `pR ≠ qR`: `G.degree pR ≤ n - 3` and `G.degree qR ≤ n - 3`!
        have hpDeg : G.degree pR ≤ Fintype.card V - 3 := by
          rw [← G.card_neighborFinset_eq_degree]
          have hSub : G.neighborFinset pR ⊆ Finset.univ \ {pR, z, tQ} := fun w hw => by
            have hAdj := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hIn => ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
            rcases hIn with rfl | rfl | rfl
            · exact G.loopless.irrefl pR hAdj
            · exact (Finset.mem_sdiff.mp hpRIn).2 ((SimpleGraph.mem_neighborFinset _ _ _).mpr (SimpleGraph.Adj.symm hAdj))
            · exact hNoEdgePT hAdj
          have hTri : ({pR, z, tQ} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hpNeZ, hpNeT]), Finset.card_pair htNeZ.symm]
          have hLe := Finset.card_le_card hSub
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hTri] at hLe
          exact hLe
        have hqDeg : G.degree qR ≤ Fintype.card V - 3 := by
          rw [← G.card_neighborFinset_eq_degree]
          have hSub : G.neighborFinset qR ⊆ Finset.univ \ {qR, z, sQ} := fun w hw => by
            have hAdj := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hIn => ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
            rcases hIn with rfl | rfl | rfl
            · exact G.loopless.irrefl qR hAdj
            · exact (Finset.mem_sdiff.mp hqRIn).2 ((SimpleGraph.mem_neighborFinset _ _ _).mpr (SimpleGraph.Adj.symm hAdj))
            · exact hNoEdgeQS hAdj
          have hTri : ({qR, z, sQ} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hqNeZ, hqNeS]), Finset.card_pair hsNeZ.symm]
          have hLe := Finset.card_le_card hSub
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hTri] at hLe
          exact hLe
        have hPairSub : ({pR, qR} : Finset V) ⊆ allExc \ uSet := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> assumption
        have hSplitPQ : ∑ v ∈ allExc \ uSet, G.degree v =
            G.degree pR + G.degree qR + ∑ v ∈ (allExc \ uSet) \ {pR, qR}, G.degree v := by
          rw [← Finset.sum_pair (f := fun v => G.degree v) hpEqQ, ← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset hPairSub]
        have hRestCard : ((allExc \ uSet) \ {pR, qR}).card = (allExc \ uSet).card - 2 := by
          rw [Finset.card_sdiff_of_subset hPairSub, Finset.card_pair hpEqQ]
        have hRestLe : ∑ v ∈ (allExc \ uSet) \ {pR, qR}, G.degree v ≤
            ((allExc \ uSet).card - 2) * (Fintype.card V - 2) := by
          calc
            _ ≤ ∑ _v ∈ (allExc \ uSet) \ {pR, qR}, (Fintype.card V - 2) :=
              Finset.sum_le_sum fun v hv => hDegLeNonU v (Finset.mem_sdiff.mp hv).1
            _ = ((allExc \ uSet).card - 2) * (Fintype.card V - 2) := by
              rw [Finset.sum_const, smul_eq_mul, hRestCard]
        have hNonUGePair : 2 ≤ (allExc \ uSet).card := by
          have := Finset.card_le_card hPairSub; rw [Finset.card_pair hpEqQ] at this; exact this
        have hCardShift : (allExc \ uSet).card * (Fintype.card V - 2) =
            ((allExc \ uSet).card - 2) * (Fintype.card V - 2) + 2 * (Fintype.card V - 2) := by
          have : (allExc \ uSet).card = ((allExc \ uSet).card - 2) + 2 := by omega
          conv_lhs => rw [this]; rw [Nat.add_mul]
        omega
    -- Combine `hSumU` and `hSumNonU` with `hNonUCard` to contradict `hTargetLt`!
    have hOrderGeSix : 6 ≤ Fintype.card V := by
      have : posHi + 1 < cyc.length := hHiLtEnd
      omega
    have hExpand : (Fintype.card V - 3) * (Fintype.card V - 2) =
        2 * (Fintype.card V - 2) + (Fintype.card V - 5) * (Fintype.card V - 2) := by
      rw [← Nat.add_mul]; congr 1; omega
    have hSumUShift : 2 * (Fintype.card V - 1) = 2 * (Fintype.card V - 2) + 2 := by omega
    rw [hNonUCard] at hSumNonU
    dsimp only [allExc] at hSplitU hSumNonU
    omega

/-- Mutual strong induction on `order = Fintype.card V` simultaneously proving:
1. Ma–Ning–Zhao `thm:24` (`avg_deg_path_except`) for all `4 ≤ order`, and
2. Fan's average-degree theorem (`fan_avg_deg_path`) for all `3 ≤ order`. -/
private theorem mutual_avg_deg_path (order : ℕ) :
    (∀ {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
      Fintype.card W = order → IsVertexConnected G 2 → 4 ≤ order →
      ∀ (x y z : W), x ≠ y → x ≠ z → y ≠ z →
        ∃ path : List W, IsSimplePathBetween G x y path ∧
          ∑ v ∈ ((Finset.univ : Finset W) \ {x, y, z}), G.degree v ≤
            (order - 3) * (path.length - 1)) ∧
    (∀ {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
      Fintype.card W = order → IsVertexConnected G 2 → 3 ≤ order →
      ∀ (x y : W), x ≠ y →
        ∃ path : List W, IsSimplePathBetween G x y path ∧
          ∑ v ∈ ((Finset.univ : Finset W) \ {x, y}), G.degree v ≤
            (order - 2) * (path.length - 1)) := by
  induction order using Nat.strong_induction_on with
  | _ order ih =>
    -- Part A: prove Ma–Ning–Zhao `thm:24` at order `order` (using `ih` only at strictly smaller orders!)
    have hBJ : ∀ {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
        Fintype.card W = order → IsVertexConnected G 2 → 4 ≤ order →
        ∀ (x y z : W), x ≠ y → x ≠ z → y ≠ z →
          ∃ path : List W, IsSimplePathBetween G x y path ∧
            ∑ v ∈ ((Finset.univ : Finset W) \ {x, y, z}), G.degree v ≤
              (order - 3) * (path.length - 1) := by
      intro W _ _ G _ hCard hBi hOrderGe x y z hxy hxz hyz
      classical
      let Gplus := addEdgeGraph G x y
      have hPlusBi : IsVertexConnected Gplus 2 := isVertexConnected_addEdgeGraph hBi
      have hAdjXY : Gplus.Adj x y := Or.inr ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩
      obtain ⟨cyc, hAnc, hMax⟩ := exists_longest_anchoredCycle hBi hxy
      have hDegSumEq : ∑ v ∈ (Finset.univ : Finset W) \ {x, y, z}, Gplus.degree v =
          ∑ v ∈ (Finset.univ : Finset W) \ {x, y, z}, G.degree v := by
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv
        exact degree_addEdgeGraph_of_ne (fun h => hv.2 (Or.inl h)) (fun h => hv.2 (Or.inr (Or.inl h)))
      by_cases hGood : ∑ v ∈ (Finset.univ : Finset W) \ {x, y, z}, Gplus.degree v ≤
          (order - 3) * (cyc.length - 1)
      · have hPathG := isSimplePathBetween_of_isAnchoredCycle hAnc
        exact ⟨cyc, hPathG, hDegSumEq ▸ hGood⟩
      · exfalso
        push Not at hGood
        rw [← hCard] at hGood
        have hCycGeThree : 3 ≤ cyc.length := hAnc.1.1
        by_cases hCycTri : cyc.length = 3
        · exact avg_deg_path_small_cycle_absurd hPlusBi hxy hxz hyz hAdjXY hMax hCycTri hGood
        · have hCycQuad : 4 ≤ cyc.length := by omega
          -- `Gplus - V(cyc)` must be nonempty (otherwise `cyc.length = order`, contradicting `Gplus.degree v ≤ order - 1`!)
          have hOutNe : (Finset.univ \ cyc.toFinset).Nonempty := by
            by_contra hEmp
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmp
            have hCL : cyc.toFinset.card = cyc.length := List.toFinset_card_of_nodup hAnc.1.2.1
            have hEqLen : cyc.length = Fintype.card W := by
              have hLeUpper : Fintype.card W ≤ cyc.length := by
                rw [← Finset.card_univ, ← hCL]; exact Finset.card_le_card hEmp
              have hLeLower : cyc.length ≤ Fintype.card W := by
                rw [← hCL]; exact Finset.card_le_univ _
              omega
            have hSumLe : ∑ v ∈ (Finset.univ : Finset W) \ {x, y, z}, Gplus.degree v ≤
                (Fintype.card W - 3) * (Fintype.card W - 1) := by
              have hCardExc : ((Finset.univ : Finset W) \ {x, y, z}).card = Fintype.card W - 3 := by
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                  Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
              calc
                _ ≤ ∑ _v ∈ (Finset.univ : Finset W) \ {x, y, z}, (Fintype.card W - 1) :=
                  Finset.sum_le_sum fun v _ => by
                    rw [← Gplus.card_neighborFinset_eq_degree]
                    have hSub : Gplus.neighborFinset v ⊆ Finset.univ.erase v := fun w hw => by
                      have hAdj := (Gplus.mem_neighborFinset v w).mp hw
                      exact Finset.mem_erase.mpr ⟨fun h => Gplus.loopless.irrefl v (h ▸ hAdj), Finset.mem_univ _⟩
                    have := Finset.card_le_card hSub
                    rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at this
                _ = (Fintype.card W - 3) * (Fintype.card W - 1) := by
                  rw [Finset.sum_const, smul_eq_mul, hCardExc]
            rw [hEqLen] at hGood; omega
          -- Package `ih` for strictly smaller graphs
          have hIHBJ : ∀ {U : Type u} [Fintype U] [DecidableEq U] (Gsub : SimpleGraph U) [DecidableRel Gsub.Adj],
              Fintype.card U < Fintype.card W → 4 ≤ Fintype.card U → IsVertexConnected Gsub 2 →
              ∀ a b c : U, a ≠ b → a ≠ c → b ≠ c →
                ∃ path : List U, IsSimplePathBetween Gsub a b path ∧
                  ∑ v ∈ ((Finset.univ : Finset U) \ {a, b, c}), Gsub.degree v ≤
                    (Fintype.card U - 3) * (path.length - 1) :=
            fun {U} _ _ Gsub _ hLt hGe hSubBi a b c hab hac hbc =>
              (ih (Fintype.card U) (hCard ▸ hLt)).1 Gsub rfl hSubBi hGe a b c hab hac hbc
          have hIHFan : ∀ {U : Type u} [Fintype U] [DecidableEq U] (Gsub : SimpleGraph U) [DecidableRel Gsub.Adj],
              Fintype.card U < Fintype.card W → 3 ≤ Fintype.card U → IsVertexConnected Gsub 2 →
              ∀ a b : U, a ≠ b →
                ∃ path : List U, IsSimplePathBetween Gsub a b path ∧
                  ∑ v ∈ ((Finset.univ : Finset U) \ {a, b}), Gsub.degree v ≤
                    (Fintype.card U - 2) * (path.length - 1) :=
            fun {U} _ _ Gsub _ hLt hGe hSubBi a b hab =>
              (ih (Fintype.card U) (hCard ▸ hLt)).2 Gsub rfl hSubBi hGe a b hab
          -- Case split on components of `Gplus - V(cyc)`!
          by_cases hNonBiComp : ∃ comp : Finset W,
              IsComponentOf Gplus (Finset.univ \ cyc.toFinset) comp ∧
              3 ≤ comp.card ∧ ¬ IsVertexConnectedSubgraph Gplus comp 2
          · obtain ⟨comp, hComp, hGeTri, hNotBi⟩ := hNonBiComp
            exact avg_deg_path_branch_nonbiconn hPlusBi hxy hxz hyz hAdjXY hAnc hMax hCycQuad hGood
              hComp hGeTri hNotBi hIHBJ hIHFan
          · push Not at hNonBiComp
            have hShapeAll : ∀ comp : Finset W, IsComponentOf Gplus (Finset.univ \ cyc.toFinset) comp →
                comp.card = 1 ∨ comp.card = 2 ∨ IsVertexConnectedSubgraph Gplus comp 2 := by
              intro comp hComp
              have hPos : 1 ≤ comp.card := Finset.card_pos.mpr hComp.2.1.1
              by_cases hSingleCard : comp.card = 1
              · exact Or.inl hSingleCard
              · by_cases hDoubleCard : comp.card = 2
                · exact Or.inr (Or.inl hDoubleCard)
                · exact Or.inr (Or.inr (hNonBiComp comp hComp (by omega)))
            by_cases hAvoidZ : ∃ comp : Finset W,
                IsComponentOf Gplus (Finset.univ \ cyc.toFinset) comp ∧ z ∉ comp
            · obtain ⟨comp, hComp, hzNot⟩ := hAvoidZ
              exact avg_deg_path_branch_avoiding hPlusBi hxy hxz hyz hAdjXY hAnc hMax hCycQuad hGood
                hComp hzNot (hShapeAll comp hComp) hIHBJ hIHFan
            · -- Every component of `Gplus - V(cyc)` contains `z`, so `comp = componentOf (univ \ cyc) z` is the UNIQUE component!
              push Not at hAvoidZ
              obtain ⟨seed, hSeed⟩ := hOutNe
              let comp := componentOf Gplus (Finset.univ \ cyc.toFinset) seed
              have hComp : IsComponentOf Gplus (Finset.univ \ cyc.toFinset) comp :=
                isComponentOf_componentOf hSeed
              have hzComp : z ∈ comp := hAvoidZ comp hComp
              have hCompEq : comp = Finset.univ \ cyc.toFinset := by
                refine Finset.Subset.antisymm hComp.1 fun w hw => ?_
                let compW := componentOf Gplus (Finset.univ \ cyc.toFinset) w
                have hCompW := isComponentOf_componentOf (G := Gplus) hw
                have hzW : z ∈ compW := hAvoidZ compW hCompW
                rcases isComponentOf_disjoint_or_eq hComp hCompW with hDisj | hEq
                · exact absurd hzW (Finset.disjoint_left.mp hDisj hzComp)
                · rw [hEq]; exact mem_componentOf_self hw
              rcases hShapeAll comp hComp with hCardUnit | hPairOrBi
              · -- `comp = {z}`, so `cyc.toFinset = univ.erase z`!
                have hCompZ : comp = {z} := by
                  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hCardUnit
                  have hzEq : z = u := Finset.mem_singleton.mp (hu ▸ hzComp)
                  exact hu.trans (by rw [hzEq])
                have hCycEq : cyc.toFinset = (Finset.univ : Finset W).erase z := by
                  ext v
                  have hEquiv : v ∈ Finset.univ \ cyc.toFinset ↔ v = z := by
                    rw [← hCompEq, hCompZ, Finset.mem_singleton]
                  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase] at hEquiv ⊢
                  tauto
                exact avg_deg_path_branch_unique_exc_single hPlusBi hxy hxz hyz hAdjXY hAnc hMax
                  hCycQuad hCycEq hGood
              · exact avg_deg_path_branch_unique_exc_multi hPlusBi hxy hxz hyz hAdjXY hAnc hMax
                  hCycQuad hGood hComp hCompEq hzComp hPairOrBi hIHBJ
    -- Part B: deduce Fan's average-degree theorem at the SAME order `order` from `hBJ`!
    refine ⟨hBJ, ?_⟩
    intro W _ _ G _ hCard hBi hOrderGe x y hxy
    classical
    by_cases hOrderTri : order = 3
    · -- Base case `order = 3`: triangle `x - w - y` has length 2 = `G.degree w`!
      have hRemCard : ((Finset.univ : Finset W) \ {x, y}).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hxy]
        omega
      obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp hRemCard
      have hwMem : w ∈ (Finset.univ : Finset W) \ {x, y} := hwEq ▸ Finset.mem_singleton_self w
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hwMem
      have hwx : w ≠ x := fun h => hwMem.2 (Or.inl h)
      have hwy : w ≠ y := fun h => hwMem.2 (Or.inr h)
      have hAllV : (Finset.univ : Finset W) = {x, y, w} := by
        ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases hv : v ∈ ({x, y} : Finset W)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv; tauto
        · have hvRem : v ∈ (Finset.univ : Finset W) \ {x, y} := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
          rw [hwEq, Finset.mem_singleton] at hvRem; exact Or.inr (Or.inr hvRem)
      have hwDegGe : 2 ≤ G.degree w := min_deg_ge_of_isVertexConnected hBi w
      have hwNbrSub : G.neighborFinset w ⊆ {x, y} := by
        intro v hv
        have hAdj := (G.mem_neighborFinset w v).mp hv
        have hvNeW : v ≠ w := fun h => G.loopless.irrefl w (h ▸ hAdj)
        have hvAll : v ∈ ({x, y, w} : Finset W) := hAllV ▸ Finset.mem_univ v
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvAll ⊢
        tauto
      have hwNbrEq : G.neighborFinset w = {x, y} :=
        Finset.eq_of_subset_of_card_le hwNbrSub (by rw [Finset.card_pair hxy, SimpleGraph.card_neighborFinset_eq_degree]; exact hwDegGe)
      have hAdjXW : G.Adj x w := SimpleGraph.Adj.symm ((SimpleGraph.mem_neighborFinset _ _ _).mp (hwNbrEq ▸ Finset.mem_insert_self _ _))
      have hAdjWY : G.Adj w y := (SimpleGraph.mem_neighborFinset _ _ _).mp (hwNbrEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hTriPath : IsSimplePathBetween G x y [x, w, y] := by
        refine ⟨⟨by simp, by simp [hwx.symm, hxy, hwy], fun idx hIdx => ?_⟩, rfl, rfl⟩
        simp only [List.length_cons, List.length_nil] at hIdx
        have : idx = 0 ∨ idx = 1 := by omega
        rcases this with rfl | rfl
        · exact hAdjXW
        · exact hAdjWY
      refine ⟨[x, w, y], hTriPath, ?_⟩
      rw [hwEq, Finset.sum_singleton, ← G.card_neighborFinset_eq_degree, hwNbrEq, Finset.card_pair hxy]
      simp [hOrderTri]
    · -- Inductive case `4 ≤ order`: pick `z ∈ univ \ {x, y}` minimizing `G.degree z`, apply `hBJ` at the SAME `order`!
      have hOrderQuad : 4 ≤ order := by omega
      let rem := (Finset.univ : Finset W) \ {x, y}
      have hRemCard : rem.card = order - 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_pair hxy, hCard]
      have hRemNe : rem.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨z, hzRem, hzMin⟩ := Finset.exists_min_image rem (fun v => G.degree v) hRemNe
      have hxz : x ≠ z := fun h => (Finset.mem_sdiff.mp hzRem).2 (h ▸ Finset.mem_insert_self _ _)
      have hyz : y ≠ z := fun h => (Finset.mem_sdiff.mp hzRem).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      obtain ⟨path, hPath, hBoundZ⟩ := hBJ G hCard hBi hOrderQuad x y z hxy hxz hyz
      have hEraseEq : (Finset.univ : Finset W) \ {x, y, z} = rem.erase z := by
        ext v; simp only [rem, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hMinMul : (order - 2) * G.degree z ≤ ∑ v ∈ rem, G.degree v := by
        calc
          (order - 2) * G.degree z = ∑ _v ∈ rem, G.degree z := by
            rw [Finset.sum_const, smul_eq_mul, hRemCard]
          _ ≤ ∑ v ∈ rem, G.degree v := Finset.sum_le_sum fun v hv => hzMin v hv
      have hSplitZ : G.degree z + ∑ v ∈ rem.erase z, G.degree v = ∑ v ∈ rem, G.degree v :=
        Finset.add_sum_erase rem (fun v => G.degree v) hzRem
      rw [hEraseEq] at hBoundZ
      -- Combine `(order - 2) * d(z) ≤ S`, `d(z) + S' = S`, `S' ≤ (order - 3) * L` → `(order - 3) * S ≤ (order - 2) * S' ≤ (order - 2) * (order - 3) * L`!
      have hBoundA : (order - 3) * (∑ v ∈ rem, G.degree v) ≤ (order - 2) * (∑ v ∈ rem.erase z, G.degree v) := by
        have hSingleCard : 3 ≤ order := by omega
        have hDoubleCard : 2 ≤ order := by omega
        zify [hSingleCard, hDoubleCard] at hMinMul hSplitZ ⊢
        nlinarith
      have hBoundB : (order - 2) * (∑ v ∈ rem.erase z, G.degree v) ≤ (order - 3) * ((order - 2) * (path.length - 1)) := by
        have := Nat.mul_le_mul_left (order - 2) hBoundZ
        linarith
      exact ⟨path, hPath, Nat.le_of_mul_le_mul_left (le_trans hBoundA hBoundB) (by omega)⟩

/-- **Ma–Ning–Zhao Theorem (`thm:24`)**: in any `2`-connected graph `G` on `m ≥ 4` vertices with
distinct vertices `x, y, z`, there exists an `(x, y)`-path of edge-length `L = path.length - 1`
satisfying `∑ v ∈ univ \ {x, y, z}, G.degree v ≤ (m - 3) * L`. -/
theorem avg_deg_path_except {G : SimpleGraph V} [DecidableRel G.Adj]
    (hBi : IsVertexConnected G 2) (hOrder : 4 ≤ Fintype.card V)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ path : List V, IsSimplePathBetween G x y path ∧
      ∑ v ∈ (Finset.univ : Finset V) \ {x, y, z}, G.degree v ≤
        (Fintype.card V - 3) * (path.length - 1) :=
  (mutual_avg_deg_path (Fintype.card V)).1 G rfl hBi hOrder x y z hxy hxz hyz

/-- **Fan's Average-Degree Theorem**: in any `2`-connected graph `G` on `m ≥ 3` vertices with
distinct vertices `x, y`, there exists an `(x, y)`-path of edge-length `L = path.length - 1`
satisfying `∑ v ∈ univ \ {x, y}, G.degree v ≤ (m - 2) * L`. -/
theorem fan_avg_deg_path {G : SimpleGraph V} [DecidableRel G.Adj]
    (hBi : IsVertexConnected G 2) (hOrder : 3 ≤ Fintype.card V)
    {x y : V} (hxy : x ≠ y) :
    ∃ path : List V, IsSimplePathBetween G x y path ∧
      ∑ v ∈ (Finset.univ : Finset V) \ {x, y}, G.degree v ≤
        (Fintype.card V - 2) * (path.length - 1) :=
  (mutual_avg_deg_path (Fintype.card V)).2 G rfl hBi hOrder x y hxy

end MutualInduction

section EndBlockBounds

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **Ma–Ning–Zhao Theorem (`thm:25`)**: given a biconnected component `comp` of `G - V(cyc)`,
a maximum strong attachment `strongSet` of `comp` to `cyc`, an exception vertex `exc ∈ comp`,
and a strongly attached pair `(uA, uB)` in `strongSet`, there exists a `(uA, comp, uB)`-through-path
`path` satisfying
`∑ v ∈ comp.erase exc, G.degree v ≤ (comp.card - 1) * (path.length - 1) + (strongSet.card - 2) * (comp.card - 1) + |(N_C(comp) \ strongSet)|`. -/
theorem strong_pair_through_path_except {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {comp strongSet : Finset V} {exc uA uB : V}
    (hNodup : cyc.Nodup)
    (hComp : IsComponentOf G (Finset.univ \ cyc.toFinset) comp)
    (hBi : IsVertexConnectedSubgraph G comp 2)
    (hStrong : IsStrongAttachment G cyc comp strongSet)
    (hStrongMax : ∀ other : Finset V, IsStrongAttachment G cyc comp other → other.card ≤ strongSet.card)
    (huA : uA ∈ strongSet) (huB : uB ∈ strongSet)
    (hPair : IsStronglyAttached G comp uA uB)
    (hExc : exc ∈ comp) :
    ∃ path : List V, IsThroughPath G comp uA uB path ∧
      ∑ v ∈ comp.erase exc, G.degree v ≤
        (comp.card - 1) * (path.length - 1) +
        (strongSet.card - 2) * (comp.card - 1) +
        (openNeighborhood G comp cyc.toFinset \ strongSet).card := by
  classical
  have hDisjCompCyc : Disjoint comp cyc.toFinset :=
    Finset.disjoint_of_subset_left hComp.1 Finset.sdiff_disjoint
  have hStrongCyc : strongSet ⊆ cyc.toFinset :=
    Finset.Subset.trans hStrong.1 openNeighborhood_subset
  have huANeB : uA ≠ uB := hPair.1
  have huANotComp : uA ∉ comp := Finset.disjoint_right.mp hDisjCompCyc (hStrongCyc huA)
  have huBNotComp : uB ∉ comp := Finset.disjoint_right.mp hDisjCompCyc (hStrongCyc huB)
  have hCompCardGe : 3 ≤ comp.card := by have := hBi.1; omega
  let bridgeG := auxBridgeGraph G comp uA uB
  have hNoCut : comp.card = 1 ∨ ∀ w ∈ comp, IsConnectedSubgraph G (comp.erase w) := by
    right; intro w _
    simpa [Finset.sdiff_singleton_eq_erase] using hBi.2 {w} (by simp)
  have hBridgeBi : IsVertexConnected bridgeG 2 :=
    isVertexConnected_auxBridgeGraph huANeB huANotComp huBNotComp hComp.2.1 hNoCut
      (Or.inr hPair) (fun _ => hPair)
  have hBridgeCard : Fintype.card {v : V // v ∈ insert uA (insert uB comp)} = comp.card + 2 := by
    rw [Fintype.card_coe, Finset.card_insert_of_notMem (by simp [huANeB, huANotComp]),
      Finset.card_insert_of_notMem huBNotComp]
  let uAN : {v : V // v ∈ insert uA (insert uB comp)} := ⟨uA, Finset.mem_insert_self _ _⟩
  let uBN : {v : V // v ∈ insert uA (insert uB comp)} :=
    ⟨uB, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  let excN : {v : V // v ∈ insert uA (insert uB comp)} :=
    ⟨exc, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hExc)⟩
  have huANeExc : uA ≠ exc := fun h => huANotComp (h ▸ hExc)
  have huBNeExc : uB ≠ exc := fun h => huBNotComp (h ▸ hExc)
  obtain ⟨bPath, hbPath, hbSumLe⟩ := avg_deg_path_except hBridgeBi (by omega)
    (x := uAN) (y := uBN) (z := excN)
    (fun h => huANeB (congrArg Subtype.val h))
    (fun h => huANeExc (congrArg Subtype.val h))
    (fun h => huBNeExc (congrArg Subtype.val h))
  have hbLenGe : 3 ≤ bPath.length := by
    have hMinD : ∀ w ∈ (Finset.univ : Finset {v : V // v ∈ insert uA (insert uB comp)}) \ {uAN, uBN, excN},
        2 ≤ bridgeG.degree w := fun w _ => min_deg_ge_of_isVertexConnected hBridgeBi w
    have hCardIn : ((Finset.univ : Finset {v : V // v ∈ insert uA (insert uB comp)}) \ {uAN, uBN, excN}).card =
        comp.card - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hBridgeCard]
      have hTri : ({uAN, uBN, excN} : Finset {v : V // v ∈ insert uA (insert uB comp)}).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [uAN, uBN, excN, huANeB, huANeExc]),
          Finset.card_pair (fun h => huBNeExc (congrArg Subtype.val h))]
      rw [hTri]; omega
    have hGePair : (comp.card - 1) * 2 ≤
        ∑ w ∈ (Finset.univ : Finset {v : V // v ∈ insert uA (insert uB comp)}) \ {uAN, uBN, excN}, bridgeG.degree w := by
      calc
        (comp.card - 1) * 2 =
            ∑ _w ∈ (Finset.univ : Finset {v : V // v ∈ insert uA (insert uB comp)}) \ {uAN, uBN, excN}, 2 := by
          rw [Finset.sum_const, smul_eq_mul, hCardIn]
        _ ≤ _ := Finset.sum_le_sum hMinD
    have hSubEq : Fintype.card {v : V // v ∈ insert uA (insert uB comp)} - 3 = comp.card - 1 := by omega
    rw [hSubEq] at hbSumLe
    have := Nat.le_of_mul_le_mul_left (le_trans hGePair hbSumLe) (by omega)
    omega
  have hThrough := through_path_of_auxBridgeGraph huANeB hbPath hbLenGe
  have hBridgeSumId :
      (∑ w ∈ (Finset.univ : Finset {v : V // v ∈ insert uA (insert uB comp)}) \ {uAN, uBN, excN},
        bridgeG.degree w) + edgesBetween G (comp.erase exc) (cyc.toFinset \ {uA, uB}) =
      ∑ v ∈ comp.erase exc, G.degree v := by
    have hLHS : ∑ w ∈ (Finset.univ : Finset {v : V // v ∈ insert uA (insert uB comp)}) \ {uAN, uBN, excN},
        bridgeG.degree w = ∑ v ∈ comp.erase exc, degIn G (insert uA (insert uB comp)) v := by
      refine Finset.sum_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
        have hwNeExc : w.val ≠ exc := fun h => hw.2 (Or.inr (Or.inr (Subtype.ext h)))
        refine Finset.mem_erase.mpr ⟨hwNeExc, ?_⟩
        rcases Finset.mem_insert.mp w.property with hA | hR
        · exact absurd (Subtype.ext hA) (fun h => hw.2 (Or.inl h))
        · rcases Finset.mem_insert.mp hR with hB | hInC
          · exact absurd (Subtype.ext hB) (fun h => hw.2 (Or.inr (Or.inl h)))
          · exact hInC
      · intro _ _ _ _ hEq; exact Subtype.ext hEq
      · intro v hv
        rw [Finset.mem_erase] at hv
        refine ⟨⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv.2)⟩, ?_, rfl⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (hA | hB | hE)
        · have hEq : v = uA := congrArg Subtype.val hA; exact huANotComp (hEq ▸ hv.2)
        · have hEq : v = uB := congrArg Subtype.val hB; exact huBNotComp (hEq ▸ hv.2)
        · exact hv.1 (congrArg Subtype.val hE)
      · intro w hw
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
        have hwComp : w.val ∈ comp := by
          rcases Finset.mem_insert.mp w.property with hA | hR
          · exact absurd (Subtype.ext hA) (fun h => hw.2 (Or.inl h))
          · rcases Finset.mem_insert.mp hR with hB | hInC
            · exact absurd (Subtype.ext hB) (fun h => hw.2 (Or.inr (Or.inl h)))
            · exact hInC
        exact degree_auxBridgeGraph_inner G huANotComp huBNotComp hwComp
    rw [hLHS]
    unfold edgesBetween
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvComp : v ∈ comp := Finset.mem_of_mem_erase hv
    rw [← G.card_neighborFinset_eq_degree]
    unfold degIn
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext w
      simp only [Finset.mem_union, mem_neighborsIn, SimpleGraph.mem_neighborFinset,
        Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro (⟨_, hAdj⟩ | ⟨_, hAdj⟩) <;> exact hAdj
      · intro hAdj
        by_cases hwC : w ∈ comp
        · exact Or.inl ⟨Or.inr (Or.inr hwC), hAdj⟩
        · have hwCyc : w ∈ cyc.toFinset := by
            by_contra hwNotCyc
            exact hwC (hComp.2.2 v hvComp w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwNotCyc⟩) hAdj)
          by_cases hwA : w = uA
          · exact Or.inl ⟨Or.inl hwA, hAdj⟩
          · by_cases hwB : w = uB
            · exact Or.inl ⟨Or.inr (Or.inl hwB), hAdj⟩
            · exact Or.inr ⟨⟨hwCyc, by tauto⟩, hAdj⟩
    · rw [Finset.disjoint_left]
      intro w hwL hwR
      have hL := (mem_neighborsIn.mp hwL).1
      have hR := (mem_neighborsIn.mp hwR).1
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hR
      rcases Finset.mem_insert.mp hL with rfl | hRest
      · exact hR.2 (Or.inl rfl)
      · rcases Finset.mem_insert.mp hRest with rfl | hInC
        · exact hR.2 (Or.inr rfl)
        · exact Finset.disjoint_left.mp hDisjCompCyc hInC hR.1
  have hEdgesLe : edgesBetween G (comp.erase exc) (cyc.toFinset \ {uA, uB}) ≤
      (strongSet.card - 2) * (comp.card - 1) +
      (openNeighborhood G comp cyc.toFinset \ strongSet).card := by
    rw [edgesBetween_eq_sum_openNeighborhood]
    let strongRem := strongSet \ {uA, uB}
    let weakSet := openNeighborhood G comp cyc.toFinset \ strongSet
    have hNbrSub : openNeighborhood G (comp.erase exc) (cyc.toFinset \ {uA, uB}) ⊆
        strongRem ∪ weakSet := by
      intro w hw
      obtain ⟨hwCycRem, v, hvErase, hvAdj⟩ := mem_openNeighborhood.mp hw
      rw [Finset.mem_sdiff] at hwCycRem
      have hwNbr : w ∈ openNeighborhood G comp cyc.toFinset :=
        mem_openNeighborhood.mpr ⟨hwCycRem.1, v, Finset.mem_of_mem_erase hvErase, hvAdj⟩
      by_cases hwS : w ∈ strongSet
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwS, hwCycRem.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwNbr, hwS⟩)
    have hDisjSW : Disjoint strongRem weakSet :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.disjoint_sdiff
    have hSumLe :
        ∑ w ∈ openNeighborhood G (comp.erase exc) (cyc.toFinset \ {uA, uB}), degIn G (comp.erase exc) w ≤
        (∑ w ∈ strongRem, degIn G (comp.erase exc) w) + ∑ w ∈ weakSet, degIn G (comp.erase exc) w := by
      rw [← Finset.sum_union hDisjSW]
      exact Finset.sum_le_sum_of_subset hNbrSub
    have hStrongSum : ∑ w ∈ strongRem, degIn G (comp.erase exc) w ≤
        (strongSet.card - 2) * (comp.card - 1) := by
      have hPairSub : ({uA, uB} : Finset V) ⊆ strongSet := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have hRemCard : strongRem.card = strongSet.card - 2 := by
        dsimp only [strongRem]
        rw [Finset.card_sdiff_of_subset hPairSub, Finset.card_pair huANeB]
      calc
        ∑ w ∈ strongRem, degIn G (comp.erase exc) w ≤
            ∑ _w ∈ strongRem, (comp.card - 1) := Finset.sum_le_sum fun w _ => by
          unfold degIn
          have hSub : neighborsIn G (comp.erase exc) w ⊆ comp.erase exc := fun z hz => (mem_neighborsIn.mp hz).1
          exact le_trans (Finset.card_le_card hSub) (by rw [Finset.card_erase_of_mem hExc])
        _ = (strongSet.card - 2) * (comp.card - 1) := by
          rw [Finset.sum_const, smul_eq_mul, hRemCard]
    have hWeakSum : ∑ w ∈ weakSet, degIn G (comp.erase exc) w ≤ weakSet.card := by
      calc
        ∑ w ∈ weakSet, degIn G (comp.erase exc) w ≤ ∑ _w ∈ weakSet, 1 := Finset.sum_le_sum fun w hw => by
          have hUnit := weak_attachment_deg_eq_unit hNodup hStrong hStrongMax hw
          have hLe : degIn G (comp.erase exc) w ≤ degIn G comp w := by
            unfold degIn
            exact Finset.card_le_card fun z hz =>
              mem_neighborsIn.mpr ⟨Finset.mem_of_mem_erase (mem_neighborsIn.mp hz).1, (mem_neighborsIn.mp hz).2⟩
          omega
        _ = weakSet.card := by simp
    exact le_trans hSumLe (Nat.add_le_add hStrongSum hWeakSum)
  refine ⟨bPath.map Subtype.val, hThrough, ?_⟩
  rw [List.length_map]
  have hSubEq : Fintype.card {v : V // v ∈ insert uA (insert uB comp)} - 3 = comp.card - 1 := by omega
  rw [hSubEq] at hbSumLe
  omega

/-- Pure arithmetic closure for `biconnected_comp_avg_deg_cycle_bound` (`lem:43`). -/
private lemma endblock_cycle_bound_arith {width compOrd strongCnt weakCnt degBound cycLen sumLo : ℕ}
    (hWidth : 3 ≤ width) (hComp : width ≤ compOrd) (hStrong : width ≤ strongCnt)
    (hLoSum : width * ((compOrd - 1) * degBound) ≤
      (compOrd - 1) * sumLo + width * ((strongCnt - 2) * (compOrd - 1)) + width * weakCnt)
    (hCyc : sumLo + (strongCnt - width) * width + 2 * weakCnt ≤ cycLen) :
    width * degBound + 2 * width ≤ cycLen + width * width := by
  have hPos : 0 < compOrd - 1 := by omega
  have hMulCyc : (compOrd - 1) * sumLo + (compOrd - 1) * ((strongCnt - width) * width) +
      (compOrd - 1) * (2 * weakCnt) ≤ (compOrd - 1) * cycLen := by
    have := Nat.mul_le_mul_left (compOrd - 1) hCyc
    simpa [Nat.mul_add] using this
  have hWeakDom : width * weakCnt ≤ (compOrd - 1) * (2 * weakCnt) := by
    have hCoef : width ≤ (compOrd - 1) * 2 := by omega
    calc
      width * weakCnt ≤ ((compOrd - 1) * 2) * weakCnt := Nat.mul_le_mul_right weakCnt hCoef
      _ = (compOrd - 1) * (2 * weakCnt) := by ring
  have hStrongSplit : width * (strongCnt - 2) + 2 * width = (strongCnt - width) * width + width * width := by
    have hUnit : 1 ≤ compOrd := by omega
    have hSubStrong : 2 ≤ strongCnt := by omega
    zify [hSubStrong, hStrong]
    ring
  have hTargetMul : (compOrd - 1) * (width * degBound + 2 * width) ≤
      (compOrd - 1) * (cycLen + width * width) := by
    have hStrongMul : (compOrd - 1) * (width * (strongCnt - 2) + 2 * width) =
        (compOrd - 1) * ((strongCnt - width) * width + width * width) :=
      congrArg ((compOrd - 1) * ·) hStrongSplit
    linarith [hLoSum, hMulCyc, hWeakDom, hStrongMul]
  exact Nat.le_of_mul_le_mul_left hTargetMul hPos

/-- **Ma–Ning–Zhao Lemma `lem:43` (biconnected component case)**:
in a `width`-triple system `(G, cyc, comp)` with `3 ≤ width ≤ comp.card`, if `comp` is biconnected,
every distinct pair in `comp` has an internal path of vertex-count at least `width - 1` (edge-length
`≥ width - 2`), and every vertex of `comp.erase exc` has `G`-degree at least `degBound`, then
`width * degBound + 2 * width ≤ cyc.length + width * width` (i.e. `|C| ≥ width * (δ - width + 2)`). -/
theorem biconnected_comp_avg_deg_cycle_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {comp : Finset V} {width degBound : ℕ} {exc : V}
    (hSys : IsTripleSystem G cyc comp width) (hWidth : 3 ≤ width)
    (hBi : IsVertexConnectedSubgraph G comp 2) (hCard : width ≤ comp.card)
    (hDetour : ∀ a ∈ comp, ∀ b ∈ comp, a ≠ b →
      ∃ p : List V, PathInSubgraph G comp p ∧ p.head? = some a ∧ p.getLast? = some b ∧
        width - 1 ≤ p.length)
    (hExc : exc ∈ comp)
    (hDeg : ∀ v ∈ comp.erase exc, degBound ≤ G.degree v) :
    width * degBound + 2 * width ≤ cyc.length + width * width := by
  classical
  have hMatch := exists_indep_edges_to_cycle hSys hCard
  obtain ⟨strongSet, hStrong, hStrongGe, hStrongMax⟩ :=
    exists_max_strongAttachment hSys.1.1.2.1 (by omega) hMatch
  let idxs := sortedCycleIndices cyc strongSet
  have hStrongCyc : strongSet ⊆ cyc.toFinset :=
    Finset.Subset.trans hStrong.1 openNeighborhood_subset
  have hIdxsLen : idxs.length = strongSet.card :=
    sortedCycleIndices_length hSys.1.1.2.1 hStrongCyc
  have hPosLen : 0 < idxs.length := by omega
  have hDisjCompCyc : Disjoint comp cyc.toFinset :=
    Finset.disjoint_of_subset_left hSys.1.2.1.1 Finset.sdiff_disjoint
  let weakSet := openNeighborhood G comp cyc.toFinset \ strongSet
  have hDegSumGe : (comp.card - 1) * degBound ≤ ∑ v ∈ comp.erase exc, G.degree v := by
    calc
      (comp.card - 1) * degBound = ∑ _v ∈ comp.erase exc, degBound := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hExc]
      _ ≤ ∑ v ∈ comp.erase exc, G.degree v := Finset.sum_le_sum hDeg
  have hAvgPath : ∀ r : Fin idxs.length,
      ∃ path : List V,
        IsThroughPath G comp cyc[(idxs[r.val]).val]
          cyc[(idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val] path ∧
        (comp.card - 1) * degBound ≤
          (comp.card - 1) * (path.length - 1) +
          (strongSet.card - 2) * (comp.card - 1) + weakSet.card := by
    intro r
    have hPair := hStrong.2.2 r
    have huA : cyc[(idxs[r.val]).val] ∈ strongSet :=
      sortedCycleIndices_mem.mp (List.getElem_mem r.isLt)
    have huB : cyc[(idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val] ∈ strongSet :=
      sortedCycleIndices_mem.mp (List.getElem_mem (Nat.mod_lt _ hPosLen))
    obtain ⟨p, hpThrough, hpBound⟩ :=
      strong_pair_through_path_except hSys.1.1.2.1 hSys.1.2.1 hBi hStrong hStrongMax huA huB hPair hExc
    exact ⟨p, hpThrough, le_trans hDegSumGe hpBound⟩
  have hDetPath : ∀ r : Fin idxs.length,
      ∃ path : List V,
        IsThroughPath G comp cyc[(idxs[r.val]).val]
          cyc[(idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val] path ∧
        width ≤ path.length - 1 := by
    intro r
    obtain ⟨hNe, xA, hxAComp, xB, hxBComp, hxNe, hAdjA, hAdjB⟩ := hStrong.2.2 r
    obtain ⟨innerP, hInnerSub, hInnerH, hInnerE, hInnerLen⟩ := hDetour xA hxAComp xB hxBComp hxNe
    have huA : cyc[(idxs[r.val]).val] ∉ comp :=
      Finset.disjoint_right.mp hDisjCompCyc (List.mem_toFinset.mpr (List.getElem_mem (idxs[r.val]).isLt))
    have huB : cyc[(idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val] ∉ comp :=
      Finset.disjoint_right.mp hDisjCompCyc
        (List.mem_toFinset.mpr (List.getElem_mem (idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).isLt))
    refine ⟨[cyc[(idxs[r.val]).val]] ++ innerP ++
        [cyc[(idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ hPosLen)).val]],
      isThroughPath_of_inner_path hNe huA huB hAdjA hAdjB hInnerSub hInnerH hInnerE, ?_⟩
    simp only [List.length_append, List.length_singleton]
    omega
  let segLen : Fin idxs.length → ℕ := fun r =>
    if r.val < width then (hAvgPath r).choose.length - 1 else width
  have hCycBound := cycle_len_ge_sum_through_add_weak hSys.1 hStrong (segLen := segLen) (by
    intro r
    dsimp only [segLen]
    split_ifs with hLt
    · exact ⟨(hAvgPath r).choose, (hAvgPath r).choose_spec.1, le_refl _⟩
    · exact hDetPath r)
  let loSet := (Finset.univ : Finset (Fin idxs.length)).filter (fun r => r.val < width)
  let hiSet := (Finset.univ : Finset (Fin idxs.length)).filter (fun r => ¬ r.val < width)
  have hSplitSum : ∑ r : Fin idxs.length, segLen r =
      (∑ r ∈ loSet, segLen r) + ∑ r ∈ hiSet, segLen r := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin idxs.length => r.val < width)]
  have hLoCard : loSet.card = width := by
    have hBij : loSet.card = (Finset.univ : Finset (Fin width)).card := by
      refine Finset.card_bij (fun r hr => (⟨r.val, (Finset.mem_filter.mp hr).2⟩ : Fin width))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro rA _ rB _ hEq; exact Fin.ext (by simpa using congrArg Fin.val hEq)
      · intro j _
        exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
    simpa using hBij
  have hHiCard : hiSet.card = strongSet.card - width := by
    have hTotal := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin idxs.length)))
      (p := fun r : Fin idxs.length => r.val < width)
    simp only [Finset.card_univ, Fintype.card_fin] at hTotal
    change loSet.card + hiSet.card = idxs.length at hTotal
    omega
  have hHiSum : ∑ r ∈ hiSet, segLen r = (strongSet.card - width) * width := by
    have hCon : ∀ r ∈ hiSet, segLen r = width := fun r hr => by
      dsimp only [segLen]
      rw [ite_eq_right (Finset.mem_filter.mp hr).2]
    rw [Finset.sum_congr rfl hCon, Finset.sum_const, smul_eq_mul, hHiCard]
  have hLoSum : width * ((comp.card - 1) * degBound) ≤
      (comp.card - 1) * (∑ r ∈ loSet, segLen r) +
      width * ((strongSet.card - 2) * (comp.card - 1)) + width * weakSet.card := by
    have hPerLo : ∀ r ∈ loSet, (comp.card - 1) * degBound ≤
        (comp.card - 1) * segLen r + (strongSet.card - 2) * (comp.card - 1) + weakSet.card := by
      intro r hr
      have hLt := (Finset.mem_filter.mp hr).2
      have hEqSeg : segLen r = (hAvgPath r).choose.length - 1 := by
        dsimp only [segLen]; rw [ite_eq_left hLt]
      rw [hEqSeg]
      exact (hAvgPath r).choose_spec.2
    have hSum := Finset.sum_le_sum hPerLo
    rw [Finset.sum_const, smul_eq_mul, hLoCard, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, Finset.sum_const, smul_eq_mul, hLoCard] at hSum
    exact hSum
  rw [hSplitSum, hHiSum] at hCycBound
  exact endblock_cycle_bound_arith hWidth hCard hStrongGe hLoSum hCycBound

/-- Contraction of `comp \ blkInner` onto `cutV` on the same vertex type `V`, keeping all edges
inside `insert cutV blkInner ∪ cyc.toFinset` and adding contracted edges `(cutV, c)` whenever
`c ∈ cyc.toFinset` has a neighbor in `comp \ blkInner` (vertices outside `insert cutV blkInner ∪ cyc.toFinset`
become isolated). Used to reduce the end-block case of `lem:43` to `biconnected_comp_avg_deg_cycle_bound`. -/
def contractEndBlockGraph (G : SimpleGraph V) (cyc : List V) (comp : Finset V)
    (cutV : V) (blkInner : Finset V) : SimpleGraph V where
  Adj u v :=
    u ≠ v ∧
    ((u ∈ insert cutV blkInner ∪ cyc.toFinset ∧ v ∈ insert cutV blkInner ∪ cyc.toFinset ∧ G.Adj u v) ∨
     (u = cutV ∧ v ∈ cyc.toFinset ∧ ∃ r ∈ comp \ blkInner, G.Adj r v) ∨
     (v = cutV ∧ u ∈ cyc.toFinset ∧ ∃ r ∈ comp \ blkInner, G.Adj r u))
  symm := ⟨by
    intro u v ⟨hNe, hDisj⟩
    refine ⟨hNe.symm, ?_⟩
    rcases hDisj with ⟨hu, hv, hAdj⟩ | hL | hR
    · exact Or.inl ⟨hv, hu, SimpleGraph.Adj.symm hAdj⟩
    · exact Or.inr (Or.inr hL)
    · exact Or.inr (Or.inl hR)⟩
  loopless := ⟨fun _ ⟨hNe, _⟩ => hNe rfl⟩

/-- Lifting a through-path in `contractEndBlockGraph` (anchored on `cyc`, internally inside
`insert cutV blkInner`) to a through-path in `G` (internally inside `comp`) of at least the same length. -/
private lemma lift_through_of_contractEndBlock {G : SimpleGraph V}
    {cyc : List V} {comp : Finset V} {cutV : V} {blkInner : Finset V}
    (hComp : IsComponentOf G (Finset.univ \ cyc.toFinset) comp)
    (hEnd : IsEndBlock G comp cutV blkInner)
    {uA uB : V} (huA : uA ∈ cyc.toFinset) (huB : uB ∈ cyc.toFinset)
    {path : List V}
    (hPath : IsThroughPath (contractEndBlockGraph G cyc comp cutV blkInner) (insert cutV blkInner) uA uB path) :
    ∃ lifted : List V, IsThroughPath G comp uA uB lifted ∧ path.length ≤ lifted.length := by
  let blk := insert cutV blkInner
  let rest := comp \ blkInner
  have hCutNotBlk : cutV ∉ blkInner := fun h => (Finset.mem_erase.mp (hEnd.2.1 h)).1 rfl
  have hCutRest : cutV ∈ rest := Finset.mem_sdiff.mpr ⟨hEnd.1, hCutNotBlk⟩
  have hRestConn : IsConnectedSubgraph G rest :=
    isConnectedSubgraph_sdiff_cut_component hComp.2.1 hEnd.1 hEnd.2.2.1
  have hDisjCompCyc : Disjoint comp cyc.toFinset :=
    Finset.disjoint_of_subset_left hComp.1 Finset.sdiff_disjoint
  have hBlkSubComp : blk ⊆ comp := by
    intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwIn
    · exact hEnd.1
    · exact Finset.mem_of_mem_erase (hEnd.2.1 hwIn)
  have hDisjBlkCyc : Disjoint blk cyc.toFinset := Finset.disjoint_of_subset_left hBlkSubComp hDisjCompCyc
  have hRestSubComp : rest ⊆ comp := Finset.sdiff_subset
  have hLenGe : 3 ≤ path.length := hPath.2.2.1
  have hStart : path[0]'(by omega) = uA := isSimplePath_head_getElem hPath.1 (by omega)
  have hStop : path[path.length - 1]'(by omega) = uB := isSimplePath_end_getElem hPath.1 (by omega)
  -- Helper: every internal edge (index `1 ≤ idx` and `idx + 2 < path.length`) is a true `G`-edge!
  have hInnerEdge : ∀ (idx : ℕ) (hLo : 0 < idx) (hHi : idx + 2 < path.length),
      G.Adj (path[idx]'(by omega)) (path[idx + 1]'(by omega)) := by
    intro idx hLo hHi
    have hAdj := hPath.1.1.2.2 idx (by omega)
    have hMemL : path[idx]'(by omega) ∈ blk := hPath.2.2.2 idx hLo (by omega)
    have hMemR : path[idx + 1]'(by omega) ∈ blk := hPath.2.2.2 (idx + 1) (by omega) hHi
    rcases hAdj.2 with ⟨_, _, hG⟩ | ⟨_, hC, _⟩ | ⟨_, hC, _⟩
    · exact hG
    · exact absurd hC (Finset.disjoint_left.mp hDisjBlkCyc hMemR)
    · exact absurd hC (Finset.disjoint_left.mp hDisjBlkCyc hMemL)
  -- Helper for one-sided expansion: given a `contractEndBlockGraph`-through-path whose LAST edge is a `G`-edge,
  -- lift it to a `G`-through-path in `comp` of length `≥`.
  have hLiftLeft : ∀ {aV bV : V} {p : List V},
      aV ∈ cyc.toFinset → bV ∈ cyc.toFinset →
      (hp : IsThroughPath (contractEndBlockGraph G cyc comp cutV blkInner) blk aV bV p) →
      G.Adj (p[p.length - 2]'(by have := hp.2.2.1; omega))
        (p[p.length - 1]'(by have := hp.2.2.1; omega)) →
      ∃ lifted : List V, IsThroughPath G comp aV bV lifted ∧ p.length ≤ lifted.length := by
    intro aV bV p haC hbC hp hEndEdgeG
    have hpLen : 3 ≤ p.length := hp.2.2.1
    have hpStart : p[0]'(by omega) = aV := isSimplePath_head_getElem hp.1 (by omega)
    have hpStop : p[p.length - 1]'(by omega) = bV := isSimplePath_end_getElem hp.1 (by omega)
    have hpInnerG : ∀ (idx : ℕ) (hLo : 0 < idx) (hHi : idx + 2 < p.length),
        G.Adj (p[idx]'(by omega)) (p[idx + 1]'(by omega)) := by
      intro idx hLo hHi
      have hAdj := hp.1.1.2.2 idx (by omega)
      have hMemL : p[idx]'(by omega) ∈ blk := hp.2.2.2 idx hLo (by omega)
      have hMemR : p[idx + 1]'(by omega) ∈ blk := hp.2.2.2 (idx + 1) (by omega) hHi
      rcases hAdj.2 with ⟨_, _, hG⟩ | ⟨_, hC, _⟩ | ⟨_, hC, _⟩
      · exact hG
      · exact absurd hC (Finset.disjoint_left.mp hDisjBlkCyc hMemR)
      · exact absurd hC (Finset.disjoint_left.mp hDisjBlkCyc hMemL)
    have hHeadAdj := hp.1.1.2.2 0 (by omega)
    have hSuccBlk : p[1]'(by omega) ∈ blk := hp.2.2.2 1 (by omega) (by omega)
    rcases hHeadAdj.2 with ⟨_, _, hHeadG⟩ | ⟨hEqCut, _, _⟩ | ⟨hSuccCut, _, rA, hrARest, hrAAdj⟩
    · -- Already a `G`-through-path!
      refine ⟨p, ⟨⟨⟨hp.1.1.1, hp.1.1.2.1, fun idx hIdx => ?_⟩, hp.1.2.1, hp.1.2.2⟩,
        hp.2.1, hp.2.2.1, fun k hkLo hkHi => hBlkSubComp (hp.2.2.2 k hkLo hkHi)⟩, le_refl _⟩
      by_cases hOrigin : idx = 0
      · subst hOrigin; exact hHeadG
      · by_cases hEndIdx : idx + 2 = p.length
        · have hEqA : idx = p.length - 2 := by omega
          subst hEqA
          have hEqB : p.length - 2 + 1 = p.length - 1 := by omega
          simpa only [hEqB] using hEndEdgeG
        · exact hpInnerG idx (by omega) (by omega)
    · exfalso
      rw [hpStart] at hEqCut
      exact Finset.disjoint_left.mp hDisjBlkCyc (hEqCut ▸ Finset.mem_insert_self _ _) haC
    · -- `p[1] = cutV` and `G.Adj rA aV` with `rA ∈ rest`; replace `p[1]` with a path `q` in `rest` from `rA` to `cutV`!
      rw [hpStart] at hrAAdj
      obtain ⟨q, hqSub, hqHead, hqEnd⟩ := hRestConn.2 rA hrARest cutV hCutRest
      have hqPos := isSimplePath_length_pos hqSub.1
      let tailSeg := subpath p 1 (p.length - 2)
      have hTailG : PathInSubgraph G blk tailSeg ∧ tailSeg.head? = some cutV ∧
          tailSeg.getLast? = some (p[p.length - 2]'(by omega)) := by
        have hTailLen : tailSeg.length = p.length - 2 := by
          dsimp only [tailSeg]; rw [subpath_length (by omega) (by omega)]; omega
        have hTailGet : ∀ (j : ℕ) (hj : j < tailSeg.length),
            tailSeg[j]'hj = p[1 + j]'(by omega) := fun j hj => by
          dsimp only [tailSeg]; exact subpath_getElem hj
        have hTailPath : IsSimplePathBetween (contractEndBlockGraph G cyc comp cutV blkInner)
            (p[1]'(by omega)) (p[p.length - 2]'(by omega)) tailSeg :=
          isSimplePathBetween_subpath hp.1.1 (by omega) (by omega)
        refine ⟨⟨⟨hTailPath.1.1, hTailPath.1.2.1, fun idx hIdx => ?_⟩, fun v hv => ?_⟩,
          hSuccCut ▸ hTailPath.2.1, hTailPath.2.2⟩
        · rw [hTailGet idx (by omega), hTailGet (idx + 1) hIdx]
          have hS : 1 + (idx + 1) = (1 + idx) + 1 := by omega
          simp only [hS]
          exact hpInnerG (1 + idx) (by omega) (by omega)
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
          rw [hTailGet j hj]
          exact hp.2.2.2 (1 + j) (by omega) (by omega)
      have hInterOnlyCut : ∀ v, v ∈ q → v ∈ tailSeg → v = cutV := by
        intro v hvQ hvT
        have hvRest : v ∈ rest := hqSub.2 v hvQ
        have hvBlk : v ∈ blk := hTailG.1.2 v hvT
        rcases Finset.mem_insert.mp hvBlk with rfl | hvIn
        · rfl
        · exact absurd hvIn (Finset.mem_sdiff.mp hvRest).2
      have hJoin : IsSimplePathBetween G rA (p[p.length - 2]'(by omega)) (q ++ tailSeg.tail) :=
        isSimplePathBetween_append_tail ⟨hqSub.1, hqHead, hqEnd⟩ ⟨hTailG.1.1, hTailG.2.1, hTailG.2.2⟩
          hInterOnlyCut
      have hJoinComp : ∀ v ∈ q ++ tailSeg.tail, v ∈ comp := by
        intro v hv
        rcases List.mem_append.mp hv with hvQ | hvT
        · exact hRestSubComp (hqSub.2 v hvQ)
        · exact hBlkSubComp (hTailG.1.2 v (List.mem_of_mem_tail hvT))
      have haNotComp : aV ∉ comp := Finset.disjoint_right.mp hDisjCompCyc haC
      have hbNotComp : bV ∉ comp := Finset.disjoint_right.mp hDisjCompCyc hbC
      have hTailAdj : G.Adj bV (p[p.length - 2]'(by omega)) := by
        rw [← hpStop]; exact SimpleGraph.Adj.symm hEndEdgeG
      have hThrough := isThroughPath_of_inner_path hp.2.1 haNotComp hbNotComp
        (SimpleGraph.Adj.symm hrAAdj) hTailAdj ⟨hJoin.1, hJoinComp⟩ hJoin.2.1 hJoin.2.2
      refine ⟨[aV] ++ (q ++ tailSeg.tail) ++ [bV], hThrough, ?_⟩
      have hTailLen : tailSeg.length = p.length - 2 := by
        dsimp only [tailSeg]; rw [subpath_length (by omega) (by omega)]; omega
      simp only [List.length_append, List.length_singleton, List.length_tail, hTailLen]
      omega
  -- Check whether the last edge of `path` is a `G`-edge; if not, check the first edge!
  have hEndAdj := path.length - 2
  have hTailEdge := hPath.1.1.2.2 (path.length - 2) (by omega)
  have hTailSucc : path.length - 2 + 1 = path.length - 1 := by omega
  simp only [hTailSucc] at hTailEdge
  have hPenBlk : path[path.length - 2]'(by omega) ∈ blk := hPath.2.2.2 (path.length - 2) (by omega) (by omega)
  rcases hTailEdge.2 with ⟨_, _, hEndEdgeG⟩ | ⟨hPenCut, _, rB, hrBRest, hrBAdj⟩ | ⟨hEndCut, _, _⟩
  · exact hLiftLeft huA huB hPath hEndEdgeG
  · -- Last edge is contracted: `path[path.length - 2] = cutV`, `G.Adj rB uB`.
    rw [hStop] at hrBAdj
    have hHeadEdge := hPath.1.1.2.2 0 (by omega)
    have hSuccBlk : path[1]'(by omega) ∈ blk := hPath.2.2.2 1 (by omega) (by omega)
    rcases hHeadEdge.2 with ⟨_, _, hHeadG⟩ | ⟨hStartCut, _, _⟩ | ⟨hSuccCut, _, rA, hrARest, hrAAdj⟩
    · -- First edge is a `G`-edge! Reverse `path`, apply `hLiftLeft`, and reverse back!
      have hRevTh : IsThroughPath (contractEndBlockGraph G cyc comp cutV blkInner) blk uB uA path.reverse := by
        refine ⟨isSimplePathBetween_reverse hPath.1, hPath.2.1.symm, by simp [hLenGe], ?_⟩
        intro k hkLo hkHi
        rw [List.getElem_reverse]
        rw [List.length_reverse] at hkHi
        exact hPath.2.2.2 (path.length - 1 - k) (by omega) (by omega)
      have hRevEndEdgeG : G.Adj (path.reverse[path.reverse.length - 2]'(by rw [List.length_reverse]; omega))
          (path.reverse[path.reverse.length - 1]'(by rw [List.length_reverse]; omega)) := by
        rw [List.getElem_reverse, List.getElem_reverse]
        have hIdxA : path.length - 1 - (path.reverse.length - 2) = 1 := by rw [List.length_reverse]; omega
        have hIdxB : path.length - 1 - (path.reverse.length - 1) = 0 := by rw [List.length_reverse]; omega
        simp only [hIdxA, hIdxB]
        exact SimpleGraph.Adj.symm hHeadG
      obtain ⟨liftedRev, hLiftedRev, hRevLen⟩ := hLiftLeft huB huA hRevTh hRevEndEdgeG
      refine ⟨liftedRev.reverse, ?_, by rw [List.length_reverse]; rw [List.length_reverse] at hRevLen; exact hRevLen⟩
      refine ⟨isSimplePathBetween_reverse hLiftedRev.1, hPath.2.1, by simp [hLiftedRev.2.2.1], ?_⟩
      intro k hkLo hkHi
      rw [List.getElem_reverse]
      rw [List.length_reverse] at hkHi
      exact hLiftedRev.2.2.2 (liftedRev.length - 1 - k) (by omega) (by omega)
    · exfalso
      rw [hStart] at hStartCut
      exact Finset.disjoint_left.mp hDisjBlkCyc (hStartCut ▸ Finset.mem_insert_self _ _) huA
    · -- BOTH first and last edges are contracted: `path[1] = cutV = path[path.length - 2]`, so `path.length = 3`!
      rw [hStart] at hrAAdj
      have hLenEq : path.length = 3 := by
        have hEqIdx := (List.Nodup.getElem_inj_iff hPath.1.1.2.1).mp (hSuccCut.trans hPenCut.symm)
        omega
      obtain ⟨q, hqSub, hqHead, hqEnd⟩ := hRestConn.2 rA hrARest rB hrBRest
      have hqPos := isSimplePath_length_pos hqSub.1
      have haNotComp : uA ∉ comp := Finset.disjoint_right.mp hDisjCompCyc huA
      have hbNotComp : uB ∉ comp := Finset.disjoint_right.mp hDisjCompCyc huB
      have hThrough := isThroughPath_of_inner_path hPath.2.1 haNotComp hbNotComp
        (SimpleGraph.Adj.symm hrAAdj) (SimpleGraph.Adj.symm hrBAdj)
        ⟨hqSub.1, fun v hv => hRestSubComp (hqSub.2 v hv)⟩ hqHead hqEnd
      refine ⟨[uA] ++ q ++ [uB], hThrough, ?_⟩
      simp only [List.length_append, List.length_singleton]
      omega
  · exfalso
    rw [hStop] at hEndCut
    exact Finset.disjoint_left.mp hDisjBlkCyc (hEndCut ▸ Finset.mem_insert_self _ _) huB

/-- **Ma–Ning–Zhao Lemma `lem:43` (end-block case)**:
in a `width`-triple system `(G, cyc, comp)` with `3 ≤ width`, let `(cutV, blkInner)` be an end-block
of `comp` with `blk := insert cutV blkInner`, `width ≤ blk.card`, property `(⋆)` on `blk` (every
distinct pair in `blk` has an internal path of vertex-count `≥ width - 1`, i.e., edge-length
`≥ width - 2`), and every vertex of `blkInner` has `G`-degree at least `degBound`. Then
`width * degBound + 2 * width ≤ cyc.length + width * width`. -/
theorem endblock_avg_deg_cycle_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {comp blkInner : Finset V} {cutV : V} {width degBound : ℕ}
    (hSys : IsTripleSystem G cyc comp width) (hWidth : 3 ≤ width)
    (hEnd : IsEndBlock G comp cutV blkInner)
    (hCard : width ≤ (insert cutV blkInner).card)
    (hDetour : ∀ a ∈ insert cutV blkInner, ∀ b ∈ insert cutV blkInner, a ≠ b →
      ∃ p : List V, PathInSubgraph G (insert cutV blkInner) p ∧
        p.head? = some a ∧ p.getLast? = some b ∧ width - 1 ≤ p.length)
    (hDeg : ∀ v ∈ blkInner, degBound ≤ G.degree v) :
    width * degBound + 2 * width ≤ cyc.length + width * width := by
  classical
  let blk := insert cutV blkInner
  let rest := comp \ blkInner
  let contrG := contractEndBlockGraph G cyc comp cutV blkInner
  have hCutNotBlk : cutV ∉ blkInner := fun h => (Finset.mem_erase.mp (hEnd.2.1 h)).1 rfl
  have hDisjCompCyc : Disjoint comp cyc.toFinset :=
    Finset.disjoint_of_subset_left hSys.1.2.1.1 Finset.sdiff_disjoint
  have hBlkSubComp : blk ⊆ comp := by
    intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwIn
    · exact hEnd.1
    · exact Finset.mem_of_mem_erase (hEnd.2.1 hwIn)
  have hDisjBlkCyc : Disjoint blk cyc.toFinset := Finset.disjoint_of_subset_left hBlkSubComp hDisjCompCyc
  -- Every `G`-edge inside `blk ∪ cyc.toFinset` is a `contrG`-edge
  have hLiftEdge : ∀ {a b : V}, a ∈ blk ∪ cyc.toFinset → b ∈ blk ∪ cyc.toFinset →
      G.Adj a b → contrG.Adj a b := fun ha hb hAdj =>
    ⟨G.ne_of_adj hAdj, Or.inl ⟨ha, hb, hAdj⟩⟩
  -- 1. `cyc` is a simple cycle in `contrG`
  have hCycContr : IsSimpleCycle contrG cyc := by
    refine ⟨hSys.1.1.1, hSys.1.1.2.1, fun idx => ?_⟩
    have hAdj := hSys.1.1.2.2 idx
    exact hLiftEdge
      (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem idx.isLt)))
      (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem (Nat.mod_lt _ (by have := hSys.1.1.1; omega)))))
      hAdj
  -- 2. `blk` is biconnected in `contrG` (and hence connected in `contrG`)
  have hBlkBiG : IsVertexConnectedSubgraph G blk 2 := endBlock_biconnected hEnd (by omega)
  have hBlkBiContr : IsVertexConnectedSubgraph contrG blk 2 := by
    refine ⟨hBlkBiG.1, fun cut hCut => ?_⟩
    have hConnG := hBlkBiG.2 cut hCut
    refine ⟨hConnG.1, fun a ha b hb => ?_⟩
    obtain ⟨p, hp, hH, hE⟩ := hConnG.2 a ha b hb
    refine ⟨p, ⟨⟨hp.1.1, hp.1.2.1, fun idx hIdx => ?_⟩, hp.2⟩, hH, hE⟩
    exact hLiftEdge
      (Finset.mem_union_left _ (Finset.mem_sdiff.mp (hp.2 _ (List.getElem_mem (by omega)))).1)
      (Finset.mem_union_left _ (Finset.mem_sdiff.mp (hp.2 _ (List.getElem_mem hIdx))).1)
      (hp.1.2.2 idx hIdx)
  have hBlkConnContr : IsConnectedSubgraph contrG blk := by
    simpa using hBlkBiContr.2 ∅ (by simp)
  -- 3. `blk` is a component of `contrG - V(cyc)`
  have hCompContr : IsComponentOf contrG (Finset.univ \ cyc.toFinset) blk := by
    refine ⟨fun w hw => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hDisjBlkCyc hw⟩,
      hBlkConnContr, fun u hu v hv hAdj => ?_⟩
    have hvNotCyc : v ∉ cyc.toFinset := (Finset.mem_sdiff.mp hv).2
    have huNotCyc : u ∉ cyc.toFinset := Finset.disjoint_left.mp hDisjBlkCyc hu
    rcases hAdj.2 with ⟨_, hvU, _⟩ | ⟨_, hvC, _⟩ | ⟨_, huC, _⟩
    · rcases Finset.mem_union.mp hvU with hvB | hvC
      · exact hvB
      · exact absurd hvC hvNotCyc
    · exact absurd hvC hvNotCyc
    · exact absurd huC huNotCyc
  -- 4. `cyc` is locally longest w.r.t. `blk` in `contrG`
  have hLocalContr : IsLocallyLongestCycle contrG cyc blk := by
    refine ⟨hCycContr, hCompContr, fun posA posB path hThrough => ?_⟩
    have huA : cyc[posA.val] ∈ cyc.toFinset := List.mem_toFinset.mpr (List.getElem_mem posA.isLt)
    have huB : cyc[posB.val] ∈ cyc.toFinset := List.mem_toFinset.mpr (List.getElem_mem posB.isLt)
    obtain ⟨lifted, hLifted, hLenLe⟩ := lift_through_of_contractEndBlock hSys.1.2.1 hEnd huA huB hThrough
    have hDist := hSys.1.2.2 posA posB lifted hLifted
    omega
  -- 5. Every `v ∈ blk` has a `width`-fan to `cyc.toFinset` in `contrG`
  have hFansContr : ∀ v ∈ blk, HasFanTo contrG v cyc.toFinset width := by
    intro v hvBlk
    obtain ⟨fan, hFanOk, hFanDisj⟩ := hSys.2 v (hBlkSubComp hvBlk)
    -- Helper: given a `G`-fan path `p` from `v ∈ blk` to `dst ∈ cyc.toFinset` avoiding `cyc` internally,
    -- construct a `contrG`-fan path `q` from `v` to `dst` whose vertices are a subset of `p`!
    have hProjPath : ∀ idx : Fin width,
        ∃ q : List V, IsSimplePath contrG q ∧ 2 ≤ q.length ∧ q.head? = some v ∧
          (∃ dst ∈ cyc.toFinset, q.getLast? = some dst) ∧
          (∀ w ∈ q.dropLast, w ∉ cyc.toFinset) ∧ (∀ w ∈ q, w ∈ fan idx) := by
      intro idx
      obtain ⟨hpPath, hpLen, hpHead, ⟨dst, hDstCyc, hpEnd⟩, hpAvoid⟩ := hFanOk idx
      have hpDropComp : ∀ w ∈ (fan idx).dropLast, w ∈ comp :=
        fan_init_subset_comp hSys.1.2.1 (hBlkSubComp hvBlk) hpPath hpHead hpAvoid
      have hpElemComp : ∀ (k : ℕ) (hk : k + 1 < (fan idx).length), (fan idx)[k]'(by omega) ∈ comp := by
        intro k hk
        have hMemDrop : (fan idx)[k]'(by omega) ∈ (fan idx).dropLast := by
          have hkDrop : k < (fan idx).dropLast.length := by rw [List.length_dropLast]; omega
          rw [← List.getElem_dropLast (i := k) (h := hkDrop)]
          exact List.getElem_mem hkDrop
        exact hpDropComp _ hMemDrop
      have hpStart : (fan idx)[0]'(by omega) = v := isSimplePath_head_getElem ⟨hpPath, hpHead, hpEnd⟩ (by omega)
      have hpStop : (fan idx)[(fan idx).length - 1]'(by omega) = dst :=
        isSimplePath_end_getElem ⟨hpPath, hpHead, hpEnd⟩ (by omega)
      -- Helper: if all vertices `0 ≤ k < (fan idx).length - 1` lie in `blk`, then `fan idx` itself is a `contrG`-path!
      have hKeepWhole : (∀ (k : ℕ) (hk : k + 1 < (fan idx).length), (fan idx)[k]'(by omega) ∈ blk) →
          IsSimplePath contrG (fan idx) := by
        intro hAllBlk
        refine ⟨hpPath.1, hpPath.2.1, fun k hk => ?_⟩
        have hL : (fan idx)[k]'(by omega) ∈ blk ∪ cyc.toFinset :=
          Finset.mem_union_left _ (hAllBlk k hk)
        have hR : (fan idx)[k + 1]'hk ∈ blk ∪ cyc.toFinset := by
          by_cases hEndK : k + 1 = (fan idx).length - 1
          · exact Finset.mem_union_right _ (by simpa only [hEndK, hpStop] using hDstCyc)
          · exact Finset.mem_union_left _ (hAllBlk (k + 1) (by omega))
        exact hLiftEdge hL hR (hpPath.2.2 k hk)
      -- Helper: if a contiguous index interval `[lo, hi]` avoids `cutV` and one endpoint is in `blkInner`, ALL of `[lo, hi]` is in `blkInner`!
      have hStayInBlkInner : ∀ (lo hi : ℕ) (hLoLe : lo ≤ hi) (hHiLt : hi + 1 < (fan idx).length),
          (∀ (j : ℕ) (hjLo : lo ≤ j) (hjHi : j ≤ hi), (fan idx)[j]'(by omega) ≠ cutV) →
          ((fan idx)[lo]'(by omega) ∈ blkInner ∨ (fan idx)[hi]'(by omega) ∈ blkInner) →
          ∀ (j : ℕ) (hjLo : lo ≤ j) (hjHi : j ≤ hi), (fan idx)[j]'(by omega) ∈ blkInner := by
        intro lo hi hLoLe hHiLt hNoCut hEndIn
        rcases hEndIn with hStartIn | hStopIn
        · intro j hjLo hjHi
          have hWalk : ∀ (d : ℕ) (hd : lo + d ≤ hi), (fan idx)[lo + d]'(by omega) ∈ blkInner := by
            intro d; induction d with
            | zero => intro _; simpa using hStartIn
            | succ m ih =>
              intro hm
              have hBack := ih (by omega)
              have hAdj := hpPath.2.2 (lo + m) (by omega)
              have hInE : (fan idx)[lo + m + 1]'(by omega) ∈ comp.erase cutV :=
                Finset.mem_erase.mpr ⟨hNoCut (lo + m + 1) (by omega) (by omega), hpElemComp (lo + m + 1) (by omega)⟩
              exact hEnd.2.2.1.2.2 _ hBack _ hInE hAdj
          have hEq : lo + (j - lo) = j := by omega
          simpa only [hEq] using hWalk (j - lo) (by omega)
        · intro j hjLo hjHi
          have hWalk : ∀ (d : ℕ) (hd : d ≤ hi - lo), (fan idx)[hi - d]'(by omega) ∈ blkInner := by
            intro d; induction d with
            | zero => intro _; simpa using hStopIn
            | succ m ih =>
              intro hm
              have hBack := ih (by omega)
              have hAdj := hpPath.2.2 (hi - (m + 1)) (by omega)
              have hSucc : hi - (m + 1) + 1 = hi - m := by omega
              simp only [hSucc] at hAdj
              have hInE : (fan idx)[hi - (m + 1)]'(by omega) ∈ comp.erase cutV :=
                Finset.mem_erase.mpr ⟨hNoCut (hi - (m + 1)) (by omega) (by omega), hpElemComp (hi - (m + 1)) (by omega)⟩
              exact hEnd.2.2.1.2.2 _ hBack _ hInE (SimpleGraph.Adj.symm hAdj)
          have hEq : hi - (hi - j) = j := by omega
          simpa only [hEq] using hWalk (hi - j) (by omega)
      -- Check if `cutV ∈ (fan idx).dropLast`
      by_cases hCutIn : ∃ m : ℕ, ∃ hm : m + 1 < (fan idx).length, (fan idx)[m]'(by omega) = cutV
      · obtain ⟨m, hm, hGetM⟩ := hCutIn
        have hNoCutNe : ∀ (j : ℕ) (hj : j < (fan idx).length), j ≠ m → (fan idx)[j]'hj ≠ cutV := by
          intro j hj hjNe hEq
          exact hjNe ((List.Nodup.getElem_inj_iff hpPath.2.1).mp (hEq.trans hGetM.symm))
        -- Every `j < m` lies in `blkInner` (since if `0 < m` then `v = (fan idx)[0] ∈ blkInner`!)
        have hPrefixBlk : ∀ (j : ℕ) (hj : j ≤ m), (fan idx)[j]'(by omega) ∈ blk := by
          intro j hj
          by_cases hjM : j = m
          · subst hjM; rw [hGetM]; exact Finset.mem_insert_self _ _
          · have hmPos : 0 < m := by omega
            have hvInInner : (fan idx)[0]'(by omega) ∈ blkInner := by
              rw [hpStart]
              rcases Finset.mem_insert.mp hvBlk with rfl | hvIn
              · exfalso; exact (hNoCutNe 0 (by omega) (by omega)) hpStart
              · exact hvIn
            exact Finset.mem_insert_of_mem
              (hStayInBlkInner 0 (m - 1) (by omega) (by omega)
                (fun i _ hi => hNoCutNe i (by omega) (by omega)) (Or.inl hvInInner) j (by omega) (by omega))
        -- Check penultimate vertex `(fan idx)[(fan idx).length - 2]`
        let pen := (fan idx)[(fan idx).length - 2]'(by omega)
        have hPenComp : pen ∈ comp := hpElemComp ((fan idx).length - 2) (by omega)
        have hPenAdjDst : G.Adj pen dst := by
          have hAdj := hpPath.2.2 ((fan idx).length - 2) (by omega)
          have hS : (fan idx).length - 2 + 1 = (fan idx).length - 1 := by omega
          simpa only [pen, hS, hpStop] using hAdj
        by_cases hPenInBlk : pen ∈ blkInner
        · -- Suffix `m + 1 .. len - 2` avoids `cutV` and ends in `blkInner`, so the whole path stays in `blk`!
          have hAllBlk : ∀ (k : ℕ) (hk : k + 1 < (fan idx).length), (fan idx)[k]'(by omega) ∈ blk := by
            intro k hk
            by_cases hkLe : k ≤ m
            · exact hPrefixBlk k hkLe
            · exact Finset.mem_insert_of_mem
                (hStayInBlkInner (m + 1) ((fan idx).length - 2) (by omega) (by omega)
                  (fun i hi _ => hNoCutNe i (by omega) (by omega)) (Or.inr hPenInBlk) k (by omega) (by omega))
          exact ⟨fan idx, hKeepWhole hAllBlk, hpLen, hpHead, ⟨dst, hDstCyc, hpEnd⟩, hpAvoid, fun _ hw => hw⟩
        · -- `pen ∈ rest`, so `contrG.Adj cutV dst`! Truncate to `subpath (fan idx) 0 m ++ [dst]`!
          have hPenRest : pen ∈ rest := Finset.mem_sdiff.mpr ⟨hPenComp, hPenInBlk⟩
          have hCutNeDst : cutV ≠ dst := fun h =>
            Finset.disjoint_left.mp hDisjBlkCyc (Finset.mem_insert_self _ _) (h ▸ hDstCyc)
          have hContrEdge : contrG.Adj cutV dst :=
            ⟨hCutNeDst, Or.inr (Or.inl ⟨rfl, hDstCyc, pen, hPenRest, hPenAdjDst⟩)⟩
          let pref := subpath (fan idx) 0 m
          have hPrefLen : pref.length = m + 1 := by
            dsimp only [pref]; rw [subpath_length (Nat.zero_le m) (by omega)]; omega
          have hPrefGet : ∀ (j : ℕ) (hj : j < pref.length), pref[j]'hj = (fan idx)[j]'(by omega) := by
            intro j hj; dsimp only [pref]; simpa using subpath_getElem hj
          have hPrefBetweenG := isSimplePathBetween_subpath hpPath (Nat.zero_le m) (by omega)
          have hPrefContr : IsSimplePathBetween contrG v cutV pref := by
            refine ⟨⟨hPrefBetweenG.1.1, hPrefBetweenG.1.2.1, fun k hk => ?_⟩,
              hpStart ▸ hPrefBetweenG.2.1, hGetM ▸ hPrefBetweenG.2.2⟩
            rw [hPrefGet k (by omega), hPrefGet (k + 1) hk]
            exact hLiftEdge
              (Finset.mem_union_left _ (hPrefixBlk k (by omega)))
              (Finset.mem_union_left _ (hPrefixBlk (k + 1) (by omega)))
              (hpPath.2.2 k (by omega))
          have hDstNotPref : dst ∉ pref := by
            intro hIn
            obtain ⟨j, hj, hEq⟩ := List.getElem_of_mem hIn
            rw [hPrefGet j hj] at hEq
            have hBlkJ : (fan idx)[j]'(by omega) ∈ blk := hPrefixBlk j (by omega)
            exact Finset.disjoint_left.mp hDisjBlkCyc (hEq ▸ hBlkJ) hDstCyc
          have hQPath : IsSimplePathBetween contrG v dst (pref ++ [dst]) :=
            isSimplePathBetween_append_tail hPrefContr (isSimplePathBetween_pair hContrEdge) (by
              intro w hwP hwR
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hwR
              rcases hwR with rfl | rfl
              · rfl
              · exact absurd hwP hDstNotPref)
          refine ⟨pref ++ [dst], hQPath.1, by simp [hPrefLen], hQPath.2.1, ⟨dst, hDstCyc, hQPath.2.2⟩, ?_, ?_⟩
          · intro w hw
            have hDropEq : (pref ++ [dst]).dropLast = pref := by simp [List.dropLast_append_of_ne_nil]
            rw [hDropEq] at hw
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
            rw [hPrefGet j hj]
            exact Finset.disjoint_left.mp hDisjBlkCyc (hPrefixBlk j (by omega))
          · intro w hw
            rcases List.mem_append.mp hw with hwP | hwD
            · exact subpath_mem hwP
            · rw [List.mem_singleton.mp hwD, ← hpStop]; exact List.getElem_mem (by omega)
      · -- `cutV ∉ (fan idx).dropLast`, so `v ∈ blkInner` and the ENTIRE `dropLast` stays in `blkInner ⊆ blk`!
        push Not at hCutIn
        have hvInInner : (fan idx)[0]'(by omega) ∈ blkInner := by
          rw [hpStart]
          rcases Finset.mem_insert.mp hvBlk with rfl | hvIn
          · exfalso; exact hCutIn 0 (by omega) hpStart
          · exact hvIn
        have hAllBlk : ∀ (k : ℕ) (hk : k + 1 < (fan idx).length), (fan idx)[k]'(by omega) ∈ blk := fun k hk =>
          Finset.mem_insert_of_mem
            (hStayInBlkInner 0 ((fan idx).length - 2) (by omega) (by omega)
              (fun i _ hi => hCutIn i (by omega)) (Or.inl hvInInner) k (by omega) (by omega))
        exact ⟨fan idx, hKeepWhole hAllBlk, hpLen, hpHead, ⟨dst, hDstCyc, hpEnd⟩, hpAvoid, fun _ hw => hw⟩
    refine ⟨fun idx => (hProjPath idx).choose, fun idx => ?_, fun idxA idxB hNe w hwA hwB => ?_⟩
    · have hSpec := (hProjPath idx).choose_spec
      exact ⟨hSpec.1, hSpec.2.1, hSpec.2.2.1, hSpec.2.2.2.1, hSpec.2.2.2.2.1⟩
    · exact hFanDisj idxA idxB hNe w
        ((hProjPath idxA).choose_spec.2.2.2.2.2 w hwA)
        ((hProjPath idxB).choose_spec.2.2.2.2.2 w hwB)
  -- 6. Every `v ∈ blkInner` preserves its exact degree `contrG.degree v = G.degree v`!
  have hDegContr : ∀ v ∈ blk.erase cutV, degBound ≤ contrG.degree v := by
    intro v hv
    have hvIn : v ∈ blkInner := by
      have hEraseEq : blk.erase cutV = blkInner := Finset.erase_insert hCutNotBlk
      rwa [hEraseEq] at hv
    have hvNeCut : v ≠ cutV := fun h => hCutNotBlk (h ▸ hvIn)
    have hvNotCyc : v ∉ cyc.toFinset := Finset.disjoint_left.mp hDisjBlkCyc (Finset.mem_insert_of_mem hvIn)
    have hNbrEq : contrG.neighborFinset v = G.neighborFinset v := by
      ext w
      rw [contrG.mem_neighborFinset, G.mem_neighborFinset]
      constructor
      · rintro ⟨_, ⟨_, _, hAdj⟩ | ⟨hEq, _, _⟩ | ⟨_, hC, _⟩⟩
        · exact hAdj
        · exact absurd hEq hvNeCut
        · exact absurd hC hvNotCyc
      · intro hAdj
        have hwInU : w ∈ blk ∪ cyc.toFinset := by
          by_cases hwCyc : w ∈ cyc.toFinset
          · exact Finset.mem_union_right _ hwCyc
          · have hwComp : w ∈ comp :=
              hSys.1.2.1.2.2 v (hBlkSubComp (Finset.mem_insert_of_mem hvIn)) w
                (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwCyc⟩) hAdj
            by_cases hwCut : w = cutV
            · exact Finset.mem_union_left _ (hwCut ▸ Finset.mem_insert_self _ _)
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
                (hEnd.2.2.1.2.2 v hvIn w (Finset.mem_erase.mpr ⟨hwCut, hwComp⟩) hAdj))
        exact hLiftEdge (Finset.mem_union_left _ (Finset.mem_insert_of_mem hvIn)) hwInU hAdj
    rw [← contrG.card_neighborFinset_eq_degree, hNbrEq, G.card_neighborFinset_eq_degree]
    exact hDeg v hvIn
  -- 7. Property `(⋆)` transfers to `contrG` on `blk`
  have hDetourContr : ∀ a ∈ blk, ∀ b ∈ blk, a ≠ b →
      ∃ p : List V, PathInSubgraph contrG blk p ∧ p.head? = some a ∧ p.getLast? = some b ∧
        width - 1 ≤ p.length := by
    intro a ha b hb hab
    obtain ⟨p, hpSub, hpH, hpE, hpLen⟩ := hDetour a ha b hb hab
    refine ⟨p, ⟨⟨hpSub.1.1, hpSub.1.2.1, fun k hk => ?_⟩, hpSub.2⟩, hpH, hpE, hpLen⟩
    exact hLiftEdge
      (Finset.mem_union_left _ (hpSub.2 _ (List.getElem_mem (by omega))))
      (Finset.mem_union_left _ (hpSub.2 _ (List.getElem_mem hk)))
      (hpSub.1.2.2 k hk)
  exact biconnected_comp_avg_deg_cycle_bound ⟨hLocalContr, hFansContr⟩ hWidth hBlkBiContr hCard
    hDetourContr (Finset.mem_insert_self _ _) hDegContr

/-- **Case 2.2 (`k = 4`, biconnected component)**: in any `4`-triple system `(G, cyc, comp)` where
`comp` is biconnected of size `≥ 4` and every vertex of `comp` has `G`-degree at least `degBound`,
`|cyc| ≥ 4 * (degBound - 2)`. (Discharges property `(⋆)` for `k = 4` automatically via Miracle 1!) -/
theorem biconnected_comp_cycle_bound_four {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {comp : Finset V} {degBound : ℕ}
    (hSys : IsTripleSystem G cyc comp 4)
    (hBi : IsVertexConnectedSubgraph G comp 2) (hCard : 4 ≤ comp.card)
    (hDeg : ∀ v ∈ comp, degBound ≤ G.degree v) :
    4 * (degBound - 2) ≤ cyc.length := by
  obtain ⟨exc, hExc⟩ := hSys.1.2.1.2.1.1
  have hBound := biconnected_comp_avg_deg_cycle_bound hSys (by omega) hBi hCard
    (fun a ha b hb hab => exists_detour_path_in_biconnected_subgraph hBi ha hb hab)
    hExc (fun v hv => hDeg v (Finset.mem_of_mem_erase hv))
  omega

/-- **Case 2.2 (`k = 4`, end-block)**: in any `4`-triple system `(G, cyc, comp)`, if `(cutV, blkInner)`
is an end-block of `comp` with `4 ≤ (insert cutV blkInner).card` and every vertex of `blkInner` has
`G`-degree at least `degBound`, then `|cyc| ≥ 4 * (degBound - 2)`. -/
theorem endblock_cycle_bound_four {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {comp blkInner : Finset V} {cutV : V} {degBound : ℕ}
    (hSys : IsTripleSystem G cyc comp 4)
    (hEnd : IsEndBlock G comp cutV blkInner)
    (hCard : 4 ≤ (insert cutV blkInner).card)
    (hDeg : ∀ v ∈ blkInner, degBound ≤ G.degree v) :
    4 * (degBound - 2) ≤ cyc.length := by
  have hBi : IsVertexConnectedSubgraph G (insert cutV blkInner) 2 := endBlock_biconnected hEnd (by omega)
  have hBound := endblock_avg_deg_cycle_bound hSys (by omega) hEnd hCard
    (fun a ha b hb hab => exists_detour_path_in_biconnected_subgraph hBi ha hb hab)
    hDeg
  omega

end EndBlockBounds

end BondyLongestCycle
