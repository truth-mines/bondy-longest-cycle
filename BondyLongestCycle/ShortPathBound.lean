module

public import BondyLongestCycle.GraphBasics
public import BondyLongestCycle.AverageDegreePath
public import BondyLongestCycle.DfsTree
public import Mathlib.Tactic.Linarith

/-!
# Local Circumference Bound and Short-Path Contradiction for Bondy's Conjecture (`k = 4`)

This module proves the complete local theorem of Bondy's 1980 longest-cycle conjecture for `k = 4`
and all `n`:
1. `degBound_ge_six_of_four_tripleSystem`: any `4`-triple system `(G, cyc, comp)` with
   `Fintype.card V + 12 ≤ 5 * degBound` and `4 ≤ maxPathVertices G comp` satisfies
   `6 ≤ degBound`, `12 ≤ cyc.length`, and `16 ≤ Fintype.card V`.
2. `low_circ_cycle_bound`: when every cycle in `comp` has length at most `3` and
   `degBound - 2 ≤ maxPathVertices G comp`, the DFS circumference bound (`lem:31(ii)`) yields
   `(degBound - 2) * (degBound - 4) + degBound + 1 ≤ cyc.length`, which directly contradicts
   `Fintype.card V ≤ 18` at `degBound = 6` and exceeds `4 * (degBound - 2)` for all `degBound ≥ 7`.
3. `nonEndBlock_cycle_bound_four`: when `comp` has a maximal biconnected block `blk` of order
   at least `4` with at least two cut-vertices and every end-block of `comp` has order at most `3`,
   grafting cycle neighbors of low-degree end-block vertices onto the cut-vertices of `blk` gives
   a `4`-triple system `(G_alt, cyc, blk)` where Miracle 2 yields `4 * (degBound - 2) ≤ cyc.length`.
4. `local_circumference_bound_four` & `local_bondy_longest_cycle_four_core`: combining all
   structural branches with `short_path_cycle_bound` at `width = 4` and `width = 5` proves
   `maxPathVertices G comp ≤ 3` unconditionally for all `n`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

namespace BondyLongestCycle

open SimpleGraph Finset

section LowerBoundAndLowCirc

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Basic degree and order lower bound for a counterexample `4`-triple system:
if `IsTripleSystem G cyc comp 4`, `Fintype.card V + 12 ≤ 5 * degBound`, and
`4 ≤ maxPathVertices G comp`, then `6 ≤ degBound`, `12 ≤ cyc.length`, and `16 ≤ Fintype.card V`. -/
theorem degBound_ge_six_of_four_tripleSystem {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {comp : Finset V} {degBound : ℕ}
    (hSys : IsTripleSystem G cyc comp 4)
    (hOrder : Fintype.card V + 12 ≤ 5 * degBound)
    (hPath : 4 ≤ maxPathVertices G comp) :
    6 ≤ degBound ∧ 12 ≤ cyc.length ∧ 16 ≤ Fintype.card V := by
  have hCompGe : 4 ≤ comp.card := le_trans hPath (maxPathVertices_le_card G comp)
  have hMatch := exists_indep_edges_to_cycle hSys hCompGe
  obtain ⟨strongSet, hStrong, hStrongGe, _⟩ :=
    exists_max_strongAttachment hSys.1.1.2.1 (by omega) hMatch
  have hCycBound := cycle_len_ge_strong_weak hSys.1 hStrong (innerMin := 1) (by
    intro u hu v hv hNe
    obtain ⟨p, hpSub, hpH, hpE⟩ := hSys.1.2.1.2.1.2 u hu v hv
    exact ⟨p, hpSub, hpH, hpE, isSimplePathBetween_length_ge_pair ⟨hpSub.1, hpH, hpE⟩ hNe⟩)
  have hCycGe : 12 ≤ cyc.length := by omega
  have hDisj : Disjoint comp cyc.toFinset :=
    Finset.disjoint_of_subset_left hSys.1.2.1.1 Finset.sdiff_disjoint
  have hSumLe : comp.card + cyc.length ≤ Fintype.card V := by
    calc
      comp.card + cyc.length = comp.card + cyc.toFinset.card := by
        rw [List.toFinset_card_of_nodup hSys.1.1.2.1]
      _ = (comp ∪ cyc.toFinset).card := (Finset.card_union_of_disjoint hDisj).symm
      _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card V := Finset.card_univ
  refine ⟨by omega, hCycGe, by omega⟩

/-- Low-circumference branch (Miracle 3): if every simple cycle in `comp` has length at most `3`,
`6 ≤ degBound`, `Fintype.card V + 12 ≤ 5 * degBound`, and `degBound - 2 ≤ maxPathVertices G comp`,
then `4 * (degBound - 2) ≤ cyc.length` (at `degBound = 6` this branch is vacuous via
`15 + 4 > 18`). -/
theorem low_circ_cycle_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {comp : Finset V} {degBound : ℕ}
    (hLocal : IsLocallyLongestCycle G cyc comp)
    (hDeg : ∀ v ∈ comp, degBound ≤ G.degree v)
    (hDegGe : 6 ≤ degBound)
    (hOrder : Fintype.card V + 12 ≤ 5 * degBound)
    (hPathGe : degBound - 2 ≤ maxPathVertices G comp)
    (hCirc : ∀ c : List V, IsSimpleCycle G c → (∀ v ∈ c, v ∈ comp) → c.length ≤ 3) :
    4 * (degBound - 2) ≤ cyc.length := by
  obtain ⟨basePath, hBase, hBaseMax⟩ := exists_longest_path_in_subgraph (G := G) hLocal.2.1.2.1.1
  let p := basePath.length
  have hpGe : degBound - 2 ≤ p := by omega
  have hpGeFour : 4 ≤ p := by omega
  obtain ⟨linkEnd, linkPath, hInj, hLP, hDisj, _, hCircBound⟩ :=
    exists_linked_set_degree_bounds hLocal.2.1.2.1 hBase hBaseMax
  have hIntSum : ∑ i : Fin p, degIn G comp (linkEnd i) ≤ 4 * (p - 1) := by
    simpa using hCircBound 3 (by omega) hCirc
  let attachSet : Finset V := Finset.univ.image linkEnd
  have hAttachCard : attachSet.card = p := by
    rw [Finset.card_image_of_injective _ hInj, Finset.card_fin]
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
  have hEdgesGe : p * (degBound - 4) + 4 ≤ edgesBetween G attachSet cyc.toFinset := by
    have hMul : p * degBound = p * (degBound - 4) + 4 * p := by
      have : degBound = (degBound - 4) + 4 := by omega
      conv_lhs => rw [this]
      ring
    have hSub : 4 * (p - 1) + 4 = 4 * p := by omega
    omega
  have hEdgesLe : edgesBetween G attachSet cyc.toFinset ≤
      (openNeighborhood G attachSet cyc.toFinset).card * p := by
    rw [edgesBetween_eq_sum_openNeighborhood]
    calc
      ∑ w ∈ openNeighborhood G attachSet cyc.toFinset, degIn G attachSet w
        ≤ ∑ _w ∈ openNeighborhood G attachSet cyc.toFinset, p :=
          Finset.sum_le_sum fun w _ => by rw [← hAttachCard]; exact degIn_le_card G attachSet w
      _ = (openNeighborhood G attachSet cyc.toFinset).card * p := by simp
  have hNbrGe : degBound - 3 ≤ (openNeighborhood G attachSet cyc.toFinset).card := by
    by_contra hLt
    push Not at hLt
    have hLe : (openNeighborhood G attachSet cyc.toFinset).card ≤ degBound - 4 := by omega
    have hProd : (openNeighborhood G attachSet cyc.toFinset).card * p ≤ (degBound - 4) * p :=
      Nat.mul_le_mul_right p hLe
    rw [Nat.mul_comm (degBound - 4) p] at hProd
    omega
  have hCycBound := cycle_len_ge_edges_add_neighbors_of_linked (attachSet := attachSet)
    hLocal hBase hInj rfl hLP hDisj (by omega)
  have hProdMono : (degBound - 2) * (degBound - 4) ≤ p * (degBound - 4) :=
    Nat.mul_le_mul_right (degBound - 4) hpGe
  have hQuadBound : (degBound - 2) * (degBound - 4) + degBound + 1 ≤ cyc.length := by omega
  by_cases hDegSix : degBound = 6
  · exfalso
    have hCycGe : 15 ≤ cyc.length := by subst hDegSix; omega
    have hCompGe : 4 ≤ comp.card := le_trans hpGeFour (pathInSubgraph_length_le_card hBase)
    have hDisjCC : Disjoint comp cyc.toFinset :=
      Finset.disjoint_of_subset_left hLocal.2.1.1 Finset.sdiff_disjoint
    have hSumLe : comp.card + cyc.length ≤ Fintype.card V := by
      calc
        comp.card + cyc.length = comp.card + cyc.toFinset.card := by
          rw [List.toFinset_card_of_nodup hLocal.1.2.1]
        _ = (comp ∪ cyc.toFinset).card := (Finset.card_union_of_disjoint hDisjCC).symm
        _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card V := Finset.card_univ
    omega
  · have hDegSeven : 7 ≤ degBound := by omega
    have hQuadIneq : 4 * (degBound - 2) ≤ (degBound - 2) * (degBound - 4) + degBound + 1 := by
      have hSubA : 7 ≤ degBound := hDegSeven
      have hDiff : 4 * (degBound - 2) + 3 ≤ (degBound - 2) * (degBound - 4) + degBound + 1 := by
        have hEqA : (degBound - 2) = (degBound - 7) + 5 := by omega
        have hEqB : (degBound - 4) = (degBound - 7) + 3 := by omega
        nlinarith
      omega
    exact le_trans hQuadIneq hQuadBound

end LowerBoundAndLowCirc

section BiconnectedBlocksAndNonEndBlock

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any simple cycle of length at least `4` induces a biconnected subgraph of size at least `4`. -/
lemma isVertexConnectedSubgraph_of_cycle {G : SimpleGraph V} {c : List V}
    (hCyc : IsSimpleCycle G c) (hLen : 4 ≤ c.length) :
    IsVertexConnectedSubgraph G c.toFinset 2 := by
  have hCardEq : c.toFinset.card = c.length := List.toFinset_card_of_nodup hCyc.2.1
  -- Helper: any simple path spanning a set `S` makes `S` connected
  have hConnOfSpan : ∀ (S : Finset V) (p : List V),
      IsSimplePath G p → p.toFinset = S → IsConnectedSubgraph G S := by
    intro S p hp hEqS
    have hPos := isSimplePath_length_pos hp
    refine ⟨⟨p[0]'hPos, hEqS ▸ List.mem_toFinset.mpr (List.getElem_mem hPos)⟩, fun u hu v hv => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hEqS.symm ▸ hu))
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hEqS.symm ▸ hv))
    by_cases hLe : i ≤ j
    · have hSub := isSimplePathBetween_subpath hp hLe hj
      exact ⟨subpath p i j, ⟨hSub.1, fun w hw => hEqS ▸ List.mem_toFinset.mpr (subpath_mem hw)⟩,
        hSub.2.1, hSub.2.2⟩
    · have hSub := isSimplePathBetween_reverse (isSimplePathBetween_subpath hp (by omega : j ≤ i) hi)
      exact ⟨(subpath p j i).reverse,
        ⟨hSub.1, fun w hw => hEqS ▸ List.mem_toFinset.mpr (subpath_mem (List.mem_reverse.mp hw))⟩,
        hSub.2.1, hSub.2.2⟩
  refine ⟨by omega, fun cut hCut => ?_⟩
  by_cases hEmpty : cut = ∅
  · rw [hEmpty, Finset.sdiff_empty]
    exact hConnOfSpan c.toFinset c (isSimpleCycle_to_path hCyc) rfl
  · have hCutCard : cut.card = 1 := by
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty); omega
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hCutCard
    rw [Finset.sdiff_singleton_eq_erase]
    by_cases hz : z ∈ c.toFinset
    · obtain ⟨idx, hIdx, hEqZ⟩ := List.getElem_of_mem (List.mem_toFinset.mp hz)
      let rot := c.rotate idx
      have hRotCyc : IsSimpleCycle G rot := isSimpleCycle_rotate hCyc idx
      have hRotPath : IsSimplePath G rot := isSimpleCycle_to_path hRotCyc
      have hRotLen : rot.length = c.length := List.length_rotate c idx
      let rem := rot.drop 1
      have hRemPath : IsSimplePath G rem := isSimplePath_drop hRotPath (by omega)
      have hRotHead : rot[0]'(by omega) = z := by
        simp only [rot, List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hIdx]
        exact hEqZ
      have hRemSet : rem.toFinset = c.toFinset.erase z := by
        ext w
        simp only [Finset.mem_erase, List.mem_toFinset]
        constructor
        · intro hw
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
          have hGet : rem[k]'hk = rot[1 + k]'(by simp [rem] at hk; omega) := List.getElem_drop
          rw [hGet]
          refine ⟨?_, (List.mem_rotate).mp (List.getElem_mem _)⟩
          intro hEq
          have := (List.Nodup.getElem_inj_iff hRotCyc.2.1).mp (hEq.trans hRotHead.symm)
          omega
        · rintro ⟨hwNe, hwC⟩
          have hwRot : w ∈ rot := (List.mem_rotate).mpr hwC
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hwRot
          have hkPos : 0 < k := by
            by_contra hLe; have hkZ : k = 0 := by omega
            exact hwNe (by simpa [hkZ] using hRotHead)
          have hkRem : k - 1 < rem.length := by simp [rem]; omega
          have hGet : rem[k - 1]'hkRem = rot[k]'hk := by
            simp only [rem, List.getElem_drop]; congr 1; omega
          rw [← hGet]
          exact List.getElem_mem hkRem
      exact hConnOfSpan (c.toFinset.erase z) rem hRemPath hRemSet
    · rw [Finset.erase_eq_of_notMem hz]
      exact hConnOfSpan c.toFinset c (isSimpleCycle_to_path hCyc) rfl

/-- Ear-extension lemma: attaching a simple path `ear` inside `comp \ blk` whose two endpoints are
adjacent to two DISTINCT vertices `x ≠ y` of a biconnected `blk` produces a biconnected subgraph
`blk ∪ ear.toFinset`. -/
lemma isVertexConnectedSubgraph_union_ear {G : SimpleGraph V}
    {comp blk : Finset V} {ear : List V} {x y : V}
    (hBi : IsVertexConnectedSubgraph G blk 2)
    (hEar : PathInSubgraph G (comp \ blk) ear)
    (hx : x ∈ blk) (hy : y ∈ blk) (hxy : x ≠ y)
    (hAdjX : G.Adj x (ear[0]'(isSimplePath_length_pos hEar.1)))
    (hAdjY : G.Adj y (ear[ear.length - 1]'(by have := isSimplePath_length_pos hEar.1; omega))) :
    IsVertexConnectedSubgraph G (blk ∪ ear.toFinset) 2 := by
  have hEarPos : 0 < ear.length := isSimplePath_length_pos hEar.1
  have hDisj : Disjoint blk ear.toFinset := by
    rw [Finset.disjoint_right]
    intro v hv
    exact (Finset.mem_sdiff.mp (hEar.2 v (List.mem_toFinset.mp hv))).2
  have hCardGe : 3 ≤ (blk ∪ ear.toFinset).card := by
    have := hBi.1
    have := Finset.card_le_card (Finset.subset_union_left (s₁ := blk) (s₂ := ear.toFinset))
    omega
  -- Helper: if `S` is connected, `P` is a simple path in `U` disjoint from `S` (or overlapping) whose
  -- endpoint attaches to `S`, then `S ∪ P.toFinset` is connected.
  have hAttachPath : ∀ (S : Finset V) (p : List V) (a : V),
      IsConnectedSubgraph G S → (hp : IsSimplePath G p) →
      a ∈ S → G.Adj a (p[0]'(isSimplePath_length_pos hp)) →
      IsConnectedSubgraph G (S ∪ p.toFinset) := by
    intro S p a hConnS hp ha hAdjA
    have hpPos := isSimplePath_length_pos hp
    have hPConn : IsConnectedSubgraph G p.toFinset := by
      refine ⟨⟨p[0]'hpPos, List.mem_toFinset.mpr (List.getElem_mem hpPos)⟩, fun u hu v hv => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hu)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
      by_cases hLe : i ≤ j
      · have hSub := isSimplePathBetween_subpath hp hLe hj
        exact ⟨subpath p i j, ⟨hSub.1, fun w hw => List.mem_toFinset.mpr (subpath_mem hw)⟩,
          hSub.2.1, hSub.2.2⟩
      · have hSub := isSimplePathBetween_reverse (isSimplePathBetween_subpath hp (by omega : j ≤ i) hi)
        exact ⟨(subpath p j i).reverse,
          ⟨hSub.1, fun w hw => List.mem_toFinset.mpr (subpath_mem (List.mem_reverse.mp hw))⟩,
          hSub.2.1, hSub.2.2⟩
    have hBridge : IsConnectedSubgraph G ({a, p[0]'hpPos} : Finset V) := by
      refine ⟨⟨a, Finset.mem_insert_self _ _⟩, fun u hu v hv => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with huA | huP <;> rcases hv with hvA | hvP
      · rw [huA, hvA]
        exact ⟨[a], ⟨isSimplePath_singleton G a, fun w hw => by simp [List.mem_singleton.mp hw]⟩, rfl, rfl⟩
      · rw [huA, hvP]
        exact ⟨[a, p[0]'hpPos], ⟨isSimplePath_pair hAdjA, fun w hw => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> simp⟩, rfl, rfl⟩
      · rw [huP, hvA]
        exact ⟨[p[0]'hpPos, a], ⟨isSimplePath_pair (SimpleGraph.Adj.symm hAdjA), fun w hw => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> simp⟩, rfl, rfl⟩
      · rw [huP, hvP]
        exact ⟨[p[0]'hpPos], ⟨isSimplePath_singleton G _, fun w hw => by simp [List.mem_singleton.mp hw]⟩, rfl, rfl⟩
    have hUnionA := isConnectedSubgraph_union_of_nonempty_inter hConnS hBridge (bridge := a)
      ha (Finset.mem_insert_self _ _)
    have hUnionB := isConnectedSubgraph_union_of_nonempty_inter hUnionA hPConn (bridge := p[0]'hpPos)
      (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (List.mem_toFinset.mpr (List.getElem_mem hpPos))
    have hEq : (S ∪ {a, p[0]'hpPos}) ∪ p.toFinset = S ∪ p.toFinset := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset]
      constructor
      · rintro ((hwS | rfl | rfl) | hwP)
        · exact Or.inl hwS
        · exact Or.inl ha
        · exact Or.inr (List.getElem_mem hpPos)
        · exact Or.inr hwP
      · rintro (hwS | hwP)
        · exact Or.inl (Or.inl hwS)
        · exact Or.inr hwP
    rwa [hEq] at hUnionB
  refine ⟨hCardGe, fun cut hCut => ?_⟩
  by_cases hEmpty : cut = ∅
  · rw [hEmpty, Finset.sdiff_empty]
    have hBlkConn : IsConnectedSubgraph G blk := by simpa using hBi.2 ∅ (by simp)
    exact hAttachPath blk ear x hBlkConn hEar.1 hx hAdjX
  · have hCutCard : cut.card = 1 := by
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty); omega
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hCutCard
    rw [Finset.sdiff_singleton_eq_erase]
    by_cases hzBlk : z ∈ blk
    · -- `z ∈ blk`: `blk.erase z` is connected, `z ∉ ear`, and at least one of `x, y` is `≠ z`!
      have hzNotEar : z ∉ ear.toFinset := Finset.disjoint_left.mp hDisj hzBlk
      have hEraseEq : (blk ∪ ear.toFinset).erase z = blk.erase z ∪ ear.toFinset := by
        ext w; simp only [Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hwNe, hwB | hwE⟩
          · exact Or.inl ⟨hwNe, hwB⟩
          · exact Or.inr hwE
        · rintro (⟨hwNe, hwB⟩ | hwE)
          · exact ⟨hwNe, Or.inl hwB⟩
          · exact ⟨fun h => hzNotEar (h ▸ hwE), Or.inr hwE⟩
      rw [hEraseEq]
      have hBlkEraseConn : IsConnectedSubgraph G (blk.erase z) := by
        simpa [Finset.sdiff_singleton_eq_erase] using hBi.2 {z} (by simp)
      by_cases hxZ : x ≠ z
      · exact hAttachPath (blk.erase z) ear x hBlkEraseConn hEar.1 (Finset.mem_erase.mpr ⟨hxZ, hx⟩) hAdjX
      · push Not at hxZ
        have hyZ : y ≠ z := fun h => hxy (hxZ.trans h.symm)
        have hEarRev := isSimplePath_reverse hEar.1
        have hRevHead : ear.reverse[0]'(by simp; omega) = ear[ear.length - 1]'(by omega) := by
          simp [List.getElem_reverse]
        have hAdjRev : G.Adj y (ear.reverse[0]'(isSimplePath_length_pos hEarRev)) := by
          simpa only [hRevHead] using hAdjY
        have hRes := hAttachPath (blk.erase z) ear.reverse y hBlkEraseConn hEarRev
          (Finset.mem_erase.mpr ⟨hyZ, hy⟩) hAdjRev
        simpa [List.toFinset_reverse] using hRes
    · -- `z ∉ blk`: `blk` is connected! Split `ear` around `z` (if `z ∈ ear`) into prefix attaching to `x`
      -- and suffix attaching to `y`!
      have hBlkConn : IsConnectedSubgraph G blk := by simpa using hBi.2 ∅ (by simp)
      by_cases hzEar : z ∈ ear
      · obtain ⟨idx, hIdx, hEqZ⟩ := List.getElem_of_mem hzEar
        have hSplit : (blk ∪ ear.toFinset).erase z =
            (blk ∪ (ear.take idx).toFinset) ∪ (ear.drop (idx + 1)).toFinset := by
          ext w
          simp only [Finset.mem_erase, Finset.mem_union, List.mem_toFinset]
          constructor
          · rintro ⟨hwNe, hwB | hwE⟩
            · exact Or.inl (Or.inl hwB)
            · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hwE
              have hmNe : m ≠ idx := fun h => hwNe (by simpa [h] using hEqZ)
              by_cases hmLt : m < idx
              · left; right
                have hTk : m < (ear.take idx).length := by simp; omega
                have hGet : (ear.take idx)[m]'hTk = ear[m]'hm := List.getElem_take
                rw [← hGet]; exact List.getElem_mem hTk
              · right
                have hDr : m - (idx + 1) < (ear.drop (idx + 1)).length := by simp; omega
                have hGet : (ear.drop (idx + 1))[m - (idx + 1)]'hDr = ear[m]'hm := by
                  simp only [List.getElem_drop]; congr 1; omega
                rw [← hGet]; exact List.getElem_mem hDr
          · rintro ((hwB | hwTk) | hwDr)
            · exact ⟨fun h => hzBlk (h ▸ hwB), Or.inl hwB⟩
            · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hwTk
              have hmLt : m < idx := by simp at hm; omega
              have hGet : (ear.take idx)[m]'hm = ear[m]'(by omega) := List.getElem_take
              rw [hGet]
              refine ⟨fun h => ?_, Or.inr (List.getElem_mem _)⟩
              have := (List.Nodup.getElem_inj_iff hEar.1.2.1).mp (h.trans hEqZ.symm)
              omega
            · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hwDr
              have hGet : (ear.drop (idx + 1))[m]'hm = ear[idx + 1 + m]'(by simp at hm; omega) :=
                List.getElem_drop
              rw [hGet]
              refine ⟨fun h => ?_, Or.inr (List.getElem_mem _)⟩
              have := (List.Nodup.getElem_inj_iff hEar.1.2.1).mp (h.trans hEqZ.symm)
              omega
        rw [hSplit]
        have hLeftConn : IsConnectedSubgraph G (blk ∪ (ear.take idx).toFinset) := by
          by_cases hIdxZ : idx = 0
          · subst hIdxZ; simpa using hBlkConn
          · have hTkP := isSimplePath_take hEar.1 (by omega : 0 < idx)
            have hTkHead : (ear.take idx)[0]'(isSimplePath_length_pos hTkP) = ear[0]'hEarPos :=
              List.getElem_take
            exact hAttachPath blk (ear.take idx) x hBlkConn hTkP hx (hTkHead.symm ▸ hAdjX)
        by_cases hIdxEnd : idx + 1 < ear.length
        · have hDrP := isSimplePath_drop hEar.1 hIdxEnd
          have hDrRev := isSimplePath_reverse hDrP
          have hRevHead : (ear.drop (idx + 1)).reverse[0]'(isSimplePath_length_pos hDrRev) =
              ear[ear.length - 1]'(by omega) := by
            rw [List.getElem_reverse, List.getElem_drop]
            congr 1; simp; omega
          have hRes := hAttachPath (blk ∪ (ear.take idx).toFinset) (ear.drop (idx + 1)).reverse y
            hLeftConn hDrRev (Finset.mem_union_left _ hy) (hRevHead.symm ▸ hAdjY)
          simpa [List.toFinset_reverse] using hRes
        · have hDrNil : ear.drop (idx + 1) = [] := List.drop_eq_nil_of_le (by omega)
          simpa [hDrNil] using hLeftConn
      · have hzNotU : z ∉ blk ∪ ear.toFinset := by
          simp [Finset.mem_union, hzBlk, hzEar]
        rw [Finset.erase_eq_of_notMem hzNotU]
        exact hAttachPath blk ear x hBlkConn hEar.1 hx hAdjX

/-- Auxiliary graph for an inner block `blk` of order `≥ 4` with `cutSet ⊆ blk`,
`2 ≤ cutSet.card`, where each `x ∈ cutSet` has an end-block witness `wit x` in a component of
`comp \ blk` attached uniquely to `x`: keep all `G`-edges inside `blk ∪ cyc.toFinset`, and for
each `x ∈ cutSet` and `c ∈ cyc.toFinset` with `G.Adj (wit x) c`, add the edge `{x, c}`. -/
def innerBlockGraph (G : SimpleGraph V) (cyc : List V) (blk cutSet : Finset V) (wit : V → V) :
    SimpleGraph V where
  Adj u v :=
    u ≠ v ∧
    ((u ∈ blk ∪ cyc.toFinset ∧ v ∈ blk ∪ cyc.toFinset ∧ G.Adj u v) ∨
     (u ∈ cutSet ∧ v ∈ cyc.toFinset ∧ G.Adj (wit u) v) ∨
     (v ∈ cutSet ∧ u ∈ cyc.toFinset ∧ G.Adj (wit v) u))
  symm := ⟨by
    intro u v ⟨hNe, hOr⟩
    refine ⟨hNe.symm, ?_⟩
    rcases hOr with ⟨hu, hv, hAdj⟩ | hL | hR
    · exact Or.inl ⟨hv, hu, SimpleGraph.Adj.symm hAdj⟩
    · exact Or.inr (Or.inr hL)
    · exact Or.inr (Or.inl hR)⟩
  loopless := ⟨fun _ ⟨hNe, _⟩ => hNe rfl⟩

/-- **Inner-block circumference bound**:
given a `4`-triple system `(G, cyc, comp)` with `6 ≤ degBound`, `∀ v ∈ comp, degBound ≤ G.degree v`,
a maximal biconnected block `blk ⊆ comp` (`4 ≤ blk.card`) whose attachment set
`cutSet := blk.filter (fun x => ∃ w ∈ comp \ blk, G.Adj x w)` has size at least `2`, and assuming
every end-block of `comp` has order at most `3`, we have `4 * (degBound - 2) ≤ cyc.length`. -/
theorem innerBlock_cycle_bound_four {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {comp blk : Finset V} {degBound : ℕ}
    (hSys : IsTripleSystem G cyc comp 4)
    (hDeg : ∀ v ∈ comp, degBound ≤ G.degree v)
    (hDegGe : 6 ≤ degBound)
    (hBlkSub : blk ⊆ comp)
    (hBlkBi : IsVertexConnectedSubgraph G blk 2)
    (hBlkCard : 4 ≤ blk.card)
    (hBlkMax : ∀ B ⊆ comp, IsVertexConnectedSubgraph G B 2 → 4 ≤ B.card → B.card ≤ blk.card)
    (hCutGe : 2 ≤ (blk.filter (fun x => ∃ w ∈ comp \ blk, G.Adj x w)).card)
    (hSmallEnd : ∀ (cutV : V) (blkInner : Finset V),
      IsEndBlock G comp cutV blkInner → (insert cutV blkInner).card ≤ 3) :
    4 * (degBound - 2) ≤ cyc.length := by
  classical
  let cutSet := blk.filter (fun x => ∃ w ∈ comp \ blk, G.Adj x w)
  have hDisjCompCyc : Disjoint comp cyc.toFinset :=
    Finset.disjoint_of_subset_left hSys.1.2.1.1 Finset.sdiff_disjoint
  have hDisjBlkCyc : Disjoint blk cyc.toFinset := Finset.disjoint_of_subset_left hBlkSub hDisjCompCyc
  -- Claim A: Every component `branch` of `comp \ blk` has AT MOST ONE neighbor in `blk`!
  have hUniqueAtt : ∀ (branch : Finset V), IsComponentOf G (comp \ blk) branch →
      ∀ x ∈ blk, ∀ y ∈ blk, (∃ a ∈ branch, G.Adj x a) → (∃ b ∈ branch, G.Adj y b) → x = y := by
    intro branch hBr x hx y hy ⟨a, haBr, hAdjX⟩ ⟨b, hbBr, hAdjY⟩
    by_contra hNe
    obtain ⟨ear, hEarSub, hEarH, hEarE⟩ := hBr.2.1.2 a haBr b hbBr
    have hEarPos := isSimplePath_length_pos hEarSub.1
    have hEarStart : ear[0]'hEarPos = a := isSimplePath_head_getElem ⟨hEarSub.1, hEarH, hEarE⟩ hEarPos
    have hEarStop : ear[ear.length - 1]'(by omega) = b :=
      isSimplePath_end_getElem ⟨hEarSub.1, hEarH, hEarE⟩ hEarPos
    have hEarOut : PathInSubgraph G (comp \ blk) ear := ⟨hEarSub.1, fun v hv => hBr.1 (hEarSub.2 v hv)⟩
    have hBiUnion := isVertexConnectedSubgraph_union_ear hBlkBi hEarOut hx hy hNe
      (hEarStart.symm ▸ hAdjX) (hEarStop.symm ▸ hAdjY)
    have hUnionSub : blk ∪ ear.toFinset ⊆ comp :=
      Finset.union_subset hBlkSub (fun v hv => (Finset.mem_sdiff.mp (hEarOut.2 v (List.mem_toFinset.mp hv))).1)
    have hDisjBE : Disjoint blk ear.toFinset := by
      rw [Finset.disjoint_right]
      intro v hv
      exact (Finset.mem_sdiff.mp (hEarOut.2 v (List.mem_toFinset.mp hv))).2
    have hEarCardPos : 1 ≤ ear.toFinset.card := by
      rw [List.toFinset_card_of_nodup hEarSub.1.2.1]; omega
    have hUnionCard : (blk ∪ ear.toFinset).card = blk.card + ear.toFinset.card :=
      Finset.card_union_of_disjoint hDisjBE
    have hLe := hBlkMax (blk ∪ ear.toFinset) hUnionSub hBiUnion (by omega)
    omega
  -- Claim B: For every `x ∈ cutSet`, pick a component `branchOf x` of `comp \ blk` adjacent to `x`,
  -- and an end-block witness `wit x ∈ branchOf x` with `degBound - 2 ≤ degIn G cyc.toFinset (wit x)`!
  have hWitEx : ∀ x : V, x ∈ cutSet →
      ∃ (branch : Finset V) (u : V),
        IsComponentOf G (comp \ blk) branch ∧
        (∃ a ∈ branch, G.Adj x a) ∧
        u ∈ branch ∧
        degBound - 2 ≤ degIn G cyc.toFinset u := by
    intro x hxCut
    have hxBlk : x ∈ blk := (Finset.mem_filter.mp hxCut).1
    obtain ⟨w, hwOut, hAdjXW⟩ := (Finset.mem_filter.mp hxCut).2
    let branch := componentOf G (comp \ blk) w
    have hBrComp := isComponentOf_componentOf (G := G) hwOut
    have hwBr : w ∈ branch := mem_componentOf_self hwOut
    -- `branch` is a component of `comp.erase x`!
    have hBrCompErase : IsComponentOf G (comp.erase x) branch := by
      refine ⟨fun z hz => Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_sdiff.mp (hBrComp.1 hz)).2 (h ▸ hxBlk),
           (Finset.mem_sdiff.mp (hBrComp.1 hz)).1⟩,
        hBrComp.2.1, fun a ha b hb hAdj => ?_⟩
      rw [Finset.mem_erase] at hb
      by_cases hbBlk : b ∈ blk
      · exfalso
        exact hb.1 (hUniqueAtt branch hBrComp b hbBlk x hxBlk ⟨a, ha, SimpleGraph.Adj.symm hAdj⟩ ⟨w, hwBr, hAdjXW⟩)
      · exact hBrComp.2.2 a ha b (Finset.mem_sdiff.mpr ⟨hb.2, hbBlk⟩) hAdj
    have hOtherNe : (comp.erase x \ branch).Nonempty := by
      -- Pick any `y ∈ blk.erase x` (exists since `4 ≤ blk.card`)
      have hExY : ∃ y ∈ blk, y ≠ x := by
        by_contra hNone; push Not at hNone
        have hSub : blk ⊆ {x} := fun y hy => Finset.mem_singleton.mpr (hNone y hy)
        have := Finset.card_le_card hSub; simp at this; omega
      obtain ⟨y, hyBlk, hyNe⟩ := hExY
      refine ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hyNe, hBlkSub hyBlk⟩, fun hIn =>
        (Finset.mem_sdiff.mp (hBrComp.1 hIn)).2 hyBlk⟩⟩
    obtain ⟨b, blkInner, _, hBlkInBr, hEnd⟩ :=
      exists_endBlock_in_component hSys.1.2.1.2.1 (hBlkSub hxBlk) hBrCompErase hOtherNe
    have hSizeLe := hSmallEnd b blkInner hEnd
    obtain ⟨u, huIn⟩ := hEnd.2.2.1.2.1.1
    have huComp : u ∈ comp := Finset.mem_of_mem_erase (hEnd.2.1 huIn)
    have hNbrInEnd : neighborsIn G comp u ⊆ (insert b blkInner).erase u := by
      intro z hz
      rw [mem_neighborsIn] at hz
      have hzNeU : z ≠ u := (G.ne_of_adj hz.2).symm
      refine Finset.mem_erase.mpr ⟨hzNeU, ?_⟩
      by_cases hzB : z = b
      · exact hzB ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hEnd.2.2.1.2.2 u huIn z (Finset.mem_erase.mpr ⟨hzB, hz.1⟩) hz.2)
    have hDegCompLe : degIn G comp u ≤ 2 := by
      have hLe := Finset.card_le_card hNbrInEnd
      rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem huIn)] at hLe
      unfold degIn; omega
    have hDegSplit := degree_eq_degIn_comp_add_degIn_cyc hSys.1.2.1 huComp
    have hDegU := hDeg u huComp
    exact ⟨branch, u, hBrComp, ⟨w, hwBr, hAdjXW⟩, hBlkInBr huIn, by omega⟩
  let branchOf : V → Finset V := fun x => if hx : x ∈ cutSet then (hWitEx x hx).choose else ∅
  let wit : V → V := fun x => if hx : x ∈ cutSet then (hWitEx x hx).choose_spec.choose else x
  have hBranchSpec : ∀ x ∈ cutSet,
      IsComponentOf G (comp \ blk) (branchOf x) ∧
      (∃ a ∈ branchOf x, G.Adj x a) ∧
      wit x ∈ branchOf x ∧
      degBound - 2 ≤ degIn G cyc.toFinset (wit x) := by
    intro x hx
    simp only [branchOf, wit, hx, dite_true]
    exact (hWitEx x hx).choose_spec.choose_spec
  -- Distinct cut-vertices have DISJOINT branches (by uniqueness of attachment in `blk`!)
  have hBranchDisj : ∀ x ∈ cutSet, ∀ y ∈ cutSet, x ≠ y → Disjoint (branchOf x) (branchOf y) := by
    intro x hx y hy hNe
    rcases isComponentOf_disjoint_or_eq (hBranchSpec x hx).1 (hBranchSpec y hy).1 with hD | hEq
    · exact hD
    · exfalso
      have hAttY := (hBranchSpec y hy).2.1
      rw [← hEq] at hAttY
      exact hNe (hUniqueAtt (branchOf x) (hBranchSpec x hx).1 x (Finset.mem_filter.mp hx).1
        y (Finset.mem_filter.mp hy).1 (hBranchSpec x hx).2.1 hAttY)
  -- Helper: for `x ∈ cutSet`, there is a simple path in `insert x (branchOf x)` from `wit x` to `x`!
  have hWitToCut : ∀ x ∈ cutSet, ∃ q : List V,
      PathInSubgraph G (insert x (branchOf x)) q ∧ q.head? = some (wit x) ∧ q.getLast? = some x ∧
      ∀ v ∈ q, v ∈ blk → v = x := by
    intro x hx
    obtain ⟨hBr, ⟨a, haBr, hAdjXA⟩, hWitBr, _⟩ := hBranchSpec x hx
    obtain ⟨p, hpSub, hpH, hpE⟩ := hBr.2.1.2 (wit x) hWitBr a haBr
    have hxNotP : x ∉ p := fun h => (Finset.mem_sdiff.mp (hBr.1 (hpSub.2 x h))).2 (Finset.mem_filter.mp hx).1
    have hApp := isSimplePathBetween_append_tail ⟨hpSub.1, hpH, hpE⟩
      (isSimplePathBetween_pair (SimpleGraph.Adj.symm hAdjXA)) (by
        intro v hvL hvR
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hvR
        rcases hvR with rfl | rfl
        · rfl
        · exact absurd hvL hxNotP)
    refine ⟨p ++ [x], ⟨hApp.1, fun v hv => ?_⟩, hApp.2.1, hApp.2.2, fun v hv hvBlk => ?_⟩
    · rcases List.mem_append.mp hv with hvP | hvX
      · exact Finset.mem_insert_of_mem (hpSub.2 v hvP)
      · rw [List.mem_singleton.mp hvX]; exact Finset.mem_insert_self _ _
    · rcases List.mem_append.mp hv with hvP | hvX
      · exact absurd hvBlk (Finset.mem_sdiff.mp (hBr.1 (hpSub.2 v hvP))).2
      · exact List.mem_singleton.mp hvX
  -- Build the auxiliary graph `graftG := nonEndBlockGraph G cyc blk cutSet wit`!
  let graftG := innerBlockGraph G cyc blk cutSet wit
  have hLiftEdge : ∀ {a b : V}, a ∈ blk ∪ cyc.toFinset → b ∈ blk ∪ cyc.toFinset →
      G.Adj a b → graftG.Adj a b := fun ha hb hAdj =>
    ⟨G.ne_of_adj hAdj, Or.inl ⟨ha, hb, hAdj⟩⟩
  -- 1. `cyc` is a simple cycle in `graftG`
  have hCycGraft : IsSimpleCycle graftG cyc := by
    refine ⟨hSys.1.1.1, hSys.1.1.2.1, fun idx => ?_⟩
    exact hLiftEdge
      (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem idx.isLt)))
      (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem (Nat.mod_lt _ (by have := hSys.1.1.1; omega)))))
      (hSys.1.1.2.2 idx)
  -- 2. `blk` is biconnected in `graftG` and a component of `graftG - cyc`
  have hBlkBiGraft : IsVertexConnectedSubgraph graftG blk 2 := by
    refine ⟨hBlkBi.1, fun cut hCut => ?_⟩
    have hConnG := hBlkBi.2 cut hCut
    refine ⟨hConnG.1, fun a ha b hb => ?_⟩
    obtain ⟨p, hp, hH, hE⟩ := hConnG.2 a ha b hb
    refine ⟨p, ⟨⟨hp.1.1, hp.1.2.1, fun idx hIdx => ?_⟩, hp.2⟩, hH, hE⟩
    exact hLiftEdge
      (Finset.mem_union_left _ (Finset.mem_sdiff.mp (hp.2 _ (List.getElem_mem (by omega)))).1)
      (Finset.mem_union_left _ (Finset.mem_sdiff.mp (hp.2 _ (List.getElem_mem hIdx))).1)
      (hp.1.2.2 idx hIdx)
  have hBlkConnGraft : IsConnectedSubgraph graftG blk := by
    simpa using hBlkBiGraft.2 ∅ (by simp)
  have hCompGraft : IsComponentOf graftG (Finset.univ \ cyc.toFinset) blk := by
    refine ⟨fun w hw => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hDisjBlkCyc hw⟩,
      hBlkConnGraft, fun u hu v hv hAdj => ?_⟩
    have hvNotCyc : v ∉ cyc.toFinset := (Finset.mem_sdiff.mp hv).2
    have huNotCyc : u ∉ cyc.toFinset := Finset.disjoint_left.mp hDisjBlkCyc hu
    rcases hAdj.2 with ⟨_, hvU, _⟩ | ⟨_, hvC, _⟩ | ⟨_, huC, _⟩
    · rcases Finset.mem_union.mp hvU with hvB | hvC
      · exact hvB
      · exact absurd hvC hvNotCyc
    · exact absurd hvC hvNotCyc
    · exact absurd huC huNotCyc
  -- 3. `cyc` is locally longest w.r.t. `blk` in `graftG` (lift every `graftG`-through-path to `G`!)
  have hLocalGraft : IsLocallyLongestCycle graftG cyc blk := by
    refine ⟨hCycGraft, hCompGraft, fun posA posB path hThrough => ?_⟩
    let uA := cyc[posA.val]
    let uB := cyc[posB.val]
    have huAC : uA ∈ cyc.toFinset := List.mem_toFinset.mpr (List.getElem_mem posA.isLt)
    have huBC : uB ∈ cyc.toFinset := List.mem_toFinset.mpr (List.getElem_mem posB.isLt)
    have hLenGe : 3 ≤ path.length := hThrough.2.2.1
    have hStart : path[0]'(by omega) = uA := isSimplePath_head_getElem hThrough.1 (by omega)
    have hStop : path[path.length - 1]'(by omega) = uB := isSimplePath_end_getElem hThrough.1 (by omega)
    -- Every internal edge of `path` is a `G`-edge inside `blk`!
    have hInnerG : ∀ (idx : ℕ) (hLo : 0 < idx) (hHi : idx + 2 < path.length),
        G.Adj (path[idx]'(by omega)) (path[idx + 1]'(by omega)) := by
      intro idx hLo hHi
      have hAdj := hThrough.1.1.2.2 idx (by omega)
      have hL := hThrough.2.2.2 idx hLo (by omega)
      have hR := hThrough.2.2.2 (idx + 1) (by omega) hHi
      rcases hAdj.2 with ⟨_, _, hG⟩ | ⟨_, hC, _⟩ | ⟨_, hC, _⟩
      · exact hG
      · exact absurd hC (Finset.disjoint_left.mp hDisjBlkCyc hR)
      · exact absurd hC (Finset.disjoint_left.mp hDisjBlkCyc hL)
    -- Extract the core `G`-path `core := subpath path 1 (path.length - 2)` inside `blk`!
    let core := subpath path 1 (path.length - 2)
    have hCoreLen : core.length = path.length - 2 := by
      dsimp only [core]; rw [subpath_length (by omega) (by omega)]; omega
    have hCoreGet : ∀ (k : ℕ) (hk : k < core.length), core[k]'hk = path[1 + k]'(by omega) :=
      fun k hk => by dsimp only [core]; exact subpath_getElem hk
    have hCoreG : PathInSubgraph G blk core ∧
        core.head? = some (path[1]'(by omega)) ∧
        core.getLast? = some (path[path.length - 2]'(by omega)) := by
      have hSub := isSimplePathBetween_subpath hThrough.1.1 (by omega : 1 ≤ path.length - 2) (by omega)
      refine ⟨⟨⟨hSub.1.1, hSub.1.2.1, fun idx hIdx => ?_⟩, fun v hv => ?_⟩, hSub.2.1, hSub.2.2⟩
      · rw [hCoreGet idx (by omega), hCoreGet (idx + 1) hIdx]
        have hS : 1 + (idx + 1) = (1 + idx) + 1 := by omega
        simp only [hS]
        exact hInnerG (1 + idx) (by omega) (by omega)
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
        rw [hCoreGet k hk]
        exact hThrough.2.2.2 (1 + k) (by omega) (by omega)
    -- Inspect the two endpoint edges of `path`!
    have hHeadEdge := hThrough.1.1.2.2 0 (by omega)
    have hTailEdge := hThrough.1.1.2.2 (path.length - 2) (by omega)
    have hTailS : path.length - 2 + 1 = path.length - 1 := by omega
    simp only [hTailS] at hTailEdge
    -- Left endpoint: either `G.Adj uA path[1]`, OR `path[1] ∈ cutSet ∧ G.Adj (wit path[1]) uA`!
    have hHeadOr : G.Adj uA (path[1]'(by omega)) ∨
        (path[1]'(by omega) ∈ cutSet ∧ G.Adj (wit (path[1]'(by omega))) uA) := by
      rcases hHeadEdge.2 with ⟨_, _, hG⟩ | ⟨hInCut, _, _⟩ | ⟨hInCut, _, hAdjW⟩
      · exact Or.inl (hStart ▸ hG)
      · exfalso
        exact Finset.disjoint_left.mp hDisjBlkCyc (Finset.mem_filter.mp (hStart ▸ hInCut)).1 huAC
      · exact Or.inr ⟨hInCut, hStart ▸ hAdjW⟩
    -- Right endpoint: either `G.Adj path[len-2] uB`, OR `path[len-2] ∈ cutSet ∧ G.Adj (wit path[len-2]) uB`!
    have hTailOr : G.Adj (path[path.length - 2]'(by omega)) uB ∨
        (path[path.length - 2]'(by omega) ∈ cutSet ∧ G.Adj (wit (path[path.length - 2]'(by omega))) uB) := by
      rcases hTailEdge.2 with ⟨_, _, hG⟩ | ⟨hInCut, _, hAdjW⟩ | ⟨hInCut, _, _⟩
      · exact Or.inl (hStop ▸ hG)
      · exact Or.inr ⟨hInCut, hStop ▸ hAdjW⟩
      · exfalso
        exact Finset.disjoint_left.mp hDisjBlkCyc (Finset.mem_filter.mp (hStop ▸ hInCut)).1 huBC
    -- Build lifted inner path in `comp` in all combinations!
    have hLiftInner : ∃ (inner : List V) (aEnd bEnd : V),
        PathInSubgraph G comp inner ∧ inner.head? = some aEnd ∧ inner.getLast? = some bEnd ∧
        G.Adj uA aEnd ∧ G.Adj uB bEnd ∧ path.length - 2 ≤ inner.length := by
      rcases hHeadOr with hHeadG | ⟨hxCut, hAdjWA⟩ <;>
      rcases hTailOr with hTailG | ⟨hyCut, hAdjWB⟩
      · exact ⟨core, path[1]'(by omega), path[path.length - 2]'(by omega),
          ⟨hCoreG.1.1, fun v hv => hBlkSub (hCoreG.1.2 v hv)⟩, hCoreG.2.1, hCoreG.2.2,
          hHeadG, SimpleGraph.Adj.symm hTailG, by omega⟩
      · obtain ⟨qR, hqRSub, hqRH, hqRE, hqRBlk⟩ := hWitToCut (path[path.length - 2]'(by omega)) hyCut
        have hqRRev := isSimplePathBetween_reverse ⟨hqRSub.1, hqRH, hqRE⟩
        have hJoin := isSimplePathBetween_append_tail ⟨hCoreG.1.1, hCoreG.2.1, hCoreG.2.2⟩ hqRRev
          (fun v hvL hvR => hqRBlk v (List.mem_reverse.mp hvR) (hCoreG.1.2 v hvL))
        refine ⟨core ++ qR.reverse.tail, path[1]'(by omega), wit (path[path.length - 2]'(by omega)),
          ⟨hJoin.1, fun v hv => ?_⟩, hJoin.2.1, hJoin.2.2, hHeadG, SimpleGraph.Adj.symm hAdjWB, ?_⟩
        · rcases List.mem_append.mp hv with hvC | hvR
          · exact hBlkSub (hCoreG.1.2 v hvC)
          · rcases Finset.mem_insert.mp (hqRSub.2 v (List.mem_reverse.mp (List.mem_of_mem_tail hvR))) with rfl | hvBr
            · exact hBlkSub (Finset.mem_filter.mp hyCut).1
            · exact (Finset.mem_sdiff.mp ((hBranchSpec _ hyCut).1.1 hvBr)).1
        · simp only [List.length_append, hCoreLen]; omega
      · obtain ⟨qL, hqLSub, hqLH, hqLE, hqLBlk⟩ := hWitToCut (path[1]'(by omega)) hxCut
        have hJoin := isSimplePathBetween_append_tail ⟨hqLSub.1, hqLH, hqLE⟩
          ⟨hCoreG.1.1, hCoreG.2.1, hCoreG.2.2⟩
          (fun v hvL hvR => hqLBlk v hvL (hCoreG.1.2 v hvR))
        have hqLPos := isSimplePath_length_pos hqLSub.1
        refine ⟨qL ++ core.tail, wit (path[1]'(by omega)), path[path.length - 2]'(by omega),
          ⟨hJoin.1, fun v hv => ?_⟩, hJoin.2.1, hJoin.2.2, SimpleGraph.Adj.symm hAdjWA,
          SimpleGraph.Adj.symm hTailG, ?_⟩
        · rcases List.mem_append.mp hv with hvL | hvC
          · rcases Finset.mem_insert.mp (hqLSub.2 v hvL) with rfl | hvBr
            · exact hBlkSub (Finset.mem_filter.mp hxCut).1
            · exact (Finset.mem_sdiff.mp ((hBranchSpec _ hxCut).1.1 hvBr)).1
          · exact hBlkSub (hCoreG.1.2 v (List.mem_of_mem_tail hvC))
        · simp only [List.length_append, List.length_tail, hCoreLen]; omega
      · by_cases hSameXY : path[1]'(by omega) = path[path.length - 2]'(by omega)
        · -- `path.length = 3` and both `uA, uB` are adjacent to `wit path[1] ∈ comp`!
          have hLenEq : path.length = 3 := by
            have := (List.Nodup.getElem_inj_iff hThrough.1.1.2.1).mp hSameXY; omega
          have hWitComp : wit (path[1]'(by omega)) ∈ comp :=
            (Finset.mem_sdiff.mp ((hBranchSpec _ hxCut).1.1 (hBranchSpec _ hxCut).2.2.1)).1
          refine ⟨[wit (path[1]'(by omega))], wit (path[1]'(by omega)), wit (path[1]'(by omega)),
            ⟨isSimplePath_singleton G _, fun v hv => by rw [List.mem_singleton.mp hv]; exact hWitComp⟩,
            rfl, rfl, SimpleGraph.Adj.symm hAdjWA, SimpleGraph.Adj.symm (hSameXY ▸ hAdjWB), by simp [hLenEq]⟩
        · -- `x ≠ y`, so `branchOf x` and `branchOf y` are DISJOINT!
          obtain ⟨qL, hqLSub, hqLH, hqLE, hqLBlk⟩ := hWitToCut (path[1]'(by omega)) hxCut
          obtain ⟨qR, hqRSub, hqRH, hqRE, hqRBlk⟩ := hWitToCut (path[path.length - 2]'(by omega)) hyCut
          have hJoinA := isSimplePathBetween_append_tail ⟨hqLSub.1, hqLH, hqLE⟩
            ⟨hCoreG.1.1, hCoreG.2.1, hCoreG.2.2⟩
            (fun v hvL hvR => hqLBlk v hvL (hCoreG.1.2 v hvR))
          have hqRRev := isSimplePathBetween_reverse ⟨hqRSub.1, hqRH, hqRE⟩
          have hDisjLR := hBranchDisj _ hxCut _ hyCut hSameXY
          have hJoinB := isSimplePathBetween_append_tail hJoinA hqRRev (by
            intro v hvL hvR
            have hvR' := List.mem_reverse.mp hvR
            rcases List.mem_append.mp hvL with hvQL | hvCore
            · rcases Finset.mem_insert.mp (hqLSub.2 v hvQL) with rfl | hvBrL
              · exfalso
                have hEq := hqRBlk _ hvR' (Finset.mem_filter.mp hxCut).1
                exact hSameXY hEq
              · rcases Finset.mem_insert.mp (hqRSub.2 v hvR') with rfl | hvBrR
                · exact absurd (Finset.mem_filter.mp hyCut).1 (Finset.mem_sdiff.mp ((hBranchSpec _ hxCut).1.1 hvBrL)).2
                · exact absurd hvBrR (Finset.disjoint_left.mp hDisjLR hvBrL)
            · exact hqRBlk v hvR' (hCoreG.1.2 v (List.mem_of_mem_tail hvCore)))
          have hqLPos := isSimplePath_length_pos hqLSub.1
          refine ⟨(qL ++ core.tail) ++ qR.reverse.tail, wit (path[1]'(by omega)),
            wit (path[path.length - 2]'(by omega)), ⟨hJoinB.1, fun v hv => ?_⟩,
            hJoinB.2.1, hJoinB.2.2, SimpleGraph.Adj.symm hAdjWA, SimpleGraph.Adj.symm hAdjWB, ?_⟩
          · rcases List.mem_append.mp hv with hvLC | hvR
            · rcases List.mem_append.mp hvLC with hvL | hvC
              · rcases Finset.mem_insert.mp (hqLSub.2 v hvL) with rfl | hvBr
                · exact hBlkSub (Finset.mem_filter.mp hxCut).1
                · exact (Finset.mem_sdiff.mp ((hBranchSpec _ hxCut).1.1 hvBr)).1
              · exact hBlkSub (hCoreG.1.2 v (List.mem_of_mem_tail hvC))
            · rcases Finset.mem_insert.mp (hqRSub.2 v (List.mem_reverse.mp (List.mem_of_mem_tail hvR))) with rfl | hvBr
              · exact hBlkSub (Finset.mem_filter.mp hyCut).1
              · exact (Finset.mem_sdiff.mp ((hBranchSpec _ hyCut).1.1 hvBr)).1
          · simp only [List.length_append, List.length_tail, hCoreLen]; omega
    obtain ⟨inner, aEnd, bEnd, hInnerSub, hInnerH, hInnerE, hAdjA, hAdjB, hInnerLen⟩ := hLiftInner
    have huANotComp : uA ∉ comp := Finset.disjoint_right.mp hDisjCompCyc huAC
    have huBNotComp : uB ∉ comp := Finset.disjoint_right.mp hDisjCompCyc huBC
    have hLifted := isThroughPath_of_inner_path hThrough.2.1 huANotComp huBNotComp hAdjA hAdjB
      hInnerSub hInnerH hInnerE
    have hBound := hSys.1.2.2 posA posB ([uA] ++ inner ++ [uB]) hLifted
    simp only [List.length_append, List.length_singleton] at hBound
    omega
  -- 4. Every `v ∈ blk` has a `4`-fan to `cyc.toFinset` in `graftG`!
  have hCutNbrsGraft : ∀ x ∈ cutSet,
      neighborsIn G cyc.toFinset (wit x) ⊆ neighborsIn graftG cyc.toFinset x := by
    intro x hx c hc
    rw [mem_neighborsIn] at hc ⊢
    refine ⟨hc.1, ?_⟩
    have hxNeC : x ≠ c := fun h => Finset.disjoint_left.mp hDisjBlkCyc (Finset.mem_filter.mp hx).1 (h ▸ hc.1)
    exact ⟨hxNeC, Or.inr (Or.inl ⟨hx, hc.1, hc.2⟩)⟩
  have hFansGraft : ∀ v ∈ blk, HasFanTo graftG v cyc.toFinset 4 := by
    intro v hvBlk
    by_cases hvCut : v ∈ cutSet
    · -- `v ∈ cutSet`: pick `4` distinct neighbors of `wit v` on `cyc`!
      have hCardGe : 4 ≤ (neighborsIn G cyc.toFinset (wit v)).card := by
        have := (hBranchSpec v hvCut).2.2.2; unfold degIn at this; omega
      obtain ⟨sub, hSubNbr, hSubCard⟩ := Finset.exists_subset_card_eq hCardGe
      let enum : Fin 4 ≃ {w // w ∈ sub} :=
        (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hSubCard)).symm
      refine ⟨fun idx => [v, (enum idx).val], fun idx => ?_, fun iA iB hNe w hwA hwB => ?_⟩
      · have hMem := hSubNbr (enum idx).property
        have hAdj := (mem_neighborsIn.mp (hCutNbrsGraft v hvCut hMem)).2
        refine ⟨isSimplePath_pair hAdj, by simp, rfl,
          ⟨(enum idx).val, (mem_neighborsIn.mp hMem).1, rfl⟩, fun z hz => ?_⟩
        have hzEq : z = v := by simpa using hz
        exact hzEq ▸ Finset.disjoint_left.mp hDisjBlkCyc hvBlk
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwA hwB
        rcases hwA with rfl | rfl
        · rfl
        · rcases hwB with rfl | hEq
          · rfl
          · exfalso; exact hNe (enum.injective (Subtype.ext hEq))
    · -- `v ∈ blk \ cutSet`: project `v`'s `4`-fan in `G`!
      obtain ⟨fan, hFanOk, hFanDisj⟩ := hSys.2 v (hBlkSub hvBlk)
      -- For each `idx : Fin 4`, either `fan idx` stays in `blk` up to its cycle endpoint `dst`,
      -- OR it has a first exit `m` where `(fan idx)[m] ∈ cutSet` and `subpath (fan idx) 0 m` stays in `blk`!
      have hClassify : ∀ idx : Fin 4,
          (IsSimplePath graftG (fan idx) ∧ 2 ≤ (fan idx).length ∧ (fan idx).head? = some v ∧
            (∃ dst ∈ cyc.toFinset, (fan idx).getLast? = some dst) ∧
            (∀ w ∈ (fan idx).dropLast, w ∉ cyc.toFinset)) ∨
          (∃ (pref : List V) (xCut : V),
            PathInSubgraph graftG blk pref ∧ pref.head? = some v ∧ pref.getLast? = some xCut ∧
            xCut ∈ cutSet ∧ (∀ w ∈ pref, w ∈ fan idx)) := by
        intro idx
        obtain ⟨hpP, hpLen, hpH, ⟨dst, hDstC, hpE⟩, hpAv⟩ := hFanOk idx
        have hpDropComp := fan_init_subset_comp hSys.1.2.1 (hBlkSub hvBlk) hpP hpH hpAv
        have hpElemComp : ∀ (k : ℕ) (hk : k + 1 < (fan idx).length), (fan idx)[k]'(by omega) ∈ comp := by
          intro k hk
          have hkD : k < (fan idx).dropLast.length := by rw [List.length_dropLast]; omega
          have hGet : (fan idx).dropLast[k]'hkD = (fan idx)[k]'(by omega) := List.getElem_dropLast hkD
          exact hpDropComp _ (hGet ▸ List.getElem_mem hkD)
        have hpStart : (fan idx)[0]'(by omega) = v := isSimplePath_head_getElem ⟨hpP, hpH, hpE⟩ (by omega)
        have hpStop : (fan idx)[(fan idx).length - 1]'(by omega) = dst :=
          isSimplePath_end_getElem ⟨hpP, hpH, hpE⟩ (by omega)
        by_cases hAllBlk : ∀ (k : ℕ) (hk : k + 1 < (fan idx).length), (fan idx)[k]'(by omega) ∈ blk
        · left
          refine ⟨⟨hpP.1, hpP.2.1, fun k hk => ?_⟩, hpLen, hpH, ⟨dst, hDstC, hpE⟩, hpAv⟩
          have hL : (fan idx)[k]'(by omega) ∈ blk ∪ cyc.toFinset := Finset.mem_union_left _ (hAllBlk k hk)
          have hR : (fan idx)[k + 1]'hk ∈ blk ∪ cyc.toFinset := by
            by_cases hEndK : k + 1 = (fan idx).length - 1
            · exact Finset.mem_union_right _ (by simpa only [hEndK, hpStop] using hDstC)
            · exact Finset.mem_union_left _ (hAllBlk (k + 1) (by omega))
          exact hLiftEdge hL hR (hpP.2.2 k hk)
        · right
          push Not at hAllBlk
          have hExitEx : ∃ k : ℕ, ∃ hk : k + 1 < (fan idx).length, (fan idx)[k]'(by omega) ∉ blk := hAllBlk
          let hit := Nat.find hExitEx
          obtain ⟨hHitLt, hHitNot⟩ := Nat.find_spec hExitEx
          have hHitPos : 0 < hit := by
            by_contra hLe; have hEqZ : hit = 0 := by omega
            have hF : Nat.find hExitEx = 0 := hEqZ
            have hNotZ : (fan idx)[0]'(isSimplePath_length_pos hpP) ∉ blk := by simpa only [hF] using hHitNot
            exact hNotZ (hpStart ▸ hvBlk)
          have hPrefBlk : ∀ (k : ℕ) (hk : k ≤ hit - 1), (fan idx)[k]'(by omega) ∈ blk := by
            intro k hk; by_contra hNot; exact Nat.find_min hExitEx (by omega) ⟨by omega, hNot⟩
          have hExitEdge : G.Adj ((fan idx)[hit - 1]'(by omega)) ((fan idx)[hit]'(by omega)) := by
            have hE := hpP.2.2 (hit - 1) (by omega)
            have hS : hit - 1 + 1 = hit := by omega
            simpa only [hS] using hE
          have hxInCut : (fan idx)[hit - 1]'(by omega) ∈ cutSet :=
            Finset.mem_filter.mpr ⟨hPrefBlk (hit - 1) (le_refl _),
              (fan idx)[hit]'(by omega), Finset.mem_sdiff.mpr ⟨hpElemComp hit hHitLt, hHitNot⟩, hExitEdge⟩
          let pref := subpath (fan idx) 0 (hit - 1)
          have hPrefSub := isSimplePathBetween_subpath hpP (Nat.zero_le _) (by omega : hit - 1 < (fan idx).length)
          have hPrefLen : pref.length = hit := by
            dsimp only [pref]; rw [subpath_length (Nat.zero_le _) (by omega)]; omega
          have hPrefGet : ∀ (k : ℕ) (hk : k < pref.length), pref[k]'hk = (fan idx)[k]'(by omega) :=
            fun k hk => by dsimp only [pref]; simpa using subpath_getElem hk
          refine ⟨pref, (fan idx)[hit - 1]'(by omega),
            ⟨⟨hPrefSub.1.1, hPrefSub.1.2.1, fun k hk => ?_⟩, fun w hw => ?_⟩,
            hpStart ▸ hPrefSub.2.1, hPrefSub.2.2, hxInCut, fun w hw => subpath_mem hw⟩
          · rw [hPrefGet k (by omega), hPrefGet (k + 1) hk]
            exact hLiftEdge (Finset.mem_union_left _ (hPrefBlk k (by omega)))
              (Finset.mem_union_left _ (hPrefBlk (k + 1) (by omega))) (hpP.2.2 k (by omega))
          · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
            rw [hPrefGet k hk]; exact hPrefBlk k (by omega)
      -- Greedy selection of distinct cycle endpoints for the `≤ 4` truncated paths!
      -- Keep the original `cyc` endpoints of all direct (untruncated) paths in `usedBase`, then assign
      -- distinct endpoints sequentially to the truncated indices!
      let directSet : Finset (Fin 4) := Finset.univ.filter (fun idx =>
        IsSimplePath graftG (fan idx) ∧ 2 ≤ (fan idx).length ∧ (fan idx).head? = some v ∧
          (∃ dst ∈ cyc.toFinset, (fan idx).getLast? = some dst) ∧
          (∀ w ∈ (fan idx).dropLast, w ∉ cyc.toFinset))
      have hDirectDst : ∀ idx : Fin 4, idx ∈ directSet →
          ∃ dst ∈ cyc.toFinset, (fan idx).getLast? = some dst :=
        fun idx hi => (Finset.mem_filter.mp hi).2.2.2.2.1
      let dirEnd : Fin 4 → Option V := fun idx =>
        if hi : idx ∈ directSet then some (hDirectDst idx hi).choose else none
      have hTruncEx : ∀ (k : ℕ) (hk : k ≤ 4),
          ∃ (f : Fin k → List V) (endC : Fin k → V),
            (∀ j : Fin k,
              IsSimplePath graftG (f j) ∧ 2 ≤ (f j).length ∧ (f j).head? = some v ∧
              endC j ∈ cyc.toFinset ∧ (f j).getLast? = some (endC j) ∧
              (∀ w ∈ (f j).dropLast, w ∉ cyc.toFinset ∧ w ∈ fan ⟨j.val, by omega⟩) ∧
              (∀ (idx : Fin 4) (hD : idx ∈ directSet), idx.val ≠ j.val →
                endC j ≠ (hDirectDst idx hD).choose) ∧
              (∀ (hD : (⟨j.val, by omega⟩ : Fin 4) ∈ directSet),
                endC j = (hDirectDst ⟨j.val, by omega⟩ hD).choose)) ∧
            (∀ jA jB : Fin k, jA ≠ jB → endC jA ≠ endC jB) := by
        intro k
        induction k with
        | zero =>
          intro _
          exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
        | succ m ih =>
          intro hm
          obtain ⟨fBack, endBack, hBackOk, hBackInj⟩ := ih (by omega)
          let idxM : Fin 4 := ⟨m, by omega⟩
          have hChoiceM : ∃ (pathM : List V) (endM : V),
              IsSimplePath graftG pathM ∧ 2 ≤ pathM.length ∧ pathM.head? = some v ∧
              endM ∈ cyc.toFinset ∧ pathM.getLast? = some endM ∧
              (∀ w ∈ pathM.dropLast, w ∉ cyc.toFinset ∧ w ∈ fan idxM) ∧
              (∀ (idx : Fin 4) (hD : idx ∈ directSet), idx.val ≠ m → endM ≠ (hDirectDst idx hD).choose) ∧
              (∀ (hD : idxM ∈ directSet), endM = (hDirectDst idxM hD).choose) ∧
              (∀ j : Fin m, endM ≠ endBack j) := by
            by_cases hDirM : idxM ∈ directSet
            · have hSpec := (Finset.mem_filter.mp hDirM).2
              let dstM := (hDirectDst idxM hDirM).choose
              have hDstMSpec := (hDirectDst idxM hDirM).choose_spec
              refine ⟨fan idxM, dstM, hSpec.1, hSpec.2.1, hSpec.2.2.1, hDstMSpec.1, hDstMSpec.2,
                fun w hw => ⟨hSpec.2.2.2.2 w hw, List.mem_of_mem_dropLast hw⟩, ?_, fun _ => rfl, ?_⟩
              · intro idx hD hNe hEq
                have hMemA : dstM ∈ fan idxM := List.mem_of_getLast? hDstMSpec.2
                have hMemB : dstM ∈ fan idx := hEq ▸ List.mem_of_getLast? (hDirectDst idx hD).choose_spec.2
                have hEqV := hFanDisj idxM idx (fun h => hNe (congrArg Fin.val h).symm) dstM hMemA hMemB
                exact Finset.disjoint_left.mp hDisjBlkCyc hvBlk (hEqV ▸ hDstMSpec.1)
              · intro j hEq
                exact (hBackOk j).2.2.2.2.2.2.1 idxM hDirM (by dsimp [idxM]; have := j.isLt; omega) hEq.symm
            · have hTr := (hClassify idxM).resolve_left (fun h => hDirM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
              obtain ⟨pref, xCut, hPrefSub, hPrefH, hPrefE, hxCut, hPrefInFan⟩ := hTr
              let avoidA : Finset V :=
                (directSet.filter (fun idx => m < idx.val)).attach.image
                  (fun x => (hDirectDst x.val (Finset.mem_filter.mp x.property).1).choose)
              let avoidB : Finset V := (Finset.univ : Finset (Fin m)).image endBack
              have hAvoidCard : (avoidA ∪ avoidB).card ≤ 3 := by
                have hUn := Finset.card_union_le avoidA avoidB
                have hCardA : avoidA.card ≤ (directSet.filter (fun idx => m < idx.val)).card := by
                  dsimp only [avoidA]
                  calc
                    _ ≤ (directSet.filter (fun idx => m < idx.val)).attach.card := Finset.card_image_le
                    _ = _ := Finset.card_attach
                have hSubRange : (directSet.filter (fun idx => m < idx.val)).card ≤ 3 - m := by
                  have hSub : (directSet.filter (fun idx => m < idx.val)).image Fin.val ⊆ Finset.Ico (m + 1) 4 := by
                    intro t ht
                    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
                    have hGt := (Finset.mem_filter.mp hi).2
                    exact Finset.mem_Ico.mpr ⟨by omega, i.isLt⟩
                  have hLe := Finset.card_le_card hSub
                  rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hLe
                  omega
                have hCardB : avoidB.card ≤ m := by
                  calc
                    avoidB.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
                    _ = m := Finset.card_fin m
                omega
              have hCandGe : 4 ≤ (neighborsIn G cyc.toFinset (wit xCut)).card := by
                have := (hBranchSpec xCut hxCut).2.2.2; unfold degIn at this; omega
              have hPickEx : ∃ c ∈ neighborsIn G cyc.toFinset (wit xCut), c ∉ avoidA ∪ avoidB := by
                by_contra hAll; push Not at hAll
                have := Finset.card_le_card hAll; omega
              obtain ⟨c, hcNbr, hcNotAv⟩ := hPickEx
              have hcCyc : c ∈ cyc.toFinset := (mem_neighborsIn.mp hcNbr).1
              have hAdjXC : graftG.Adj xCut c := (mem_neighborsIn.mp (hCutNbrsGraft xCut hxCut hcNbr)).2
              have hcNotPref : c ∉ pref := fun h =>
                Finset.disjoint_left.mp hDisjBlkCyc (hPrefSub.2 c h) hcCyc
              have hApp := isSimplePathBetween_append_tail ⟨hPrefSub.1, hPrefH, hPrefE⟩
                (isSimplePathBetween_pair hAdjXC) (by
                  intro w hwP hwR
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hwR
                  rcases hwR with rfl | rfl
                  · rfl
                  · exact absurd hwP hcNotPref)
              have hPrefPos := isSimplePath_length_pos hPrefSub.1
              refine ⟨pref ++ [c], c, hApp.1, by simp; omega, hApp.2.1, hcCyc, hApp.2.2, ?_, ?_,
                fun hD => absurd hD hDirM, ?_⟩
              · intro w hw
                have hDropEq : (pref ++ [c]).dropLast = pref := by simp [List.dropLast_append_of_ne_nil]
                rw [hDropEq] at hw
                exact ⟨Finset.disjoint_left.mp hDisjBlkCyc (hPrefSub.2 w hw), hPrefInFan w hw⟩
              · intro idx hD hNe hEq
                by_cases hLt : m < idx.val
                · apply hcNotAv
                  refine Finset.mem_union_left _ (Finset.mem_image.mpr
                    ⟨⟨idx, Finset.mem_filter.mpr ⟨hD, hLt⟩⟩, Finset.mem_attach _ _, hEq.symm⟩)
                · have hIdxLtM : idx.val < m := by omega
                  have hEqBack := (hBackOk ⟨idx.val, hIdxLtM⟩).2.2.2.2.2.2.2 hD
                  apply hcNotAv
                  exact Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨⟨idx.val, hIdxLtM⟩, Finset.mem_univ _, hEqBack.trans hEq.symm⟩)
              · intro j hEq
                exact hcNotAv (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hEq.symm⟩))
          obtain ⟨pathM, endM, hPM, hPLen, hPH, hEndCyc, hPE, hPDrop, hPNotDir, hPDirEq, hPNotBack⟩ := hChoiceM
          let fExt : Fin (m + 1) → List V := fun j =>
            if hj : j.val < m then fBack ⟨j.val, hj⟩ else pathM
          let endExt : Fin (m + 1) → V := fun j =>
            if hj : j.val < m then endBack ⟨j.val, hj⟩ else endM
          refine ⟨fExt, endExt, fun j => ?_, fun jA jB hNe => ?_⟩
          · dsimp only [fExt, endExt]
            split_ifs with hj
            · exact hBackOk ⟨j.val, hj⟩
            · have hjEq : j.val = m := by have := j.isLt; omega
              have hFinEq : (⟨j.val, by omega⟩ : Fin 4) = idxM := Fin.ext hjEq
              exact ⟨hPM, hPLen, hPH, hEndCyc, hPE,
                fun w hw => by simpa [hFinEq] using hPDrop w hw,
                fun idx hD hNe => hPNotDir idx hD (by omega),
                fun hD => by simpa [hFinEq] using hPDirEq (hFinEq ▸ hD)⟩
          · dsimp only [endExt]
            split_ifs with hA hB hB'
            · exact hBackInj ⟨jA.val, hA⟩ ⟨jB.val, hB⟩ (fun h => hNe (Fin.ext (Fin.mk.inj h)))
            · exact (hPNotBack ⟨jA.val, hA⟩).symm
            · exact hPNotBack ⟨jB.val, hB'⟩
            · exfalso; have := jA.isLt; have := jB.isLt; exact hNe (Fin.ext (by omega))
      obtain ⟨fAll, endAll, hAllOk, hAllInj⟩ := hTruncEx 4 (le_refl 4)
      refine ⟨fAll, fun idx => ?_, fun iA iB hNe w hwA hwB => ?_⟩
      · obtain ⟨hP, hL, hH, hEC, hE, hDr, _, _⟩ := hAllOk idx
        exact ⟨hP, hL, hH, ⟨endAll idx, hEC, hE⟩, fun w hw => (hDr w hw).1⟩
      · have hDropOrEnd : ∀ (idx : Fin 4) (x : V), x ∈ fAll idx →
            x ∈ (fAll idx).dropLast ∨ x = endAll idx := by
          intro idx x hx
          obtain ⟨hP, hL, hH, hEC, hE, _, _, _⟩ := hAllOk idx
          obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hx
          by_cases hkEnd : k = (fAll idx).length - 1
          · right
            have hStop := isSimplePath_end_getElem ⟨hP, hH, hE⟩ (by omega)
            exact hEq.symm.trans (by simpa [hkEnd] using hStop)
          · left
            have hkDrop : k < (fAll idx).dropLast.length := by rw [List.length_dropLast]; omega
            have hGet : (fAll idx).dropLast[k]'hkDrop = (fAll idx)[k]'hk := List.getElem_dropLast hkDrop
            rw [← hEq, ← hGet]; exact List.getElem_mem hkDrop
        rcases hDropOrEnd iA w hwA with hwADrop | hwAEnd
        · rcases hDropOrEnd iB w hwB with hwBDrop | hwBEnd
          · exact hFanDisj iA iB hNe w ((hAllOk iA).2.2.2.2.2.1 w hwADrop).2
              ((hAllOk iB).2.2.2.2.2.1 w hwBDrop).2
          · exfalso
            have hNotC := ((hAllOk iA).2.2.2.2.2.1 w hwADrop).1
            exact hNotC (hwBEnd ▸ (hAllOk iB).2.2.2.1)
        · rcases hDropOrEnd iB w hwB with hwBDrop | hwBEnd
          · exfalso
            have hNotC := ((hAllOk iB).2.2.2.2.2.1 w hwBDrop).1
            exact hNotC (hwAEnd ▸ (hAllOk iA).2.2.2.1)
          · exact absurd (hwAEnd.symm.trans hwBEnd) (hAllInj iA iB hNe)
  -- Counting argument in `(graftG, cyc, blk)`:
  have hSysGraft : IsTripleSystem graftG cyc blk 4 := ⟨hLocalGraft, hFansGraft⟩
  have hMatch := exists_indep_edges_to_cycle hSysGraft hBlkCard
  obtain ⟨strongSet, hStrong, hStrongGe, hStrongMax⟩ :=
    exists_max_strongAttachment hCycGraft.2.1 (by omega) hMatch
  let weakSet := openNeighborhood graftG blk cyc.toFinset \ strongSet
  have hCycBound := cycle_len_ge_strong_weak hLocalGraft hStrong (innerMin := 2)
    (fun a ha b hb hNe => exists_detour_path_in_biconnected_subgraph hBlkBiGraft ha hb hNe)
  by_cases hStrongBig : degBound - 2 ≤ strongSet.card
  · omega
  · -- Pick two distinct cut-vertices `xA ≠ xB` in `cutSet`!
    have hCutGe' : 2 ≤ cutSet.card := hCutGe
    obtain ⟨xA, hxA⟩ := Finset.card_pos.mp (by omega : 0 < cutSet.card)
    have hExB : ∃ xB ∈ cutSet, xB ≠ xA := by
      by_contra hNone; push Not at hNone
      have hSub : cutSet ⊆ {xA} := fun y hy => Finset.mem_singleton.mpr (hNone y hy)
      have := Finset.card_le_card hSub; simp at this; omega
    obtain ⟨xB, hxB, hxNe⟩ := hExB
    let wA := neighborsIn graftG cyc.toFinset xA \ strongSet
    let wB := neighborsIn graftG cyc.toFinset xB \ strongSet
    have hSubWA : wA ⊆ weakSet := by
      intro c hc
      rw [Finset.mem_sdiff] at hc ⊢
      exact ⟨mem_openNeighborhood.mpr ⟨(mem_neighborsIn.mp hc.1).1, xA, (Finset.mem_filter.mp hxA).1,
        (mem_neighborsIn.mp hc.1).2⟩, hc.2⟩
    have hSubWB : wB ⊆ weakSet := by
      intro c hc
      rw [Finset.mem_sdiff] at hc ⊢
      exact ⟨mem_openNeighborhood.mpr ⟨(mem_neighborsIn.mp hc.1).1, xB, (Finset.mem_filter.mp hxB).1,
        (mem_neighborsIn.mp hc.1).2⟩, hc.2⟩
    have hDisjW : Disjoint wA wB := by
      rw [Finset.disjoint_left]
      intro c hcA hcB
      have hDegEq := weak_attachment_deg_eq_unit hCycGraft.2.1 hStrong hStrongMax (hSubWA hcA)
      have hSubPair : ({xA, xB} : Finset V) ⊆ neighborsIn graftG blk c := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_neighborsIn.mpr ⟨(Finset.mem_filter.mp hxA).1,
            SimpleGraph.Adj.symm (mem_neighborsIn.mp (Finset.mem_sdiff.mp hcA).1).2⟩
        · exact mem_neighborsIn.mpr ⟨(Finset.mem_filter.mp hxB).1,
            SimpleGraph.Adj.symm (mem_neighborsIn.mp (Finset.mem_sdiff.mp hcB).1).2⟩
      have hLe := Finset.card_le_card hSubPair
      rw [Finset.card_pair hxNe.symm] at hLe
      unfold degIn at hDegEq
      omega
    have hCardA : degBound - 2 - strongSet.card ≤ wA.card := by
      have hNbrGe : degBound - 2 ≤ (neighborsIn graftG cyc.toFinset xA).card :=
        le_trans (hBranchSpec xA hxA).2.2.2 (Finset.card_le_card (hCutNbrsGraft xA hxA))
      have hDiff := Finset.card_sdiff_add_card_inter (neighborsIn graftG cyc.toFinset xA) strongSet
      have hIntLe := Finset.card_le_card (Finset.inter_subset_right :
        neighborsIn graftG cyc.toFinset xA ∩ strongSet ⊆ strongSet)
      dsimp only [wA]; omega
    have hCardB : degBound - 2 - strongSet.card ≤ wB.card := by
      have hNbrGe : degBound - 2 ≤ (neighborsIn graftG cyc.toFinset xB).card :=
        le_trans (hBranchSpec xB hxB).2.2.2 (Finset.card_le_card (hCutNbrsGraft xB hxB))
      have hDiff := Finset.card_sdiff_add_card_inter (neighborsIn graftG cyc.toFinset xB) strongSet
      have hIntLe := Finset.card_le_card (Finset.inter_subset_right :
        neighborsIn graftG cyc.toFinset xB ∩ strongSet ⊆ strongSet)
      dsimp only [wB]; omega
    have hWeakGe : wA.card + wB.card ≤ weakSet.card := by
      rw [← Finset.card_union_of_disjoint hDisjW]
      exact Finset.card_le_card (Finset.union_subset hSubWA hSubWB)
    dsimp only [weakSet] at hWeakGe
    omega

end BiconnectedBlocksAndNonEndBlock

section LocalBondyFour

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Local circumference bound at `k = 4` (for all `n`)**:
in any `4`-triple system `(G, cyc, comp)` with `∀ v ∈ comp, degBound ≤ G.degree v`,
`Fintype.card V + 12 ≤ 5 * degBound`, and `4 ≤ maxPathVertices G comp`,
we have `4 * (degBound - 2) ≤ cyc.length`. -/
theorem local_circumference_bound_four {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {comp : Finset V} {degBound : ℕ}
    (hSys : IsTripleSystem G cyc comp 4)
    (hDeg : ∀ v ∈ comp, degBound ≤ G.degree v)
    (hOrder : Fintype.card V + 12 ≤ 5 * degBound)
    (hPath : 4 ≤ maxPathVertices G comp) :
    4 * (degBound - 2) ≤ cyc.length := by
  classical
  obtain ⟨hDegGe, _, _⟩ := degBound_ge_six_of_four_tripleSystem hSys hOrder hPath
  -- Short longest path (`p ≤ degBound - 3`) via `short_path_cycle_bound` at `width = 4`
  by_cases hShortP : maxPathVertices G comp + 4 ≤ degBound + 1
  · have hBound := short_path_cycle_bound hSys.1 (width := 4) (by omega) hDeg (by omega) hShortP
    omega
  · -- Long path (`degBound - 2 ≤ maxPathVertices G comp`)
    have hPathGe : degBound - 2 ≤ maxPathVertices G comp := by omega
    by_cases hHasLongCyc : ∃ c : List V, IsSimpleCycle G c ∧ (∀ v ∈ c, v ∈ comp) ∧ 4 ≤ c.length
    · -- Pick a maximal biconnected induced subgraph `blk ⊆ comp` of order at least `4`!
      obtain ⟨c, hCyc, hCycComp, hCycLen⟩ := hHasLongCyc
      let cands := comp.powerset.filter (fun B => IsVertexConnectedSubgraph G B 2 ∧ 4 ≤ B.card)
      have hSeedMem : c.toFinset ∈ cands := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨fun v hv => hCycComp v (List.mem_toFinset.mp hv),
          isVertexConnectedSubgraph_of_cycle hCyc hCycLen, ?_⟩
        rw [List.toFinset_card_of_nodup hCyc.2.1]; exact hCycLen
      obtain ⟨blk, hBlkMem, hBlkMax⟩ := Finset.exists_max_image cands Finset.card ⟨c.toFinset, hSeedMem⟩
      rw [Finset.mem_filter, Finset.mem_powerset] at hBlkMem
      obtain ⟨hBlkSub, hBlkBi, hBlkCard⟩ := hBlkMem
      by_cases hBlkAll : blk = comp
      · subst hBlkAll
        exact biconnected_comp_cycle_bound_four hSys hBlkBi hBlkCard hDeg
      · -- `(comp \ blk).Nonempty`! Check `cutSet`!
        let cutSet := blk.filter (fun x => ∃ w ∈ comp \ blk, G.Adj x w)
        have hOutNe : (comp \ blk).Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmpty
          exact hBlkAll (Finset.Subset.antisymm hBlkSub hEmpty)
        have hCutNe : cutSet.Nonempty := by
          obtain ⟨wOut, hwOut⟩ := hOutNe
          have hBlkNe : blk.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨bIn, hbIn⟩ := hBlkNe
          obtain ⟨walk, hWalkSub, hWalkH, hWalkE⟩ :=
            hSys.1.2.1.2.1.2 bIn (hBlkSub hbIn) wOut (Finset.mem_sdiff.mp hwOut).1
          have hWalkPos := isSimplePath_length_pos hWalkSub.1
          have hExitEx : ∃ k : ℕ, ∃ hk : k < walk.length, walk[k]'hk ∉ blk :=
            ⟨walk.length - 1, by omega, by
              rw [isSimplePath_end_getElem ⟨hWalkSub.1, hWalkH, hWalkE⟩ hWalkPos]
              exact (Finset.mem_sdiff.mp hwOut).2⟩
          let hit := Nat.find hExitEx
          obtain ⟨hHitLt, hHitNot⟩ := Nat.find_spec hExitEx
          have hHitPos : 0 < hit := by
            by_contra hLe; have hZ : hit = 0 := by omega
            have hStart := isSimplePath_head_getElem ⟨hWalkSub.1, hWalkH, hWalkE⟩ hWalkPos
            have hF : Nat.find hExitEx = 0 := hZ
            exact (by simpa only [hF] using hHitNot : walk[0]'hWalkPos ∉ blk) (hStart ▸ hbIn)
          have hBackBlk : walk[hit - 1]'(by omega) ∈ blk := by
            by_contra hNot; exact Nat.find_min hExitEx (by omega) ⟨by omega, hNot⟩
          have hAdj : G.Adj (walk[hit - 1]'(by omega)) (walk[hit]'hHitLt) := by
            have hE := hWalkSub.1.2.2 (hit - 1) (by omega)
            have hS : hit - 1 + 1 = hit := by omega
            simpa only [hS] using hE
          exact ⟨walk[hit - 1]'(by omega), Finset.mem_filter.mpr ⟨hBackBlk, walk[hit]'hHitLt,
            Finset.mem_sdiff.mpr ⟨hWalkSub.2 _ (List.getElem_mem hHitLt), hHitNot⟩, hAdj⟩⟩
        by_cases hCutUnit : cutSet.card = 1
        · -- `blk` is an end-block of `comp` of order `≥ 4`!
          obtain ⟨cutV, hCutEq⟩ := Finset.card_eq_one.mp hCutUnit
          have hCutMem : cutV ∈ blk := (Finset.mem_filter.mp (hCutEq ▸ Finset.mem_singleton_self cutV)).1
          have hInsEq : insert cutV (blk.erase cutV) = blk := Finset.insert_erase hCutMem
          have hEnd : IsEndBlock G comp cutV (blk.erase cutV) := by
            refine ⟨hBlkSub hCutMem, Finset.erase_subset_erase cutV hBlkSub, ?_, ?_, ?_⟩
            · refine ⟨Finset.erase_subset_erase cutV hBlkSub, ?_, fun u hu v hv hAdj => ?_⟩
              · simpa [Finset.sdiff_singleton_eq_erase] using hBlkBi.2 {cutV} (by simp)
              · rw [Finset.mem_erase] at hu hv
                by_cases hvBlk : v ∈ blk
                · exact Finset.mem_erase.mpr ⟨hv.1, hvBlk⟩
                · exfalso
                  have huCut : u ∈ cutSet :=
                    Finset.mem_filter.mpr ⟨hu.2, v, Finset.mem_sdiff.mpr ⟨hv.2, hvBlk⟩, hAdj⟩
                  rw [hCutEq, Finset.mem_singleton] at huCut
                  exact hu.1 huCut
            · rwa [hInsEq]
            · rw [hInsEq]
              intro y _
              simpa [Finset.sdiff_singleton_eq_erase] using hBlkBi.2 {y} (by simp)
          exact endblock_cycle_bound_four hSys hEnd (by rwa [hInsEq])
            (fun v hv => hDeg v (hBlkSub (Finset.mem_of_mem_erase hv)))
        · -- `2 ≤ cutSet.card`: either some end-block has size `≥ 4`, or apply `innerBlock_cycle_bound_four`!
          have hCutGe : 2 ≤ cutSet.card := by have := Finset.card_pos.mpr hCutNe; omega
          by_cases hBigEnd : ∃ (cutV : V) (blkInner : Finset V),
              IsEndBlock G comp cutV blkInner ∧ 4 ≤ (insert cutV blkInner).card
          · obtain ⟨cutV, blkInner, hEnd, hBigCard⟩ := hBigEnd
            exact endblock_cycle_bound_four hSys hEnd hBigCard
              (fun v hv => hDeg v (Finset.mem_of_mem_erase (hEnd.2.1 hv)))
          · push Not at hBigEnd
            refine innerBlock_cycle_bound_four hSys hDeg hDegGe hBlkSub hBlkBi hBlkCard ?_ hCutGe ?_
            · intro B hBSub hBBi hBCard
              exact hBlkMax B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBSub, hBBi, hBCard⟩)
            · intro cutV blkInner hEnd
              have := hBigEnd cutV blkInner hEnd; omega
    · -- Low circumference: every simple cycle in `comp` has length at most `3`
      push Not at hHasLongCyc
      exact low_circ_cycle_bound hSys.1 hDeg hDegGe hOrder hPathGe (fun c hc hSub => by
        have := hHasLongCyc c hc hSub; omega)

/-- **Core local theorem (Bondy's 1980 conjecture for `k = 4`, all `n`, in `4`-triple-system form)**:
for every `4`-triple system `(G, cyc, comp)` with `∀ v ∈ comp, degBound ≤ G.degree v` and
`Fintype.card V + 12 ≤ 5 * degBound`, we have `maxPathVertices G comp ≤ 3`. -/
theorem local_bondy_longest_cycle_four_core {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {comp : Finset V} {degBound : ℕ}
    (hSys : IsTripleSystem G cyc comp 4)
    (hDeg : ∀ v ∈ comp, degBound ≤ G.degree v)
    (hOrder : Fintype.card V + 12 ≤ 5 * degBound) :
    maxPathVertices G comp ≤ 3 := by
  by_contra hGt
  have hPathGe : 4 ≤ maxPathVertices G comp := by omega
  have hCycGe := local_circumference_bound_four hSys hDeg hOrder hPathGe
  have hDisj : Disjoint comp cyc.toFinset :=
    Finset.disjoint_of_subset_left hSys.1.2.1.1 Finset.sdiff_disjoint
  have hSumLe : comp.card + cyc.length ≤ Fintype.card V := by
    calc
      comp.card + cyc.length = comp.card + cyc.toFinset.card := by
        rw [List.toFinset_card_of_nodup hSys.1.1.2.1]
      _ = (comp ∪ cyc.toFinset).card := (Finset.card_union_of_disjoint hDisj).symm
      _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card V := Finset.card_univ
  have hCompLe : comp.card + 4 ≤ degBound := by omega
  have hPathLe : maxPathVertices G comp + 5 ≤ degBound + 1 := by
    have := maxPathVertices_le_card G comp; omega
  -- Apply `thm:41` (`short_path_cycle_bound`) at `width = 5`!
  have hFiveBound := short_path_cycle_bound hSys.1 (width := 5) (by omega) hDeg (by omega) hPathLe
  have hCompGe : 4 ≤ comp.card := le_trans hPathGe (maxPathVertices_le_card G comp)
  omega

end LocalBondyFour

end BondyLongestCycle
