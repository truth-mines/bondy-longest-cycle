module

public import BondyLongestCycle.ChallengeDefs
public import BondyLongestCycle.Main

/-!
# Bridge Between Mathlib Walk Definitions and List-Based Longest-Cycle Proofs

Translates Mathlib's `SimpleGraph.Walk.IsCycle`, `SimpleGraph.Walk.IsPath`, `SimpleGraph.induce`,
`SimpleGraph.Connected`, `IsKConnected`, and `circumference` into the list-based `IsVertexConnected`,
`IsLongestCycle`, and `PathInSubgraph` interface of `BondyLongestCycle.Main`, proving the headline
`Challenge.lean` theorem `BondyLongestCycle.global_bondy_longest_cycle_four`.
-/

set_option autoImplicit false

@[expose] public section

namespace BondyLongestCycle

open SimpleGraph Finset

section WalkBridge

private lemma walk_support_head {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : p.support.head? = some u := by
  cases p <;> rfl

private lemma walk_support_getLast {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : p.support.getLast? = some v := by
  induction p with
  | nil => rfl
  | cons _ q ih =>
    have hNe : q.support ≠ [] := q.support_ne_nil
    simp [SimpleGraph.Walk.support_cons, List.getLast?_cons_of_ne_nil hNe, ih]

private lemma walk_support_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) :
    ∀ (idx : ℕ) (hIdx : idx + 1 < p.support.length), G.Adj p.support[idx] p.support[idx + 1] := by
  induction p with
  | nil =>
    intro idx hIdx
    simp at hIdx
  | @cons a b c hAdj q ih =>
    intro idx hIdx
    cases idx with
    | zero =>
      have hHead : q.support.head? = some b := walk_support_head q
      have hPos : 0 < q.support.length := List.length_pos_of_ne_nil q.support_ne_nil
      have h0 : q.support[0]'hPos = b := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hPos] at hHead
        exact Option.some.inj hHead
      simpa [SimpleGraph.Walk.support_cons, h0] using hAdj
    | succ m =>
      simp only [SimpleGraph.Walk.support_cons, List.length_cons] at hIdx
      simpa [SimpleGraph.Walk.support_cons] using ih m (by omega)

private lemma induce_path_to_pathInSubgraph {V : Type*} {G : SimpleGraph V}
    {s : Set V} {sub : Finset V} (hSub : ∀ x : s, x.1 ∈ sub)
    {u v : s} (p : (G.induce s).Walk u v) (hP : p.IsPath) :
    PathInSubgraph G sub (p.support.map Subtype.val) ∧
      (p.support.map Subtype.val).head? = some u.1 ∧
      (p.support.map Subtype.val).getLast? = some v.1 := by
  have hNe : p.support.map Subtype.val ≠ [] := fun h =>
    p.support_ne_nil (List.map_eq_nil_iff.mp h)
  have hNodup : (p.support.map Subtype.val).Nodup :=
    hP.support_nodup.map Subtype.val_injective
  have hAdj : ∀ (idx : ℕ) (hIdx : idx + 1 < (p.support.map Subtype.val).length),
      G.Adj (p.support.map Subtype.val)[idx] (p.support.map Subtype.val)[idx + 1] := by
    intro idx hIdx
    rw [List.length_map] at hIdx
    rw [List.getElem_map, List.getElem_map]
    exact walk_support_adj p idx hIdx
  have hMem : ∀ w ∈ p.support.map Subtype.val, w ∈ sub := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨x, _, rfl⟩
    exact hSub x
  refine ⟨⟨⟨hNe, hNodup, hAdj⟩, hMem⟩, ?_, ?_⟩
  · rw [List.head?_map, walk_support_head]
    rfl
  · rw [List.getLast?_map, walk_support_getLast]
    rfl

private lemma isVertexConnected_of_isKConnected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hG : IsKConnected G k) :
    IsVertexConnected G k := by
  refine ⟨hG.1, fun cut hCut => ?_⟩
  have hConn : (G.induce ((cut : Set V)ᶜ)).Connected := hG.2 cut hCut
  let s : Set V := (cut : Set V)ᶜ
  have hSub : ∀ x : s, x.1 ∈ Finset.univ \ cut := by
    intro x
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨x⟩ := hConn.nonempty
    exact ⟨x.1, hSub x⟩
  · intro u hu v hv
    have hu' : u ∈ s := (Finset.mem_sdiff.mp hu).2
    have hv' : v ∈ s := (Finset.mem_sdiff.mp hv).2
    obtain ⟨w⟩ := hConn ⟨u, hu'⟩ ⟨v, hv'⟩
    let p := w.toPath
    exact ⟨p.1.support.map Subtype.val, induce_path_to_pathInSubgraph hSub p.1 p.2⟩

private lemma isSimpleCycle_of_walk_isCycle {V : Type*} {G : SimpleGraph V}
    {a : V} {C : G.Walk a a} (hC : C.IsCycle) :
    IsSimpleCycle G C.support.dropLast := by
  have hLenSup : C.support.length = C.length + 1 := C.length_support
  have hLenDrop : C.support.dropLast.length = C.length := by
    rw [List.length_dropLast, hLenSup]
    omega
  have hThree : 3 ≤ C.length := hC.three_le_length
  refine ⟨by omega, hC.nodup_dropLast_support, ?_⟩
  intro idx
  have hIdxLt : idx.val < C.length := by omega
  by_cases hLast : idx.val + 1 < C.length
  · have hMod : (idx.val + 1) % C.support.dropLast.length = idx.val + 1 :=
      Nat.mod_eq_of_lt (by omega)
    have h1 : C.support.dropLast[idx.val] = C.support[idx.val]'(by omega) :=
      List.getElem_dropLast (by omega)
    have h2 : C.support.dropLast[(idx.val + 1) % C.support.dropLast.length] =
        C.support[idx.val + 1]'(by omega) := by
      simp only [hMod]
      exact List.getElem_dropLast (by omega)
    rw [h1, h2]
    exact walk_support_adj C idx.val (by omega)
  · have hEqLast : idx.val + 1 = C.support.dropLast.length := by omega
    have hMod : (idx.val + 1) % C.support.dropLast.length = 0 := by
      rw [hEqLast, Nat.mod_self]
    have h1 : C.support.dropLast[idx.val] = C.support[idx.val]'(by omega) :=
      List.getElem_dropLast (by omega)
    have hHead : C.support[0]'(by omega) = a := by
      have hH := walk_support_head C
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hH
      exact Option.some.inj hH
    have hEnd : C.support[idx.val + 1]'(by omega) = a := by
      have hL := walk_support_getLast C
      rw [List.getLast?_eq_getElem?] at hL
      rw [show C.support.length - 1 = idx.val + 1 by omega] at hL
      rw [List.getElem?_eq_getElem (by omega)] at hL
      exact Option.some.inj hL
    have h2 : C.support.dropLast[(idx.val + 1) % C.support.dropLast.length] = a := by
      simp only [hMod]
      rw [List.getElem_dropLast (by omega)]
      exact hHead
    rw [h1, h2]
    have hStep := walk_support_adj C idx.val (by omega)
    exact @Eq.subst _ (fun x => G.Adj (C.support[idx.val]'(by omega)) x) _ _ hEnd hStep

private lemma mem_dropLast_support_iff {V : Type*} {G : SimpleGraph V}
    {a : V} {C : G.Walk a a} (hC : C.IsCycle) (v : V) :
    v ∈ C.support.dropLast ↔ v ∈ C.support := by
  have hNe : C.support ≠ [] := C.support_ne_nil
  have hLenSup : 0 < C.support.length := List.length_pos_of_ne_nil hNe
  have hSplit : C.support.dropLast ++ [C.support.getLast hNe] = C.support :=
    List.dropLast_append_getLast hNe
  have hLastEq : C.support.getLast hNe = a := by
    have hL := walk_support_getLast C
    rw [List.getLast?_eq_some_getLast hNe] at hL
    exact Option.some.inj hL
  have hLenDrop : 0 < C.support.dropLast.length := by
    rw [List.length_dropLast, C.length_support]
    have := hC.three_le_length
    omega
  have haMem : a ∈ C.support.dropLast := by
    have h0 : C.support.dropLast[0]'hLenDrop = a := by
      rw [List.getElem_dropLast hLenDrop]
      have hH := walk_support_head C
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hLenSup] at hH
      exact Option.some.inj hH
    exact @Eq.subst _ (fun x => x ∈ C.support.dropLast) _ _ h0 (List.getElem_mem hLenDrop)
  constructor
  · intro hv
    rw [← hSplit]
    exact List.mem_append_left _ hv
  · intro hv
    rw [← hSplit, List.mem_append, List.mem_singleton, hLastEq] at hv
    rcases hv with h | rfl
    · exact h
    · exact haMem

private def walkOfCycleSuffix {V : Type*} {G : SimpleGraph V} {cyc : List V}
    (hCyc : IsSimpleCycle G cyc) :
    (steps : ℕ) → (hSteps : steps < cyc.length) →
      { p : G.Walk (cyc[cyc.length - 1 - steps]'(by omega)) (cyc[cyc.length - 1]'(by omega)) //
        p.support = cyc.drop (cyc.length - 1 - steps) }
  | 0, hSteps =>
    ⟨SimpleGraph.Walk.nil, by
      have hLast : cyc.length - 1 - 0 = cyc.length - 1 := by omega
      simp only [SimpleGraph.Walk.support_nil, hLast]
      rw [List.drop_eq_getElem_cons (by omega)]
      have hNil : cyc.drop (cyc.length - 1 + 1) = [] := by
        apply List.drop_eq_nil_of_le
        omega
      rw [hNil]⟩
  | steps + 1, hSteps =>
    let tail := walkOfCycleSuffix hCyc steps (by omega)
    let pos := cyc.length - 1 - (steps + 1)
    have hPos : pos < cyc.length := by omega
    have hNext : pos + 1 = cyc.length - 1 - steps := by omega
    have hMod : (pos + 1) % cyc.length = cyc.length - 1 - steps := by
      rw [hNext]
      exact Nat.mod_eq_of_lt (by omega)
    have hAdjRaw : G.Adj cyc[pos] (cyc[(pos + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) :=
      hCyc.2.2 ⟨pos, hPos⟩
    have hAdj : G.Adj (cyc[pos]'hPos) (cyc[cyc.length - 1 - steps]'(by omega)) := by
      simpa [hMod] using hAdjRaw
    ⟨SimpleGraph.Walk.cons hAdj tail.1, by
      simp only [SimpleGraph.Walk.support_cons, tail.2]
      rw [List.drop_eq_getElem_cons hPos]
      congr 1
      rw [hNext]⟩

private lemma walk_mem_edges_iff_getElem {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (e : Sym2 V) :
    e ∈ p.edges ↔
      ∃ (j : ℕ) (hj : j + 1 < p.support.length), e = s(p.support[j], p.support[j + 1]) := by
  induction p with
  | nil =>
    simp
  | @cons a b c hAdj q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, ih, SimpleGraph.Walk.support_cons,
      List.length_cons]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · refine ⟨0, by have := q.support_ne_nil; have := List.length_pos_of_ne_nil this; omega, ?_⟩
        have hHead := walk_support_head q
        have hPos : 0 < q.support.length := List.length_pos_of_ne_nil q.support_ne_nil
        have h0 : q.support[0]'hPos = b := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hPos] at hHead
          exact Option.some.inj hHead
        simp [h0]
      · exact ⟨j + 1, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero =>
        left
        have hHead := walk_support_head q
        have hPos : 0 < q.support.length := List.length_pos_of_ne_nil q.support_ne_nil
        have h0 : q.support[0]'hPos = b := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hPos] at hHead
          exact Option.some.inj hHead
        simp [h0]
      | succ m =>
        right
        exact ⟨m, by omega, rfl⟩

private lemma walk_isCycle_of_isSimpleCycle {V : Type*} {G : SimpleGraph V}
    {cyc : List V} (hCyc : IsSimpleCycle G cyc) :
    ∃ (b : V) (w : G.Walk b b), w.IsCycle ∧ w.length = cyc.length := by
  have hThree : 3 ≤ cyc.length := hCyc.1
  let built := walkOfCycleSuffix hCyc (cyc.length - 1) (by omega)
  have hZero : cyc.length - 1 - (cyc.length - 1) = 0 := by omega
  let p : G.Walk (cyc[0]'(by omega)) (cyc[cyc.length - 1]'(by omega)) :=
    built.1.copy (by simp) rfl
  have hpSup : p.support = cyc := by
    have hCopy : p.support = built.1.support := SimpleGraph.Walk.support_copy _ _ _
    rw [hCopy, built.2, hZero, List.drop_zero]
  have hpPath : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by rw [hpSup]; exact hCyc.2.1)
  have hCloseRaw : G.Adj (cyc[cyc.length - 1]'(by omega))
      (cyc[(cyc.length - 1 + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) :=
    hCyc.2.2 ⟨cyc.length - 1, by omega⟩
  have hCloseMod : (cyc.length - 1 + 1) % cyc.length = 0 := by
    have hEq : cyc.length - 1 + 1 = cyc.length := by omega
    rw [hEq, Nat.mod_self]
  have hClose : G.Adj (cyc[cyc.length - 1]'(by omega)) (cyc[0]'(by omega)) := by
    simpa [hCloseMod] using hCloseRaw
  let w : G.Walk (cyc[0]'(by omega)) (cyc[0]'(by omega)) :=
    SimpleGraph.Walk.cons hClose.symm p.reverse
  have hNotMem : s(cyc[0]'(by omega), cyc[cyc.length - 1]'(by omega)) ∉ p.reverse.edges := by
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, walk_mem_edges_iff_getElem]
    rintro ⟨j, hj, hEq⟩
    have hj' : j + 1 < cyc.length := by simpa [hpSup] using hj
    have hEq' : s(cyc[0]'(by omega), cyc[cyc.length - 1]'(by omega)) =
        s(cyc[j]'(by omega), cyc[j + 1]'hj') := by
      simpa [hpSup] using hEq
    rw [Sym2.eq_iff] at hEq'
    have hInj := (List.nodup_iff_injective_getElem.mp hCyc.2.1)
    rcases hEq' with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have hj0 : 0 = j := by
        have := @hInj ⟨0, by omega⟩ ⟨j, by omega⟩ h1
        exact congrArg Fin.val this
      have hj1 : cyc.length - 1 = j + 1 := by
        have := @hInj ⟨cyc.length - 1, by omega⟩ ⟨j + 1, hj'⟩ h2
        exact congrArg Fin.val this
      omega
    · have hj1 : 0 = j + 1 := by
        have := @hInj ⟨0, by omega⟩ ⟨j + 1, hj'⟩ h1
        exact congrArg Fin.val this
      omega
  have hwCyc : w.IsCycle :=
    (SimpleGraph.Walk.cons_isCycle_iff p.reverse hClose.symm).mpr ⟨hpPath.reverse, hNotMem⟩
  have hwLen : w.length = cyc.length := by
    have hpLen : p.length + 1 = cyc.length := by
      rw [← p.length_support, hpSup]
    simp [w, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse, hpLen]
  exact ⟨cyc[0]'(by omega), w, hwCyc, hwLen⟩

private lemma bddAbove_cycleLengths {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove (cycleLengths G) := by
  classical
  refine ⟨Fintype.card V, ?_⟩
  rintro m ⟨b, w, hw, rfl⟩
  have hLen : w.support.dropLast.length = w.length := by
    rw [List.length_dropLast, w.length_support]
    omega
  rw [← hLen]
  exact hw.nodup_dropLast_support.length_le_card

private lemma isLongestCycle_of_circumference {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a : V} {C : G.Walk a a}
    (hC : C.IsCycle) (hlong : C.length = circumference G) :
    IsLongestCycle G C.support.dropLast := by
  refine ⟨isSimpleCycle_of_walk_isCycle hC, ?_⟩
  intro other hOther
  obtain ⟨b, w, hw, hwLen⟩ := walk_isCycle_of_isSimpleCycle hOther
  have hMem : other.length ∈ cycleLengths G := ⟨b, w, hw, hwLen⟩
  have hLe : other.length ≤ circumference G := le_csSup (bddAbove_cycleLengths G) hMem
  have hLenDrop : C.support.dropLast.length = C.length := by
    rw [List.length_dropLast, C.length_support]
    omega
  omega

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
  classical
  have hOrderReal : ((Fintype.card V + 12 : ℕ) : ℝ) ≤ ((5 * G.minDegree : ℕ) : ℝ) := by
    push_cast
    linarith
  have hOrder : Fintype.card V + 12 ≤ 5 * G.minDegree := by
    exact_mod_cast hOrderReal
  have hConn : IsVertexConnected G 4 := isVertexConnected_of_isKConnected hG
  have hLong : IsLongestCycle G C.support.dropLast := isLongestCycle_of_circumference hC hlong
  have hSub : ∀ x : offWalk C, x.1 ∈ Finset.univ \ C.support.dropLast.toFinset := by
    intro x
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [List.mem_toFinset, mem_dropLast_support_iff hC]
    exact x.2
  have hPathIn : PathInSubgraph G (Finset.univ \ C.support.dropLast.toFinset)
      (P.support.map Subtype.val) :=
    (induce_path_to_pathInSubgraph hSub P hP).1
  have hBound := global_bondy_longest_cycle_four_minDegree hConn hOrder hLong
    (P.support.map Subtype.val) hPathIn
  simpa [List.length_map] using hBound

end WalkBridge

end BondyLongestCycle
