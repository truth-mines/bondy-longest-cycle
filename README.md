# Bondy's 1980 Longest-Cycle Conjecture (Minimum-Degree Version) for $k = 4$ (All Orders)

Self-contained Lean 4 (`v4.35.0`) formalization of the minimum-degree version of Bondy's 1980 longest-cycle conjecture for $k = 4$ and every finite graph order $n$, verified with Palomar Comparator using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` outside `Challenge.lean` and zero `native_decide`.

## Headline Theorem

In [`Challenge.lean`](Challenge.lean), stated purely over Mathlib's `SimpleGraph`, `SimpleGraph.Walk.IsCycle`, `SimpleGraph.Walk.IsPath`, `SimpleGraph.induce`, `SimpleGraph.Connected`, and `SimpleGraph.minDegree` (matching [`FormalConjectures/Arxiv/2606.03696/BondyLongestCycles.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2606.03696/BondyLongestCycles.lean) at $k = 4$):

```lean
theorem global_bondy_longest_cycle_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsKConnected G 4)
    (hd : ((Fintype.card V : ℝ) + 12) / 5 ≤ G.minDegree)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = circumference G)
    (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v) (hP : P.IsPath) :
    P.support.length ≤ 3
```

Every $4$-connected finite simple graph $G$ on $n = |V|$ vertices with minimum degree $\delta(G) \ge (n + 12) / 5$ satisfies that for every longest cycle $C$ of $G$, every simple path $P$ in $G - V(C)$ has at most $3$ vertices.

## Mathematical Context and Attribution

- **Bondy (1980)** posed the conjecture in Ore-type degree-sum form ($\sigma_{k+1}(G) \ge n + k(k-1)$); the minimum-degree specialization $\delta(G) \ge \frac{n + k(k-1)}{k+1}$ states that every path in $G - V(C)$ has at most $k - 1$ vertices for every longest cycle $C$ of a $k$-connected $n$-vertex graph.
- **Fan (1990)** (*J. Combin. Theory Ser. B* 49(2), `10.1016/0095-8956(90)90024-t`) proved the average-degree path theorem for $2$-connected graphs and a stronger average-degree local circumference bound implying $|C| \ge 4(\delta_G(H) - 2)$ at $k = 4$. **Jung (1990)** (`10.1007/978-3-642-46908-4_86`), **Nagayama (2003)** (`10.55937/sut/1078825021`, disproving Fan's general average-degree conjecture for $k \ge 5$), and **Vumar and Jung (2005)** (`10.1016/j.disc.2005.03.025`) established surrounding circumference bounds and obstructions.
- **Ma, Ning, and Zhao (2026)** (*Int. Math. Res. Not.* 2026(21), `10.1093/imrn/rnag249`, `arXiv:2606.03696`) introduced the local $k$-triple-system framework (Theorem 2.2), proved an average-degree Bondy–Jackson path theorem with one exception vertex (Theorem 4.1) and a DFS-tree short-path cycle lower bound (Theorem 6.1), and resolved Bondy's minimum-degree conjecture for all $n \ge 5k^2 + 7k$ ($n \ge 108$ at $k = 4$).
- Combining Fan's local circumference bound $|C| \ge 4(\delta_G(H) - 2)$ with Ma–Ning–Zhao's Theorem 6.1 at width $5$ eliminates the large-$n$ threshold at $k = 4$ and settles all finite orders $n$.
- **Related formalizations:** [`FormalConjectures/Arxiv/2606.03696/BondyLongestCycles.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2606.03696/BondyLongestCycles.lean) states Bondy's conjecture and Ma–Ning–Zhao Theorem 1.1 without proofs. Separately, Lech Mazur published an independent Lean 4 formalization on [ProofAtlas](https://proofatlas.ai/formalizations/bondy-longest-cycle-proof/) targeting the general all-$k$ minimum-degree statement (`Bondy.bondy_longest_cycle`). The present repository is an independent from-scratch Lean 4 development at $k = 4$.

## Proof Architecture

The proof in `Solution.lean` (`BondyLongestCycle`) builds every graph-theoretic ingredient from Mathlib's `SimpleGraph` basics without external circumference theorems:

1. [`BondyLongestCycle/ChallengeDefs.lean`](BondyLongestCycle/ChallengeDefs.lean): minimal Mathlib-only definitions (`offWalk`, `IsKConnected`, `cycleLengths`, `circumference`), byte-identical to `Challenge.lean`.
2. [`BondyLongestCycle/GraphBasics.lean`](BondyLongestCycle/GraphBasics.lean): list-based simple paths and cycles, cyclic arc replacement, locally longest cycles, $k$-triple systems, undirected Menger's theorem by edge-count induction, Fan–Menger and König independent-edge matching, subpath spacing, maximal strong attachments and cyclic segment counting, and the Minimal Cut-Component Lemma.
3. [`BondyLongestCycle/AverageDegreePath.lean`](BondyLongestCycle/AverageDegreePath.lean): simultaneous strong induction proving Fan's average-degree path theorem and Ma–Ning–Zhao Theorem 4.1, the through-path bound with one exception vertex, and end-block contraction circumference bounds (`|C| ≥ 4(degBound - 2)` for biconnected components or end-blocks of order at least $4$).
4. [`BondyLongestCycle/DfsTree.lean`](BondyLongestCycle/DfsTree.lean): spanning DFS-tree construction extending a longest path, linked-set degree bounds (non-Hamiltonian and circumference-bounded), and Ma–Ning–Zhao's short-path cycle lower bound (Theorem 6.1).
5. [`BondyLongestCycle/ShortPathBound.lean`](BondyLongestCycle/ShortPathBound.lean): all-orders case split for $4$-triple systems (`degBound ≥ 6`, low-circumference bound when every cycle in $H$ has length $\le 3$, non-end-block grafting when every end-block has order $\le 3$, and the width-$5$ short-path contradiction).
6. [`BondyLongestCycle/Main.lean`](BondyLongestCycle/Main.lean): list-based local `4`-triple-system theorem (`local_bondy_longest_cycle_four`) and global $4$-connected theorem (`global_bondy_longest_cycle_four_minDegree`).
7. [`BondyLongestCycle/WalkBridge.lean`](BondyLongestCycle/WalkBridge.lean): equivalence bridge translating Mathlib's `SimpleGraph.Walk`, `IsKConnected`, `circumference`, and `offWalk` into `Main.lean`, proving `BondyLongestCycle.global_bondy_longest_cycle_four`.

## Scope and Limitations

- This formalization covers the **minimum-degree** form at **$k = 4$** for all finite graph orders $n$.
- Higher connectivity ($k \ge 5$) and Bondy's stronger Ore-type degree-sum conjecture ($\sigma_5(G) \ge n + 12$ on every independent set of size $5$) are not proved in this repository.

## Verification

```bash
lake build Challenge Solution
lake comparator --config comparator.json
```

## License

MIT License (see [`LICENSE`](LICENSE)).
