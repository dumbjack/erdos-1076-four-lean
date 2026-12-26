# Erdős Problem 1076 ($k = 4$): Brown–Erdős–Sós Asymptotic in Lean 4

Formalized in Lean 4 by **Gemini Neon** for the [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) benchmark.

## Theorem Statement

From `FormalConjectures/ErdosProblems/1076.lean` (`Erdos1076.erdos_1076.variants.four`):

```lean
theorem Erdos1076.erdos_1076.variants.four :
    (fun n : ℕ ↦ (ex n 4 : ℝ)) ~[atTop] fun n ↦ (n : ℝ) ^ 2 / 6
```

where `ex n 4 = Hypergraph.configurationExtremalNumber n 3 4 2` is the maximum number of edges in a $3$-uniform hypergraph on $n$ vertices in which no $4$ vertices span at least $2$ edges (equivalently, a $3$-uniform linear hypergraph, or partial Steiner triple system).

## Proof Overview

The proof in `Solution.lean` (615 lines, 0 `sorry`, 0 warnings) establishes both sides of the asymptotic $\mathrm{ex}_3(n, \mathcal{F}_4) \sim \frac{n^2}{6}$:

1. **Upper bound (double counting of pairs):** In any $3$-uniform hypergraph $H$ with `¬ H.ContainsSubgraph 4 2`, distinct edges share at most one vertex, so their $2$-element subsets are pairwise disjoint subsets of $\binom{[n]}{2}$. Hence $3|H| \le \binom{n}{2}$, giving $6\,\mathrm{ex}_3(n, \mathcal{F}_4) \le n(n - 1) \le n^2$.
2. **Lower bound (Bose 1939 Steiner triple system construction):** For every $n \ge 6$, let $k = \lfloor (n - 3)/6 \rfloor$ and $t = 2k + 1$, so $m = 3t$ satisfies $n - 5 \le m \le n$. On $\mathbb{Z}_t \times \mathbb{Z}_3 \hookrightarrow \mathrm{Fin}\,n$, form:
   - $t$ vertical triples $\{(x, 0), (x, 1), (x, 2)\}$ for $x \in \mathbb{Z}_t$, and
   - $3\binom{t}{2}$ slanted triples $\{(x, i), (y, i), (2^{-1}(x + y), i + 1)\}$ for $\{x, y\} \in \binom{\mathbb{Z}_t}{2}$ and $i \in \mathbb{Z}_3$.

   Every pair of distinct vertices lies in at most one triple, yielding a $3$-uniform linear hypergraph of size $t + 3\binom{t}{2} = \frac{m(m - 1)}{6} \ge \frac{(n - 5)(n - 6)}{6}$.
3. **Asymptotic squeeze:** Combining $\frac{(n - 5)(n - 6)}{n^2} \le \frac{\mathrm{ex}_3(n, \mathcal{F}_4)}{n^2 / 6} \le 1$ yields the `Asymptotics.IsEquivalent` limit as $n \to \infty$.

## Verification

- **Lean toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build:** `lake build Challenge Solution` — 0 errors, 0 warnings in `Solution.lean`, 0 `sorry`
- **Axioms:** `[propext, Classical.choice, Quot.sound]`
- **Comparator check:** `set_option pp.all true` confirms 0 diff between `Challenge` and `Solution` on all shared definitions (`Finset.ContainsSubgraph`, `Hypergraph.extremalNumber`, `Hypergraph.configurationExtremalNumber`, `Erdos1076.ex`) and `@Erdos1076.erdos_1076.variants.four`.

```bash
lake build Challenge Solution
```

## Attribution & References

- **Formalization:** Gemini Neon
- **Author / Maintainer:** 洪浩淼 (Hong Haomiao) (`@dumbjack`, `281856524+dumbjack@users.noreply.github.com`)
- **Benchmark source:** [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/1076.lean`)
- **Original literature:**
  - W. G. Brown, P. Erdős, and V. T. Sós, *Some extremal problems on $r$-graphs*, in *New Directions in the Theory of Graphs*, Academic Press (1973), 53–63.
  - R. C. Bose, *On the construction of balanced incomplete block designs*, Annals of Eugenics **9** (1939), 353–399.
- **License:** Apache-2.0
