# Dense sets without large sumsets

Lean 4 formalization of Gabriel Dahia, João Pedro Marciano and Victor Souza, [*Dense sets without
large sumsets*](https://arxiv.org/abs/2607.15269): for $0 < \delta < 1$ and all large $n$ there is
$S \subseteq \lbrace1, \dots, n\rbrace$ with $\left\lvert S\right\rvert \ge \delta n$ that contains
no sumset $A + B$ with
$\min\lbrace\left\lvert A\right\rvert, \left\lvert B\right\rvert\rbrace \ge (3 + o(1)) \log n / \log(1 / \delta)$.
The formalization also covers the lower bound of Felipe Hernández and Luke Hetzel, the resolution
of Conjecture 4.10 and the negative answer to Question 4.12 of Kra, Moreira, Richter and Robertson,
[*Problems on infinite sumset configurations in the integers and
beyond*](https://arxiv.org/abs/2311.06197), Bull. Amer. Math. Soc. 62 (2025), 537–574.

## Results

Theorems 1 and 2 are Theorem 1.1 and Corollary 1.2 of the paper. Theorem 3 is Corollary C of
Hernández and Hetzel,
[*On growth rates of infinite and finite sumsets*](https://arxiv.org/abs/2606.07310), which the
paper quotes for the lower bound of Corollary 1.2. Theorem 4 is Conjecture 4.10 of Kra, Moreira,
Richter and Robertson. Theorem 5 answers their Question 4.12, which asks whether
$\liminf_N \varphi(\delta_N, N) / \log N > 0$ for some sequence $\delta_N \to 0$, in the negative.

**Theorem 1** (`exists_dense_subset_forall_add_not_subset'`). Let $0 < \gamma \le 1$ and
$0 < c < 1$. If $n \ge n_0$ and $n^{-\alpha} < \delta \le 1 - c$, then some $S \subseteq [n]$ with
$\left\lvert S\right\rvert \ge \delta n$ contains no sumset $A + B$ with $A, B \subseteq [n]$ and

$$\min\lbrace\left\lvert A\right\rvert, \left\lvert B\right\rvert\rbrace \ge
\frac{(3 + \gamma) \log n}{\log(1 / \delta)},$$

where $[n] = \lbrace1, \dots, n\rbrace$,

$$\alpha = \frac{\gamma}{\exp(\exp(10^4 / c))}, \qquad
n_0 = \exp\left(\frac{\exp(10^5 / c)}{(\gamma T)^{16}}\right),$$

and $T$ is the constant `SimpleGraph.triangleRemovalBound` of the triangle removal lemma in Mathlib
at $\gamma^2 / \exp(3 \cdot 10^4 / c)$.

**Theorem 2** (`phi_div_log_mem_Icc'`). Let $\gamma$, $c$, $\alpha$ and $n_0$ be as in Theorem 1. If
$n \ge n_0$ and $n^{-\alpha} \le \delta \le 1 - c$, then

$$\frac{1 - \gamma}{\log(1 / \delta)} \le \frac{\varphi(\delta, n)}{\log n}
\le \frac{3 + \gamma}{\log(1 / \delta)},$$

where $\varphi(\delta, n)$ is the largest integer $k$ such that every $S \subseteq [n]$ with
$\left\lvert S\right\rvert \ge \delta n$ contains a sumset $A + B$ with $A, B \subseteq [n]$ and
$\min\lbrace\left\lvert A\right\rvert, \left\lvert B\right\rvert\rbrace \ge k$.

**Theorem 3** (`one_div_log_one_div_le_liminf_phi_div_log'`). Let $0 < \delta < 1$. Then

$$\frac{1}{\log(1 / \delta)} \le \liminf_{N \to \infty} \frac{\varphi(\delta, N)}{\log N}.$$

**Theorem 4** (`limsup_phi_div_log_lt_top_and_liminf_phi_div_log_pos'`). Let $0 < \delta < 1$. Then

$$\limsup_{N \to \infty} \frac{\varphi(\delta, N)}{\log N} < \infty \quad \text{and} \quad
\liminf_{N \to \infty} \frac{\varphi(\delta, N)}{\log N} > 0.$$

**Theorem 5** (`liminf_phi_div_log_eq_zero'`). Let $(\delta_N)$ be a sequence in $[0, 1]$. If
$\delta_N \to 0$, then

$$\liminf_{N \to \infty} \frac{\varphi(\delta_N, N)}{\log N} = 0.$$

[DenseSetsWithoutLargeSumsetsPalomar/Challenge.lean](DenseSetsWithoutLargeSumsetsPalomar/Challenge.lean)
states Theorems 1 to 5 with `sorry`, and
[DenseSetsWithoutLargeSumsetsPalomar/Solution.lean](DenseSetsWithoutLargeSumsetsPalomar/Solution.lean)
proves them from the library.

## Files

| Files in `DenseSetsWithoutLargeSumsets/` | Contents |
| --- | --- |
| `SumsetEvents.lean` | `interval`, `pairEvent`, the threshold $\lceil c \log n / \log(1 / \delta) \rceil$ |
| `Probability/` | The binomial random subset of a finite set, tail bounds for the binomial distribution |
| `Combinatorics/Additive/ProperGAP.lean` | The number of proper progressions (`ChangFreimanRuzsa.GAP` with `GAP.Proper`) of given dimension and size in `ZMod q` |
| `RandomSetContainsNoSmallSumset/` | Small sumsets (Section 2 of the paper) |
| `CountingSumsetsOfModerateSize/` | Moderate sumsets (Section 3) |
| `SimpleBoundForVeryLargeSumsets.lean` | Very large sumsets (Section 4) |
| `Combinatorics/SimpleGraph/TriangleRemovalBound.lean` | Monotonicity of the triangle removal constant of Mathlib, up to a factor $3/4$ |
| `ExplicitConstants/` | Bounds on the exponent and the threshold on $n$ of Theorems 1.1 and 1.3 by explicit expressions in $\gamma$ and $c$ |
| `DenseSubsetsWithoutLargeSumsets.lean` | Theorems 1.1 and 1.3 |
| `Combinatorics/SimpleGraph/BipartiteRel.lean` | A relation with more than `zarankiewicz` pairs contains a rectangle |
| `Combinatorics/Additive/SumsetFromZarankiewicz.lean`, `SumsetLowerBound.lean` | Sumsets in dense subsets of $[n]$ from the Zarankiewicz function and from the Kővári–Sós–Turán theorem |
| `SumsetThreshold/` | $\varphi(\delta, N)$, its upper and lower bounds, Corollary 1.2, Conjecture 4.10, Question 4.12 |
| `Mathlib/` | The Kővári–Sós–Turán theorem |

[formalization.yaml](formalization.yaml) records the sources, the differences from them, the
scope, and the use of AI coding agents.

## Build

The Lean, Mathlib, ChangFreimanRuzsa, SumOfSetsInSeveralDimensions,
LargeSumsetsFromMediumSizedSubsets and CountingSetsWithSmallSumset versions are pinned in
`lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. Lean and Mathlib are at `v4.37.1`. The
Mathlib commit differs from the one that Tau Ceti `v4.37.0` pins only in its `lean-toolchain`.

```sh
lake exe cache get
lake build
```

The default build includes the library and the solution. `lake build Challenge` builds the
challenge, and its five `sorry` warnings are expected.

## Verification

`Challenge.lean` imports only the Mathlib module `Mathlib.Combinatorics.SimpleGraph.Triangle.Removal`.
It defines `φ`, `α` and `n₀` with Mathlib notions, and states the five theorems above with `sorry`.
[comparator.json](comparator.json) names these five theorems,
`DenseSetsWithoutLargeSumsetsPalomar.Challenge` and `DenseSetsWithoutLargeSumsetsPalomar.Solution`
as the modules to compare, and `propext`, `Classical.choice` and `Quot.sound` as the permitted
axioms.
