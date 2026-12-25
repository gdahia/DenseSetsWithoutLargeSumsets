/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module -- shake: keep-all

public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Probability.Distributions.SetBernoulli
public import DenseSetsWithoutLargeSumsets.SumsetThreshold.Basic
import DenseSetsWithoutLargeSumsets.DenseSubsetsWithoutLargeSumsets
import DenseSetsWithoutLargeSumsets.SumsetThreshold.Growth
import DenseSetsWithoutLargeSumsets.SumsetThreshold.VanishingDensity

/-!
# Dense sets without large sumsets

The statements of `Challenge.lean`, proved by the results of the library with the same names without
the prime. The definitions `α` and `n₀` are those of `Challenge.lean`. The library calls the
exponent and the threshold `explicitDensityExponent γ c` and `exp (explicitLogThreshold γ c)`, which
unfold to them.
-/

public section

open Filter Real
open scoped Finset Pointwise

namespace DenseSetsWithoutLargeSumsets

/-- The exponent `α = γ / exp (exp (10 ^ 4 / c))` of Theorem 1.1 and Corollary 1.2: they hold for
densities `δ` above `n ^ (-α)`. -/
@[expose] noncomputable def α (γ c : ℝ) : ℝ := γ / exp (exp (10 ^ 4 / c))

/-- The threshold `n₀ = exp (exp (10 ^ 5 / c) / (γ * T) ^ 16)` of Theorem 1.1 and Corollary 1.2,
where `T` is the triangle removal constant `triangleRemovalBound (γ ^ 300 / exp (2 * 10 ^ 5 / c))`:
they hold for every `n ≥ n₀`. -/
@[expose] noncomputable def n₀ (γ c : ℝ) : ℝ :=
  exp (exp (10 ^ 5 / c) /
    (γ * SimpleGraph.triangleRemovalBound (γ ^ 300 / exp (2 * 10 ^ 5 / c))) ^ 16)

/-!
### Dense sets without large sumsets
-/

/-- **Theorem 1.1.** Let `0 < γ ≤ 1` and `0 < c < 1`. For every `n ≥ n₀ γ c` and every `δ` with
`n ^ (-α γ c) < δ ≤ 1 - c`, some `S ⊆ [n]` with `|S| ≥ δ n` contains no sumset `A + B` with
`A, B ⊆ [n]` and `|A|, |B| ≥ (3 + γ) * log n / log (1 / δ)`. -/
theorem exists_dense_subset_forall_add_not_subset' {γ c : ℝ} (hγ : γ ∈ Set.Ioc 0 1)
    (hc : c ∈ Set.Ioo 0 1) {n : ℕ} (hn : n₀ γ c ≤ n) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc ((n : ℝ) ^ (-α γ c)) (1 - c)) :
    ∃ S ⊆ Finset.Icc 1 n, δ * n ≤ #S ∧ ∀ A ⊆ Finset.Icc 1 n, ∀ B ⊆ Finset.Icc 1 n,
      ⌈(3 + γ) * log n / log (1 / δ)⌉₊ ≤ #A → ⌈(3 + γ) * log n / log (1 / δ)⌉₊ ≤ #B →
        ¬ A + B ⊆ S :=
  exists_dense_subset_forall_add_not_subset hγ hc hn hδ

/-- **Corollary 1.2.** Let `0 < γ ≤ 1` and `0 < c < 1`. For every `n ≥ n₀ γ c` and every `δ` with
`n ^ (-α γ c) ≤ δ ≤ 1 - c`, `(1 - γ) / log (1 / δ) ≤ φ(δ, n) / log n ≤ (3 + γ) / log (1 / δ)`. -/
theorem φ_div_log_mem_Icc' {γ c : ℝ} (hγ : γ ∈ Set.Ioc 0 1) (hc : c ∈ Set.Ioo 0 1) {n : ℕ}
    (hn : n₀ γ c ≤ n) {δ : unitInterval} (hδ : (δ : ℝ) ∈ Set.Icc ((n : ℝ) ^ (-α γ c)) (1 - c)) :
    φ δ n / log n ∈ Set.Icc ((1 - γ) / log (1 / δ)) ((3 + γ) / log (1 / δ)) :=
  φ_div_log_mem_Icc hγ hc hn hδ

/-- **Theorem 1.3.** Let `0 < γ ≤ 1` and `0 < c < 1`, let `n ≥ n₀ γ c`, let
`n ^ (-α γ c) < δ ≤ 1 - c` and let `S` be a random subset of `[n]` that contains each element
independently with probability `δ`. With high probability, `S` contains no sumset `A + B` with
`A, B ⊆ [n]` and `|A|, |B| ≥ k = ⌈(3 + γ) * log n / log (1 / δ)⌉`: it contains one with probability
at most `4 * k ^ 2 / n ^ (γ / (8 * (γ + 3)))`. -/
theorem setBernoulli_real_exists_add_subset_le' {γ c : ℝ} (hγ : γ ∈ Set.Ioc 0 1)
    (hc : c ∈ Set.Ioo 0 1) {n : ℕ} (hn : n₀ γ c ≤ n) {δ : unitInterval}
    (hδ : (δ : ℝ) ∈ Set.Ioc ((n : ℝ) ^ (-α γ c)) (1 - c)) :
    (ProbabilityTheory.setBernoulli (Set.Icc 1 n) δ).real
        {S | ∃ A ⊆ Finset.Icc 1 n, ∃ B ⊆ Finset.Icc 1 n,
          ⌈(3 + γ) * log n / log (1 / δ)⌉₊ ≤ #A ∧ ⌈(3 + γ) * log n / log (1 / δ)⌉₊ ≤ #B ∧
            ↑(A + B) ⊆ S} ≤
      4 * ⌈(3 + γ) * log n / log (1 / δ)⌉₊ ^ 2 / n ^ (γ / (8 * (γ + 3))) :=
  setBernoulli_real_exists_add_subset_le hγ hc hn hδ

/-!
### The lower bound of Hernández and Hetzel
-/

/-- **Corollary C of Hernández and Hetzel.** For fixed `0 < δ < 1`,
`1 / log (1 / δ) ≤ liminf φ(δ, N) / log N`. -/
theorem one_div_log_one_div_le_liminf_φ_div_log' {δ : unitInterval} (hδ : δ ∈ Set.Ioo 0 1) :
    1 / log (1 / δ) ≤ liminf (fun N : ℕ ↦ φ δ N / log N) atTop :=
  one_div_log_one_div_le_liminf_φ_div_log hδ

/-!
### Conjecture 4.10 and Question 4.12 of Kra, Moreira, Richter and Robertson
-/

/-- **Conjecture 4.10 of Kra, Moreira, Richter and Robertson.** For fixed `0 < δ < 1`,
`limsup φ(δ, N) / log N < ∞` and `liminf φ(δ, N) / log N > 0`, with both limits taken in the
extended reals. The conjecture is stated for every `δ > 0`; it fails for `δ = 1`, where
`φ(1, N) = N / 2`. -/
theorem limsup_φ_div_log_lt_top_and_liminf_φ_div_log_pos' {δ : unitInterval}
    (hδ : δ ∈ Set.Ioo 0 1) :
    limsup (fun N : ℕ ↦ ((φ δ N / log N : ℝ) : EReal)) atTop < ⊤ ∧
      0 < liminf (fun N : ℕ ↦ ((φ δ N / log N : ℝ) : EReal)) atTop :=
  limsup_φ_div_log_lt_top_and_liminf_φ_div_log_pos hδ

/-- **Question 4.12 of Kra, Moreira, Richter and Robertson** asks whether
`liminf φ(δ_N, N) / log N > 0` for some sequence `δ_N → 0`. It is not: the limit inferior is `0` for
every sequence `δ_N → 0`. -/
theorem liminf_φ_div_log_eq_zero' (δ : ℕ → unitInterval)
    (hδ : Tendsto (fun N : ℕ ↦ (δ N : ℝ)) atTop (nhds 0)) :
    liminf (fun N : ℕ ↦ φ (δ N) N / log N) atTop = 0 :=
  liminf_φ_div_log_eq_zero δ hδ

end DenseSetsWithoutLargeSumsets
