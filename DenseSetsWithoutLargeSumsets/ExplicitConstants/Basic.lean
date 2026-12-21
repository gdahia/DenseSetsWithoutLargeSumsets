/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import DenseSetsWithoutLargeSumsets.CountingSumsetsOfModerateSize.Probability
public import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Lemma

/-!
# Explicit exponent and threshold

The proofs of Theorems 1.1 and 1.3 and of Corollary 1.2 hold for densities above `n ^ (-α)` and for
`n` above a threshold, where `α` and the threshold are built from the constants of Chang's theorem,
of the theorem of Bollobás, Leader and Tiba and of the count of Green. This file defines simple
expressions in `γ` and `c` that bound them:

* the exponent `α = γ / exp (exp (10 ^ 4 / c))`;
* the threshold `exp (exp (10 ^ 5 / c) / (γ * T) ^ 16)`, where `T` is the triangle removal constant
  `triangleRemovalBound (γ ^ 2 / exp (3 * 10 ^ 4 / c))` of Mathlib.

The constant of Bollobás, Leader and Tiba comes from the arithmetic removal lemma, so the threshold
has to involve the triangle removal constant, which is of tower type.

## Main definitions

* `explicitDensityExponent γ c`: the exponent `γ / exp (exp (10 ^ 4 / c))`.
* `explicitRemovalConstant γ c`: the constant `T`.
* `explicitLogThreshold γ c`: the logarithm `exp (10 ^ 5 / c) / (γ * T) ^ 16` of the threshold.

## Main statements

* `densityCoefficient_le`, `moderateSumsetGapConstant_le`: bounds by simple expressions in `c`.
-/

public section

namespace DenseSetsWithoutLargeSumsets

open Real

noncomputable section

variable {γ c : ℝ}

/-- The exponent `γ / exp (exp (10 ^ 4 / c))` of the explicit forms of Theorems 1.1 and 1.3 and of
Corollary 1.2. -/
@[expose] def explicitDensityExponent (γ c : ℝ) : ℝ := γ / exp (exp (10 ^ 4 / c))

/-- The triangle removal constant `triangleRemovalBound (γ ^ 2 / exp (3 * 10 ^ 4 / c))`, which
bounds the constant of Bollobás, Leader and Tiba. -/
@[expose] def explicitRemovalConstant (γ c : ℝ) : ℝ :=
  SimpleGraph.triangleRemovalBound (γ ^ 2 / exp (3 * 10 ^ 4 / c))

/-- The logarithm `exp (10 ^ 5 / c) / (γ * T) ^ 16` of the threshold on `n`, where
`T = explicitRemovalConstant γ c`. -/
@[expose] def explicitLogThreshold (γ c : ℝ) : ℝ :=
  exp (10 ^ 5 / c) / (γ * explicitRemovalConstant γ c) ^ 16


/-!
### Elementary bounds
-/

private lemma exp_le_exp_div {a : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hc' : c < 1) :
    exp a ≤ exp (a / c) :=
  exp_le_exp.2 (le_div_self ha hc hc'.le)

private lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ exp n := by
  rw [← exp_one_pow]
  exact pow_le_pow_left₀ two_pos.le (by linarith [add_one_le_exp (1 : ℝ)]) n

/-- `2 ^ n ≤ exp (n / c)` for `0 < c < 1`. -/
lemma two_pow_le_exp_div (n : ℕ) (hc : 0 < c) (hc' : c < 1) :
    (2 : ℝ) ^ n ≤ exp (n / c) :=
  (two_pow_le_exp n).trans (exp_le_exp_div n.cast_nonneg hc hc')

lemma le_exp_self (x : ℝ) : x ≤ exp x := by linarith [add_one_le_exp x]

lemma two_le_exp_div {a : ℝ} (ha : 1 ≤ a) (hc : 0 < c) (hc' : c < 1) :
    2 ≤ exp (a / c) := by
  linarith [add_one_le_exp (a / c), le_div_self (by linarith : 0 ≤ a) hc hc'.le]

/-- `x ^ 2 ≤ exp (2 * a)` for `0 ≤ x ≤ exp a`. -/
lemma sq_le_exp_two_mul {x a : ℝ} (hx : 0 ≤ x) (h : x ≤ exp a) : x ^ 2 ≤ exp (2 * a) := by
  rw [(by ring : 2 * a = (2 : ℕ) * a), exp_natCast_mul]
  exact pow_le_pow_left₀ hx h 2

lemma densityCoefficient_le (hγ' : γ ≤ 1) (hc : 0 < c) (hc' : c < 1) :
    densityCoefficient (3 + γ) c ≤ 6 / c := by
  have h₁ : (3 + γ) / log (1 / (1 - c)) ≤ 4 / c :=
    div_le_div₀ (by norm_num) (by linarith) hc (le_log_one_div_one_sub hc')
  have h₂ : 1 / log 2 ≤ 2 / c := by
    rw [div_le_div_iff₀ (log_pos one_lt_two) hc]
    nlinarith [log_two_gt_d9]
  rw [densityCoefficient]
  linarith [(by ring : (6 : ℝ) / c = 4 / c + 2 / c)]

lemma moderateSumsetGapConstant_le (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) (hc' : c < 1) :
    moderateSumsetGapConstant (1 + γ) c ≤ exp (576 / c) := by
  rw [moderateSumsetGapConstant, (by ring : 2 + (1 + γ) = 3 + γ), exp_le_exp,
    div_le_iff₀ (by linarith)]
  have h : 96 * densityCoefficient (3 + γ) c ≤ 576 / c := by
    linarith [densityCoefficient_le hγ' hc hc', (by ring : (576 : ℝ) / c = 96 * (6 / c))]
  nlinarith [mul_pos (div_pos (by norm_num : (0 : ℝ) < 576) hc) hγ]

lemma two_le_moderateSumsetGapConstant (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) (hc' : c < 1) :
    2 ≤ moderateSumsetGapConstant (1 + γ) c := by
  rw [moderateSumsetGapConstant, (by ring : 2 + (1 + γ) = 3 + γ)]
  grw [← add_one_le_exp]
  rw [← sub_le_iff_le_add, le_div_iff₀ (by linarith)]
  nlinarith [densityCoefficient_gt_one (τ := 3 + γ) (by linarith) hc hc']

lemma le_ε (hγ : 0 < γ) (hγ' : γ ≤ 1) : γ / 12 ≤ ε γ := by
  rw [ε]
  exact div_le_div_of_nonneg_left hγ.le (by positivity) (by linarith)

end

end DenseSetsWithoutLargeSumsets
