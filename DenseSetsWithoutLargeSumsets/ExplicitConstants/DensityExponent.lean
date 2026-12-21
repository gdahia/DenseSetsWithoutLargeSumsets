/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import DenseSetsWithoutLargeSumsets.ExplicitConstants.Basic
import ChangFreimanRuzsa.ExponentBounds
import Mathlib.Tactic.Lemma

/-!
# The explicit density exponent

Twice the exponent `γ / exp (exp (10 ^ 4 / c))` is below the exponents for which the union bounds
for small and for moderate sumsets hold.

## Main statements

* `two_mul_explicitDensityExponent_le_smallSumsetDensityExponent`,
  `two_mul_explicitDensityExponent_le_moderateSumsetDensityExponent`: twice the explicit exponent is
  below the exponents of the proofs.
-/

public section

namespace DenseSetsWithoutLargeSumsets

open Real

noncomputable section

variable {γ c : ℝ}

lemma two_le_κ (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) (hc' : c < 1) :
    2 ≤ κ (moderateSumsetGapConstant (1 + γ) c) := by
  rw [κ]
  nlinarith [two_le_moderateSumsetGapConstant hγ hγ' hc hc']

/-- The doubling constant `κ C` given to Chang's theorem is at most `6 * exp (1152 / c)`. -/
lemma κ_le (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) (hc' : c < 1) :
    κ (moderateSumsetGapConstant (1 + γ) c) ≤ 6 * exp (1152 / c) := by
  rw [κ, (by ring : (1152 : ℝ) / c = 2 * (576 / c))]
  grw [sq_le_exp_two_mul (by linarith [two_le_moderateSumsetGapConstant hγ hγ' hc hc'])
    (moderateSumsetGapConstant_le hγ hγ' hc hc')]

/-- `(1 + log x) ^ 2 ≤ 4 * x` for `1 ≤ x`. -/
private lemma sq_one_add_log_le {x : ℝ} (hx : 1 ≤ x) : (1 + log x) ^ 2 ≤ 4 * x := by
  have h : exp (log x / 2) ^ 2 = x := by
    rw [← exp_natCast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, exp_log (by linarith)]
  nlinarith [log_nonneg hx, pow_le_pow_left₀ (by linarith [log_nonneg hx])
    (add_one_le_exp (log x / 2)) 2]

/-- The exponent of Chang's theorem in `smallSumsetDensityExponent` is at most `exp (3500 / c)`. -/
private lemma containerExponent_κ_le (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) (hc' : c < 1) :
    ChangFreimanRuzsa.containerExponent (κ (moderateSumsetGapConstant (1 + γ) c)) ≤
      exp (3500 / c) := by
  have hκ := two_le_κ hγ hγ' hc hc'
  have h : ChangFreimanRuzsa.containerExponent (κ (moderateSumsetGapConstant (1 + γ) c)) ≤
      52 * 10 ^ 7 * κ (moderateSumsetGapConstant (1 + γ) c) ^ 3 := by
    grw [ChangFreimanRuzsa.containerExponent_le_log hκ, sq_one_add_log_le (by linarith)]
    apply le_of_eq
    ring
  grw [h, κ_le hγ hγ' hc hc']
  rw [mul_pow, ← mul_assoc, (by ring : (3500 : ℝ) / c = 44 / c + (3 : ℕ) * (1152 / c)), exp_add,
    exp_natCast_mul]
  gcongr
  grw [(by norm_num : (52 : ℝ) * 10 ^ 7 * 6 ^ 3 ≤ 2 ^ 44)]
  exact_mod_cast two_pow_le_exp_div 44 hc hc'

/-- `150000 / c ≤ exp (3500 / c)`. -/
private lemma le_exp_div (hc : 0 < c) (hc' : c < 1) : 150000 / c ≤ exp (3500 / c) := by
  have ht := one_le_one_div hc hc'.le
  have h := quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 3500 / c)
  rw [(by ring : (3500 : ℝ) / c = 3500 * (1 / c)),
    (by ring : (150000 : ℝ) / c = 150000 * (1 / c))] at *
  nlinarith

private lemma mul_densityCoefficient_div_le_exp (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c)
    (hc' : c < 1) : 49152 * densityCoefficient (2 + (1 + γ)) c / (1 + γ) ≤ exp (20 / c) := by
  have h19 : (2 : ℝ) ^ 19 ≤ exp (19 / c) := by exact_mod_cast two_pow_le_exp_div 19 hc hc'
  have hK : 49152 * densityCoefficient (3 + γ) c ≤ 2 ^ 19 * (1 / c) := by
    grw [densityCoefficient_le hγ' hc hc']
    rw [mul_one_div, mul_div_assoc', div_le_div_iff_of_pos_right hc]
    norm_num
  rw [(by ring : 2 + (1 + γ) = 3 + γ), div_le_iff₀ (by linarith),
    (by ring : (20 : ℝ) / c = 19 / c + 1 / c), exp_add]
  nlinarith [mul_le_mul h19 (le_exp_self (1 / c)) (by positivity) (exp_pos _).le,
    mul_nonneg (mul_pos (exp_pos (19 / c)) (exp_pos (1 / c))).le hγ.le]

private lemma moderateSumsetCardScale_le (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) (hc' : c < 1) :
    moderateSumsetCardScale (1 + γ) c ≤ exp (150000 / c) := by
  refine max_le ?_ (max_le ?_ ?_)
  · rw [CountingSetsWithSmallSumset.smallSumsetClassCountThreshold_def, Nat.cast_pow,
      Nat.cast_ofNat]
    grw [two_pow_le_exp_div 9000 hc hc']
    gcongr
    norm_num
  · have h2C : 2 * moderateSumsetGapConstant (1 + γ) c ≤ exp (577 / c) := by
      rw [(by ring : (577 : ℝ) / c = 1 / c + 576 / c), exp_add]
      grw [← moderateSumsetGapConstant_le hγ hγ' hc hc']
      gcongr
      · linarith [two_le_moderateSumsetGapConstant hγ hγ' hc hc']
      · exact two_le_exp_div le_rfl hc hc'
    have hmax : max (2 * moderateSumsetGapConstant (1 + γ) c) (4 / (1 + γ)) ≤ exp (577 / c) :=
      max_le h2C ((div_le_self (by norm_num) (by linarith)).trans
        (by linarith [two_le_moderateSumsetGapConstant hγ hγ' hc hc']))
    grw [hmax]
    rw [← exp_mul, exp_le_exp, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc]
    norm_num
  · grw [mul_densityCoefficient_div_le_exp hγ hγ' hc hc']
    · rw [← exp_mul, exp_le_exp, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc]
      norm_num
    · exact div_nonneg (mul_nonneg (by norm_num)
        (densityCoefficient_pos (by linarith) hc hc').le) (by linarith)

private lemma div_le_smallSumsetDensityExponent (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c)
    (hc' : c < 1) :
    γ / (2 * exp (exp (3500 / c))) ≤
      smallSumsetDensityExponent (moderateSumsetGapConstant (1 + γ) c) γ := by
  set C := moderateSumsetGapConstant (1 + γ) c
  have hC₂ := two_le_moderateSumsetGapConstant hγ hγ' hc hc'
  rw [smallSumsetDensityExponent, mul_comm, ← div_div]
  refine div_le_div_of_nonneg_right (le_min ?_ ?_) zero_le_two
  · have hε : (2 + γ) * ε γ = γ / 4 := by
      rw [ε]
      field_simp
      ring
    rw [hε, div_div]
    refine div_le_div_of_nonneg_left hγ.le (by positivity) ?_
    grw [sq_le_exp_two_mul (by linarith) (moderateSumsetGapConstant_le hγ hγ' hc hc'),
      ← le_exp_div hc hc']
    rw [(by ring : (150000 : ℝ) / c = 148848 / c + 2 * (576 / c)), exp_add, ← mul_assoc]
    gcongr
    linarith [le_exp_self (148848 / c), le_div_self (by norm_num : (0 : ℝ) ≤ 148848) hc hc'.le]
  · rw [div_le_div_iff₀ (exp_pos _) (by positivity)]
    nlinarith [exp_le_exp.2 (containerExponent_κ_le hγ hγ' hc hc'),
      exp_pos (ChangFreimanRuzsa.containerExponent (κ C))]

private lemma div_le_moderateSumsetDensityExponent (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c)
    (hc' : c < 1) :
    γ / (2 * exp (exp (3500 / c))) ≤ moderateSumsetDensityExponent (1 + γ) c := by
  rw [moderateSumsetDensityExponent]
  have hS : 0 < moderateSumsetCardScale (1 + γ) c :=
    (Nat.cast_pos.2 CountingSetsWithSmallSumset.smallSumsetClassCountThreshold_pos).trans_le
      (le_max_left _ _)
  grw [moderateSumsetCardScale_le hγ hγ' hc hc', le_exp_div hc hc']
  gcongr
  linarith

private lemma explicitDensityExponent_le_div (hγ : 0 < γ) (hc : 0 < c) (hc' : c < 1) :
    explicitDensityExponent γ c ≤ γ / (4 * exp (exp (3500 / c))) := by
  refine div_le_div_of_nonneg_left hγ.le (by positivity) ?_
  grw [(by nlinarith [quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] : (4 : ℝ) ≤ exp 2)]
  rw [← exp_add, exp_le_exp, (by ring : (10 : ℝ) ^ 4 / c = 3500 / c + 6500 / c), exp_add]
  nlinarith [two_le_exp_div (a := 3500) (by norm_num) hc hc',
    two_le_exp_div (a := 6500) (by norm_num) hc hc']

lemma explicitDensityExponent_pos (hγ : 0 < γ) : 0 < explicitDensityExponent γ c := by
  rw [explicitDensityExponent]
  positivity

lemma explicitDensityExponent_le_quarter (hγ : 0 < γ) (hc : 0 < c) (hc' : c < 1) :
    explicitDensityExponent γ c ≤ γ / 4 :=
  (explicitDensityExponent_le_div hγ hc hc').trans
    (div_le_div_of_nonneg_left hγ.le (by norm_num) (by nlinarith [one_le_exp (exp_pos
      (3500 / c)).le]))

private lemma two_mul_explicitDensityExponent_le (hγ : 0 < γ) (hc : 0 < c) (hc' : c < 1) :
    2 * explicitDensityExponent γ c ≤ γ / (2 * exp (exp (3500 / c))) := by
  linarith [explicitDensityExponent_le_div hγ hc hc',
    (by ring : γ / (4 * exp (exp (3500 / c))) = γ / (2 * exp (exp (3500 / c))) / 2)]

/-- Twice the explicit exponent is at most the exponent `smallSumsetDensityExponent` of Lemma
2.1. -/
lemma two_mul_explicitDensityExponent_le_smallSumsetDensityExponent (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hc : 0 < c) (hc' : c < 1) :
    2 * explicitDensityExponent γ c ≤
      smallSumsetDensityExponent (moderateSumsetGapConstant (1 + γ) c) γ :=
  (two_mul_explicitDensityExponent_le hγ hc hc').trans (div_le_smallSumsetDensityExponent hγ hγ' hc
    hc')

/-- Twice the explicit exponent is at most the exponent `moderateSumsetDensityExponent` of the count
of sumsets of moderate size. -/
lemma two_mul_explicitDensityExponent_le_moderateSumsetDensityExponent (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hc : 0 < c) (hc' : c < 1) :
    2 * explicitDensityExponent γ c ≤ moderateSumsetDensityExponent (1 + γ) c :=
  (two_mul_explicitDensityExponent_le hγ hc hc').trans
    (div_le_moderateSumsetDensityExponent hγ hγ' hc hc')

lemma two_mul_explicitDensityExponent_le_half (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c)
    (hc' : c < 1) : 2 * explicitDensityExponent γ c ≤ 1 / 2 := by
  linarith [explicitDensityExponent_le_quarter hγ hc hc']

end

end DenseSetsWithoutLargeSumsets
