/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

import Mathlib.Tactic.Lemma
public import DenseSetsWithoutLargeSumsets.ExplicitConstants.Basic
import DenseSetsWithoutLargeSumsets.ExplicitConstants.DensityExponent
import LargeSumsetsFromSmallSubsets.TriangleRemovalBound

/-!
# The constants of the threshold for small sumsets

Bounds, in terms of `γ` and `c`, for the two constants that the lower bound on `n` for small sumsets
is built from: the constant of the theorem of Bollobás, Leader and Tiba and the exponent of Chang's
theorem.

## Main statements

* `mediumSubsetConstant_le`: the constant of Bollobás, Leader and Tiba is at most
  `200 * C ^ 2 / T ^ 4`, where `C = moderateSumsetGapConstant (1 + γ) c` and
  `T = explicitRemovalConstant γ c`.
* `changExponent_le`: the exponent of Chang's theorem is at most `exp (8200 / c)`.
-/

public section

namespace DenseSetsWithoutLargeSumsets

open Real
open LargeSumsetsFromMediumSizedSubsets
open LargeSumsetsFromSmallSubsets (triangleRemovalBound_le_triangleRemovalBound
  triangleRemovalBound_le_pow_three_div)

noncomputable section

variable {γ c : ℝ}

/-!
### The constant of Bollobás, Leader and Tiba
-/

lemma explicitRemovalConstant_pos (hγ : 0 < γ) : 0 < explicitRemovalConstant γ c :=
  SimpleGraph.triangleRemovalBound_pos (by positivity)

lemma explicitRemovalConstant_le_one (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) :
    explicitRemovalConstant γ c ≤ 1 := by
  have h₀ : 0 < γ ^ 300 / exp (2 * 10 ^ 5 / c) := by positivity
  have h₁ : γ ^ 300 / exp (2 * 10 ^ 5 / c) ≤ 1 :=
    div_le_one_of_le₀ ((pow_le_one₀ hγ.le hγ').trans (one_le_exp (by positivity)))
      (exp_pos _).le
  rw [explicitRemovalConstant]
  grw [triangleRemovalBound_le_pow_three_div h₀]
  nlinarith [pow_le_one₀ h₀.le h₁ (n := 3)]

/-- The argument of the triangle removal constant in `MediumSizedSubsets.c (2 * C) (ε γ)` is at
least `γ ^ 300 / exp (2 * 10 ^ 5 / c)`, where `C = moderateSumsetGapConstant (1 + γ) c`. -/
private lemma div_exp_le_pow (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) (hc' : c < 1) :
    γ ^ 300 / exp (2 * 10 ^ 5 / c) ≤
      (ε γ / (2 * moderateSumsetGapConstant (1 + γ) c)) ^ 300 := by
  have hC := two_le_moderateSumsetGapConstant hγ hγ' hc hc'
  set C := moderateSumsetGapConstant (1 + γ) c with hC_def
  have h24 : 24 * C ≤ exp (581 / c) := by
    rw [(by ring : (581 : ℝ) / c = (5 : ℕ) / c + 576 / c), exp_add]
    grw [← two_pow_le_exp_div 5 hc hc', ← moderateSumsetGapConstant_le hγ hγ' hc hc', ← hC_def]
    linarith
  have h : γ / exp (581 / c) ≤ ε γ / (2 * C) := by
    rw [div_le_div_iff₀ (exp_pos _) (by positivity)]
    nlinarith [mul_le_mul (le_ε hγ hγ') h24 (by positivity) (ε_pos hγ).le]
  grw [← h]
  rw [div_pow, ← exp_natCast_mul, Nat.cast_ofNat, mul_div_assoc']
  refine div_le_div_of_nonneg_left (by positivity) (exp_pos _)
    (exp_le_exp.2 (div_le_div_of_nonneg_right (by norm_num) hc.le))

/-- The constant of Theorem 2 of Bollobás, Leader and Tiba in Lemma 2.1 is at most `2 / T ^ 2`,
where `T = explicitRemovalConstant γ c`. -/
private lemma c_two_mul_le (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) (hc' : c < 1) :
    (MediumSizedSubsets.c (2 * moderateSumsetGapConstant (1 + γ) c) (ε γ) : ℝ) ≤
      2 / explicitRemovalConstant γ c ^ 2 := by
  have hC := two_le_moderateSumsetGapConstant hγ hγ' hc hc'
  set C := moderateSumsetGapConstant (1 + γ) c with hC_def
  have hε := ε_le_one_twelfth hγ hγ'
  have hT := explicitRemovalConstant_pos (c := c) hγ
  have h₁ : (ε γ / (2 * C)) ^ 300 ≤ 1 :=
    pow_le_one₀ (div_nonneg (ε_pos hγ).le (by positivity))
      ((div_le_one (by positivity)).2 (by linarith))
  have hR : explicitRemovalConstant γ c ≤
      SimpleGraph.triangleRemovalBound ((ε γ / (2 * C)) ^ 300) := by
    rw [explicitRemovalConstant]
    exact triangleRemovalBound_le_triangleRemovalBound (by positivity)
      (div_exp_le_pow hγ hγ' hc hc') h₁
  rw [MediumSizedSubsets.c]
  push_cast
  rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  grw [Nat.ceil_lt_add_one (sq_nonneg _), ← hR]
  on_goal 2 => exact inv_nonneg.2 (hT.le.trans hR)
  rw [inv_pow, le_div_iff₀ (by positivity), add_mul, inv_mul_cancel₀ (by positivity)]
  linarith [pow_le_one₀ hT.le (explicitRemovalConstant_le_one hγ hγ' hc) (n := 2)]

/-- The constant of Bollobás, Leader and Tiba in Lemma 2.1 is at most `200 * C ^ 2 / T ^ 4`, where
`C = moderateSumsetGapConstant (1 + γ) c` and `T = explicitRemovalConstant γ c`. -/
lemma mediumSubsetConstant_le (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) (hc' : c < 1) :
    mediumSubsetConstant (moderateSumsetGapConstant (1 + γ) c) γ ≤
      200 * moderateSumsetGapConstant (1 + γ) c ^ 2 / explicitRemovalConstant γ c ^ 4 := by
  have hC := two_le_moderateSumsetGapConstant hγ hγ' hc hc'
  have hT := explicitRemovalConstant_pos (c := c) hγ
  have h := (le_div_iff₀ (pow_pos hT 2)).1 (c_two_mul_le hγ hγ' hc hc')
  rw [mediumSubsetConstant, le_div_iff₀ (by positivity)]
  set C := moderateSumsetGapConstant (1 + γ) c
  set T := explicitRemovalConstant γ c
  have hm : (MediumSizedSubsets.c (2 * C) (ε γ) + 2 * C + 1) * T ^ 2 ≤ 5 * C := by
    nlinarith [pow_le_one₀ hT.le (explicitRemovalConstant_le_one hγ hγ' hc) (n := 2)]
  nlinarith [mul_self_le_mul_self (by positivity) hm]

/-!
### The exponent of Chang's theorem
-/

lemma changExponent_nonneg {C : ℝ} (hC : 1 ≤ C) : 0 ≤ changExponent C := by
  have hκ : 1 ≤ κ C := by rw [κ]; nlinarith
  have := log_nonneg hκ
  have := log_nonneg one_le_two
  rw [changExponent, changSizeExponent]
  positivity

/-- The exponent `changExponent C` of Lemma 2.1 is at most `exp (8200 / c)`. -/
lemma changExponent_le (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) (hc' : c < 1) :
    changExponent (moderateSumsetGapConstant (1 + γ) c) ≤ exp (8200 / c) := by
  set C := moderateSumsetGapConstant (1 + γ) c
  have hκ := two_le_κ hγ hγ' hc hc'
  have hX : changExponent C ≤ (10 ^ 10 + 2) * κ C ^ 5 := by
    have hL := log_nonneg (by linarith : 1 ≤ κ C)
    have h₂ := log_nonneg one_le_two
    rw [changExponent, changSizeExponent]
    grw [(by linarith [log_le_sub_one_of_pos (by linarith : 0 < κ C)] : 1 + log (κ C) ≤ κ C),
      (by linarith [log_le_sub_one_of_pos two_pos] : log 2 ≤ 1)]
    linarith [le_self_pow₀ (by linarith : 1 ≤ κ C) (by norm_num : 5 ≠ 0)]
  grw [hX, κ_le hγ hγ' hc hc']
  rw [mul_pow, ← mul_assoc]
  grw [(by norm_num : ((10 : ℝ) ^ 10 + 2) * 6 ^ 5 ≤ 2 ^ 47),
    (by exact_mod_cast two_pow_le_exp_div 47 hc hc' : (2 : ℝ) ^ 47 ≤ exp (47 / c))]
  rw [← exp_natCast_mul, ← exp_add, exp_le_exp, Nat.cast_ofNat, mul_div_assoc', ← add_div,
    div_le_div_iff_of_pos_right hc]
  norm_num

end

end DenseSetsWithoutLargeSumsets
