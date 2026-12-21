/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import DenseSetsWithoutLargeSumsets.ExplicitConstants.Basic
import DenseSetsWithoutLargeSumsets.ExplicitConstants.ThresholdConstants
import Mathlib.Tactic.Lemma
public import DenseSetsWithoutLargeSumsets.SimpleBoundForVeryLargeSumsets

/-!
# The explicit threshold on `n`

The threshold `exp (explicitLogThreshold γ c)` is above the lower bounds on `n` that the union
bounds for small and for very large sumsets need.

## Main statements

* `smallSumsetGapThreshold_lt_exp_explicitLogThreshold`,
  `veryLargeSumsetThreshold_le_exp_explicitLogThreshold`: the explicit threshold is above the
  thresholds of the proofs.
* `div_le_log_of_exp_explicitLogThreshold_le`, `nine_le_of_exp_explicitLogThreshold_le`: lower
  bounds on `n` that follow from `exp (explicitLogThreshold γ c) ≤ n`.
-/

public section

namespace DenseSetsWithoutLargeSumsets

open Real

noncomputable section

variable {γ c : ℝ}

/-- `log (x * y * z) ≤ x + log y + z` for `x, y, z ≥ 1`, and the logarithm is nonnegative. -/
private lemma log_mul_mul_le {x y z : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    0 ≤ log (x * y * z) ∧ log (x * y * z) ≤ x + log y + z := by
  refine ⟨log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hx hy) hz),
    ?_⟩
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  linarith [log_le_self (by linarith : (0 : ℝ) ≤ x), log_le_self (by linarith : (0 : ℝ) ≤ z)]

/-- If `1 ≤ s ≤ a * V`, `1 ≤ m ≤ b * V` and `1 ≤ L` with `log L ≤ 5 * V`, then `s * log (m * L * s)`
is nonnegative and at most `a * (a + b + 5) * V ^ 2`. -/
private lemma mul_log_mul_mul_le {s m L V a b : ℝ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hsV : s ≤ a * V) (hmV : m ≤ b * V) (hLV : log L ≤ 5 * V) :
    0 ≤ s * log (m * L * s) ∧ s * log (m * L * s) ≤ a * (a + b + 5) * V ^ 2 := by
  obtain ⟨h₀, h₁⟩ := log_mul_mul_le hm hL hs
  refine ⟨mul_nonneg (by linarith) h₀, ?_⟩
  calc s * log (m * L * s) ≤ (a * V) * ((a + b + 5) * V) :=
        mul_le_mul hsV (by linarith) h₀ (by linarith)
    _ = a * (a + b + 5) * V ^ 2 := by ring

/-- The scale `(mediumSubsetConstant C γ + changExponent C) / (γ * c)`, which bounds the scales of
the conditions on `n` in `smallSumsetGapThreshold C γ c`. -/
private def smallSumsetGapScale (C γ c : ℝ) :
    ℝ := (mediumSubsetConstant C γ + changExponent C) / (γ * c)

variable {C : ℝ}

private lemma mediumSubsetConstant_div_le_smallSumsetGapScale (hC : 1 ≤ C) (hγ : 0 < γ)
    (hc : 0 < c) :
    mediumSubsetConstant C γ / (γ * c) ≤ smallSumsetGapScale C γ c :=
  div_le_div_of_nonneg_right (le_add_of_nonneg_right (changExponent_nonneg hC)) (by positivity)

private lemma mediumSubsetConstant_le_smallSumsetGapScale (hC : 1 ≤ C) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hc : 0 < c) (hc' : c < 1) : mediumSubsetConstant C γ ≤ smallSumsetGapScale C γ c :=
  (le_div_self (by linarith [one_le_mediumSubsetConstant (by linarith : 0 < 2 * C) γ])
    (by positivity) ((mul_le_of_le_one_left hc.le hγ').trans hc'.le)).trans
    (mediumSubsetConstant_div_le_smallSumsetGapScale hC hγ hc)

private lemma one_div_le_smallSumsetGapScale (hC : 1 ≤ C) (hγ : 0 < γ) (hc : 0 < c) :
    1 / (γ * c) ≤ smallSumsetGapScale C γ c :=
  (div_le_div_of_nonneg_right (one_le_mediumSubsetConstant (by linarith) γ) (by positivity)).trans
    (mediumSubsetConstant_div_le_smallSumsetGapScale hC hγ hc)

private lemma one_le_smallSumsetGapScale (hC : 1 ≤ C) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c)
    (hc' : c < 1) : 1 ≤ smallSumsetGapScale C γ c :=
  (one_le_one_div (by positivity) ((mul_le_of_le_one_left hc.le hγ').trans hc'.le)).trans
    (one_div_le_smallSumsetGapScale hC hγ hc)

private lemma changExponent_le_smallSumsetGapScale (hC : 1 ≤ C) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hc : 0 < c) (hc' : c < 1) : changExponent C ≤ smallSumsetGapScale C γ c := by
  have hB := one_le_mediumSubsetConstant (by linarith : 0 < 2 * C) γ
  exact (le_div_self (changExponent_nonneg hC) (by positivity)
    ((mul_le_of_le_one_left hc.le hγ').trans hc'.le)).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by linarith)) (by positivity))

private lemma densityCoefficient_le_smallSumsetGapScale (hC : 1 ≤ C) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hc : 0 < c) (hc' : c < 1) : densityCoefficient (3 + γ) c ≤ 6 * smallSumsetGapScale C γ c := by
  calc densityCoefficient (3 + γ) c ≤ 6 * (1 / c) := by
        linarith [densityCoefficient_le hγ' hc hc', (by ring : (6 : ℝ) / c = 6 * (1 / c))]
    _ ≤ 6 * (1 / (γ * c)) := by grw [mul_le_of_le_one_left hc.le hγ']
    _ ≤ 6 * smallSumsetGapScale C γ c := by grw [one_div_le_smallSumsetGapScale hC hγ hc]

private lemma smallSumsetLogScale_le_smallSumsetGapScale (hC : 1 ≤ C) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hc : 0 < c) (hc' : c < 1) : smallSumsetLogScale γ ≤ 96 * smallSumsetGapScale C γ c := by
  calc smallSumsetLogScale γ ≤ 8 / (γ / 12) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (le_ε hγ hγ')
    _ = 96 * (1 / γ) := by ring
    _ ≤ 96 * (1 / (γ * c)) := by grw [mul_le_of_le_one_right hγ.le hc'.le]
    _ ≤ 96 * smallSumsetGapScale C γ c := by grw [one_div_le_smallSumsetGapScale hC hγ hc]

private lemma smallSumsetSqrtScale_le_smallSumsetGapScale (hC : 1 ≤ C) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hc : 0 < c) (hc' : c < 1) : smallSumsetSqrtScale C γ ≤ 384 * smallSumsetGapScale C γ c := by
  have hB := one_le_mediumSubsetConstant (by linarith : 0 < 2 * C) γ
  calc smallSumsetSqrtScale C γ ≤ 8 * mediumSubsetConstant C γ * 4 / (γ / 12) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) (le_ε hγ hγ')
        gcongr
        exact (sqrt_le_left (by norm_num)).2 (by norm_num)
    _ = 384 * (mediumSubsetConstant C γ / γ) := by ring
    _ ≤ 384 * (mediumSubsetConstant C γ / (γ * c)) := by grw [mul_le_of_le_one_right hγ.le hc'.le]
    _ ≤ 384 * smallSumsetGapScale C γ c := by grw [mediumSubsetConstant_div_le_smallSumsetGapScale
      hC hγ hc]

private lemma smallSumsetGapSqrtScale_le_smallSumsetGapScale (hC : 1 ≤ C) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hc : 0 < c) (hc' : c < 1) :
    smallSumsetGapSqrtScale C γ c ≤ 288 * smallSumsetGapScale C γ c := by
  have hB := one_le_mediumSubsetConstant (by linarith : 0 < 2 * C) γ
  have hK := densityCoefficient_le hγ' hc hc'
  calc smallSumsetGapSqrtScale C γ c ≤ 8 * mediumSubsetConstant C γ * (3 / c) / (γ / 12) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) (le_ε hγ hγ')
        gcongr
        refine (sqrt_le_left (by positivity)).2 ?_
        grw [hK]
        rw [div_pow, div_le_div_iff₀ hc (by positivity)]
        nlinarith [mul_pos hc (sub_pos.2 hc')]
    _ = 288 * (mediumSubsetConstant C γ / (γ * c)) := by ring
    _ ≤ 288 * smallSumsetGapScale C γ c := by grw [mediumSubsetConstant_div_le_smallSumsetGapScale
      hC hγ hc]

private lemma one_le_smallSumsetSqrtScale (hC : 1 ≤ C) (hγ : 0 < γ) (hγ' : γ ≤ 1) :
    1 ≤ smallSumsetSqrtScale C γ := by
  have hB := one_le_mediumSubsetConstant (by linarith : 0 < 2 * C) γ
  rw [smallSumsetSqrtScale, le_div_iff₀ (ε_pos hγ)]
  nlinarith [ε_le_one_twelfth hγ hγ', mul_le_mul hB (one_le_sqrt.2 (by norm_num : (1 : ℝ) ≤ 14))
    zero_le_one (by linarith)]

private lemma one_le_smallSumsetGapSqrtScale (hC : 1 ≤ C) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c)
    (hc' : c < 1) : 1 ≤ smallSumsetGapSqrtScale C γ c := by
  have hB := one_le_mediumSubsetConstant (by linarith : 0 < 2 * C) γ
  rw [smallSumsetGapSqrtScale, le_div_iff₀ (ε_pos hγ)]
  nlinarith [ε_le_one_twelfth hγ hγ', mul_le_mul hB
    (one_le_sqrt.2 (densityCoefficient_gt_one (τ := 3 + γ) (by linarith) hc hc').le) zero_le_one
    (by linarith)]

private lemma log_smallSumsetConstant_le_smallSumsetGapScale (hC : 1 ≤ C) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hc : 0 < c) (hc' : c < 1) : log (smallSumsetConstant C γ) ≤ 5 * smallSumsetGapScale C γ c := by
  have hB := one_le_mediumSubsetConstant (by linarith : 0 < 2 * C) γ
  have hle : smallSumsetConstant C γ ≤ exp (changExponent C) * (4 * mediumSubsetConstant C γ) := by
    rw [smallSumsetConstant]
    exact max_le (le_mul_of_one_le_right (exp_pos _).le (by linarith))
      (le_mul_of_one_le_left (by linarith) (one_le_exp (changExponent_nonneg hC)))
  grw [hle]
  · rw [log_mul (exp_pos _).ne' (by positivity), log_exp]
    linarith [log_le_self (by positivity : (0 : ℝ) ≤ 4 * mediumSubsetConstant C γ),
      changExponent_le_smallSumsetGapScale hC hγ hγ' hc hc',
      mediumSubsetConstant_le_smallSumsetGapScale hC hγ hγ' hc hc']
  · exact smallSumsetConstant_pos C γ

/-- The quantities
`2 * smallSumsetLogScale γ * log (m * smallSumsetConstant C γ * smallSumsetLogScale γ)` in
`smallSumsetGapThreshold C γ c` are at most `10 ^ 12 * V ^ 4`, where
`V = smallSumsetGapScale C γ c`. -/
private lemma two_mul_smallSumsetLogScale_mul_log_le (hC : 1 ≤ C) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hc : 0 < c) (hc' : c < 1) {m : ℝ} (hm : 1 ≤ m) (hmV : m ≤ 60 * smallSumsetGapScale C γ c) :
    2 * smallSumsetLogScale γ * log (m * smallSumsetConstant C γ * smallSumsetLogScale γ) ≤
      10 ^ 12 * smallSumsetGapScale C γ c ^ 4 := by
  have hV := one_le_smallSumsetGapScale hC hγ hγ' hc hc'
  have hLs : 1 ≤ smallSumsetLogScale γ := by
    rw [smallSumsetLogScale, le_div_iff₀ (ε_pos hγ)]
    linarith [ε_le_one_twelfth hγ hγ']
  obtain ⟨-, h⟩ := mul_log_mul_mul_le hLs hm (one_le_smallSumsetConstant (by linarith) γ)
    (smallSumsetLogScale_le_smallSumsetGapScale hC hγ hγ' hc hc') hmV
    (log_smallSumsetConstant_le_smallSumsetGapScale hC hγ hγ' hc hc')
  nlinarith [pow_le_pow_right₀ hV (by norm_num : 2 ≤ 4)]

/-- The quantities `(4 * s * log (m * smallSumsetConstant C γ * s)) ^ 2` in
`smallSumsetGapThreshold C γ c` are at most `10 ^ 12 * V ^ 4`, where
`V = smallSumsetGapScale C γ c`. -/
private lemma four_mul_mul_log_sq_le (hC : 1 ≤ C) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c)
    (hc' : c < 1) {s m : ℝ} (hs : 1 ≤ s) (hsV : s ≤ 384 * smallSumsetGapScale C γ c) (hm : 1 ≤ m)
    (hmV : m ≤ 120 * smallSumsetGapScale C γ c) :
    (4 * s * log (m * smallSumsetConstant C γ * s)) ^ 2 ≤ 10 ^ 12 * smallSumsetGapScale C γ c ^ 4 :=
      by
  have hV := one_le_smallSumsetGapScale hC hγ hγ' hc hc'
  obtain ⟨h₀, h⟩ := mul_log_mul_mul_le hs hm (one_le_smallSumsetConstant (by linarith) γ) hsV hmV
    (log_smallSumsetConstant_le_smallSumsetGapScale hC hγ hγ' hc hc')
  calc (4 * s * log (m * smallSumsetConstant C γ * s)) ^ 2 =
        16 * (s * log (m * smallSumsetConstant C γ * s)) ^ 2 := by ring
    _ ≤ 16 * (384 * (384 + 120 + 5) * smallSumsetGapScale C γ c ^ 2) ^ 2 := by gcongr
    _ ≤ 10 ^ 12 * smallSumsetGapScale C γ c ^ 4 := by
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ smallSumsetGapScale C γ c) 4]

/-- The quantities `(a * exp (changExponent C)) ^ 2` in `smallSumsetGapThreshold C γ c` are at most
`exp (10 ^ 12 * V ^ 4)` for `0 ≤ a ≤ 36 * V`, where `V = smallSumsetGapScale C γ c`. -/
private lemma sq_mul_exp_changExponent_le (hC : 1 ≤ C) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c)
    (hc' : c < 1) {a : ℝ} (ha : 0 ≤ a) (haV : a ≤ 36 * smallSumsetGapScale C γ c) :
    (a * exp (changExponent C)) ^ 2 ≤ exp (10 ^ 12 * smallSumsetGapScale C γ c ^ 4) := by
  have hV := one_le_smallSumsetGapScale hC hγ hγ' hc hc'
  grw [haV, le_exp_self (36 * smallSumsetGapScale C γ c)]
  rw [← exp_add, ← exp_natCast_mul, exp_le_exp]
  push_cast
  linarith [changExponent_le_smallSumsetGapScale hC hγ hγ' hc hc', le_self_pow₀ hV
    (by norm_num : 4 ≠ 0)]

/-- The threshold `smallSumsetAnalyticThreshold C γ` is at most `exp (10 ^ 12 * V ^ 4)`, where
`V = smallSumsetGapScale C γ c`. -/
private lemma smallSumsetAnalyticThreshold_le (hC : 1 ≤ C) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c)
    (hc' : c < 1) :
    smallSumsetAnalyticThreshold C γ ≤ exp (10 ^ 12 * smallSumsetGapScale C γ c ^ 4) := by
  have hV := one_le_smallSumsetGapScale hC hγ hγ' hc hc'
  have hV₄ : smallSumsetGapScale C γ c ≤ smallSumsetGapScale C γ c ^ 4 := le_self_pow₀ hV
    (by norm_num)
  rw [smallSumsetAnalyticThreshold, exp_le_exp]
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  · linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 56)]
  · linarith [changExponent_le_smallSumsetGapScale hC hγ hγ' hc hc']
  · exact two_mul_smallSumsetLogScale_mul_log_le hC hγ hγ' hc hc' (by norm_num) (by linarith)
  · exact four_mul_mul_log_sq_le hC hγ hγ' hc hc' (one_le_smallSumsetSqrtScale hC hγ hγ')
      (smallSumsetSqrtScale_le_smallSumsetGapScale hC hγ hγ' hc hc') (by norm_num) (by linarith)

/-- The threshold `smallSumsetSizeThreshold C γ` is at most `exp (10 ^ 12 * V ^ 4)`, where
`V = smallSumsetGapScale C γ c`. -/
private lemma smallSumsetSizeThreshold_le (hC : 1 ≤ C) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c)
    (hc' : c < 1) :
    smallSumsetSizeThreshold C γ ≤ exp (10 ^ 12 * smallSumsetGapScale C γ c ^ 4) := by
  have hV := one_le_smallSumsetGapScale hC hγ hγ' hc hc'
  rw [smallSumsetSizeThreshold]
  refine max_le ?_ (max_le ?_ (max_le ?_ (smallSumsetAnalyticThreshold_le hC hγ hγ' hc hc')))
  · grw [← one_le_exp (by positivity : (0 : ℝ) ≤ 10 ^ 12 * smallSumsetGapScale C γ c ^ 4),
      smallSumsetDensityExponent, min_le_left]
    rw [div_div, div_le_one (by positivity)]
    nlinarith [ε_le_one_twelfth hγ hγ', ε_pos hγ, one_le_pow₀ (n := 2) hC]
  · linarith [add_one_le_exp (10 ^ 12 * smallSumsetGapScale C γ c ^ 4), one_le_pow₀ (n := 4) hV]
  · exact sq_mul_exp_changExponent_le hC hγ hγ' hc hc' (by norm_num) (by linarith)

/-- The threshold `smallSumsetGapThreshold C γ c` of Lemma 2.1 is at most `exp (10 ^ 12 * V ^ 4)`,
where `V = smallSumsetGapScale C γ c`. -/
private lemma smallSumsetGapThreshold_le (hC : 1 ≤ C) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c)
    (hc' : c < 1) :
    smallSumsetGapThreshold C γ c ≤ exp (10 ^ 12 * smallSumsetGapScale C γ c ^ 4) := by
  have hV := one_le_smallSumsetGapScale hC hγ hγ' hc hc'
  have hK := densityCoefficient_le_smallSumsetGapScale hC hγ hγ' hc hc'
  have hM : max 42 (3 * densityCoefficient (3 + γ) c) ≤ 60 * smallSumsetGapScale C γ c :=
    max_le (by linarith) (by linarith)
  have hM₁ : (1 : ℝ) ≤ max 42 (3 * densityCoefficient (3 + γ) c) := le_max_of_le_left (by norm_num)
  rw [smallSumsetGapThreshold]
  refine max_le (smallSumsetSizeThreshold_le hC hγ hγ' hc hc')
    (max_le ?_ (exp_le_exp.2 (max_le ?_ ?_)))
  · exact sq_mul_exp_changExponent_le hC hγ hγ' hc hc'
      (by linarith [densityCoefficient_gt_one (τ := 3 + γ) (by linarith) hc hc']) (by linarith)
  · exact two_mul_smallSumsetLogScale_mul_log_le hC hγ hγ' hc hc' hM₁ hM
  · exact four_mul_mul_log_sq_le hC hγ hγ' hc hc' (one_le_smallSumsetGapSqrtScale hC hγ hγ' hc hc')
      (by linarith [smallSumsetGapSqrtScale_le_smallSumsetGapScale hC hγ hγ' hc hc']) (by linarith)
      (by linarith)

private lemma mediumSubsetConstant_add_changExponent_le (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c)
    (hc' : c < 1) :
    mediumSubsetConstant (moderateSumsetGapConstant (1 + γ) c) γ +
        changExponent (moderateSumsetGapConstant (1 + γ) c) ≤
      2 * 10 ^ 12 * exp (8200 / c) / (γ * explicitRemovalConstant γ c) ^ 2 := by
  have hT := explicitRemovalConstant_pos (c := c) hγ
  have hC : moderateSumsetGapConstant (1 + γ) c ^ 2 ≤ exp (8200 / c) := by
    grw [sq_le_exp_two_mul (by linarith [two_le_moderateSumsetGapConstant hγ hγ' hc hc'])
      (moderateSumsetGapConstant_le hγ hγ' hc hc'), mul_div_assoc']
    gcongr
    norm_num
  have hB := mediumSubsetConstant_le hγ hγ' hc hc'
  rw [le_div_iff₀ (by positivity)] at hB ⊢
  linarith [changExponent_le hγ hγ' hc hc', exp_pos (8200 / c),
    mul_le_of_le_one_right (changExponent_nonneg (C := moderateSumsetGapConstant (1 + γ) c)
        (by linarith [two_le_moderateSumsetGapConstant hγ hγ' hc hc']))
      (pow_le_one₀ (by positivity) (mul_explicitRemovalConstant_le_one hγ hγ' hc) (n := 2))]

/-- The scale `smallSumsetGapScale C γ c` for `C = moderateSumsetGapConstant (1 + γ) c` is at most
`2 * 10 ^ 12 * exp (8201 / c) / (γ * T) ^ 3`, where `T = explicitRemovalConstant γ c`. -/
private lemma smallSumsetGapScale_le (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) (hc' : c < 1) :
    smallSumsetGapScale (moderateSumsetGapConstant (1 + γ) c) γ c ≤
      2 * 10 ^ 12 * exp (8201 / c) / (γ * explicitRemovalConstant γ c) ^ 3 := by
  have hT := explicitRemovalConstant_pos (c := c) hγ
  calc smallSumsetGapScale (moderateSumsetGapConstant (1 + γ) c) γ c =
        (mediumSubsetConstant (moderateSumsetGapConstant (1 + γ) c) γ +
          changExponent (moderateSumsetGapConstant (1 + γ) c)) * (1 / γ) * (1 / c) := by
        rw [smallSumsetGapScale]
        ring
    _ ≤ 2 * 10 ^ 12 * exp (8200 / c) / (γ * explicitRemovalConstant γ c) ^ 2 *
        (1 / (γ * explicitRemovalConstant γ c)) * exp (1 / c) :=
        mul_le_mul (mul_le_mul (mediumSubsetConstant_add_changExponent_le hγ hγ' hc hc')
          (one_div_le_one_div_of_le (by positivity)
            (mul_le_of_le_one_right hγ.le (explicitRemovalConstant_le_one hγ hγ' hc)))
          (by positivity) (by positivity)) (le_exp_self _) (by positivity) (by positivity)
    _ = 2 * 10 ^ 12 * exp (8201 / c) / (γ * explicitRemovalConstant γ c) ^ 3 := by
        rw [(by ring : (8201 : ℝ) / c = 8200 / c + 1 / c), exp_add]
        ring

/-- `16 * 10 ^ 60 * exp (8201 / c) ^ 4 < exp (10 ^ 5 / c)` for `0 < c < 1`. -/
private lemma mul_exp_pow_lt (hc : 0 < c) (hc' : c < 1) :
    16 * 10 ^ 60 * exp (8201 / c) ^ 4 < exp (10 ^ 5 / c) := by
  calc 16 * 10 ^ 60 * exp (8201 / c) ^ 4 ≤ 2 ^ 204 * exp (8201 / c) ^ 4 := by
        gcongr
        norm_num
    _ ≤ exp ((204 : ℕ) / c) * exp (8201 / c) ^ 4 := by grw [two_pow_le_exp_div 204 hc hc']
    _ = exp (33008 / c) := by
        rw [← exp_natCast_mul, ← exp_add]
        congr 1
        push_cast
        ring
    _ < exp (10 ^ 5 / c) := exp_lt_exp.2 ((div_lt_div_iff_of_pos_right hc).2 (by norm_num))

/-- `10 ^ 9 / (γ ^ 3 * c ^ 2)` is at most the logarithm of the explicit threshold. -/
private lemma div_le_explicitLogThreshold (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) (hc' : c < 1) :
    10 ^ 9 / (γ ^ 3 * c ^ 2) ≤ explicitLogThreshold γ c := by
  have hT := explicitRemovalConstant_pos (c := c) hγ
  have hT₁ := explicitRemovalConstant_le_one hγ hγ' hc
  have hD : (γ * explicitRemovalConstant γ c) ^ 16 ≤ γ ^ 3 :=
    (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right hγ.le hT₁) 16).trans
      (pow_le_pow_of_le_one hγ.le hγ' (by norm_num))
  rw [explicitLogThreshold, (by ring : 10 ^ 9 / (γ ^ 3 * c ^ 2) = 10 ^ 9 / c ^ 2 / γ ^ 3)]
  refine div_le_div₀ (exp_pos _).le ?_ (by positivity) hD
  calc 10 ^ 9 / c ^ 2 ≤ (10 ^ 5 / c) ^ 2 / 2 := by
        rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg c]
    _ ≤ exp (10 ^ 5 / c) := by
        linarith [quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 10 ^ 5 / c),
          (by positivity : (0 : ℝ) ≤ 10 ^ 5 / c)]

/-- The threshold `smallSumsetGapThreshold` of Lemma 2.1 is below the explicit threshold. -/
lemma smallSumsetGapThreshold_lt_exp_explicitLogThreshold (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c)
    (hc' : c < 1) :
    smallSumsetGapThreshold (moderateSumsetGapConstant (1 + γ) c) γ c <
      exp (explicitLogThreshold γ c) := by
  have hC := two_le_moderateSumsetGapConstant hγ hγ' hc hc'
  have hD : 0 < γ * explicitRemovalConstant γ c := mul_pos hγ (explicitRemovalConstant_pos hγ)
  grw [smallSumsetGapThreshold_le (by linarith) hγ hγ' hc hc', exp_lt_exp]
  calc 10 ^ 12 * smallSumsetGapScale (moderateSumsetGapConstant (1 + γ) c) γ c ^ 4
      ≤ 10 ^ 12 * (2 * 10 ^ 12 * exp (8201 / c) / (γ * explicitRemovalConstant γ c) ^ 3) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans
          (one_le_smallSumsetGapScale (by linarith) hγ hγ' hc hc'))
            (smallSumsetGapScale_le hγ hγ' hc hc') 4)
          (by norm_num)
    _ = 16 * 10 ^ 60 * exp (8201 / c) ^ 4 / (γ * explicitRemovalConstant γ c) ^ 12 := by ring
    _ < exp (10 ^ 5 / c) / (γ * explicitRemovalConstant γ c) ^ 12 := by
        gcongr
        exact mul_exp_pow_lt hc hc'
    _ ≤ explicitLogThreshold γ c :=
        div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
          (pow_le_pow_of_le_one hD.le (mul_explicitRemovalConstant_le_one hγ hγ' hc) (by norm_num))

private lemma rpow_densityCoefficient_le_exp (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c)
    (hc' : c < 1) :
    (18 * densityCoefficient (3 + γ) c / γ) ^ (36 / γ) ≤ exp (3888 / (γ ^ 2 * c)) := by
  have hK₁ := densityCoefficient_gt_one (τ := 3 + γ) (by linarith) hc hc'
  rw [rpow_def_of_pos (by positivity), exp_le_exp]
  have h₁ : log (18 * densityCoefficient (3 + γ) c / γ) ≤ 108 / (γ * c) := by
    grw [log_le_self (by positivity)]
    rw [div_le_div_iff₀ hγ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left ((le_div_iff₀ hc).1 (densityCoefficient_le hγ' hc hc'))
      (by positivity : (0 : ℝ) ≤ 18 * γ)]
  grw [h₁]
  apply le_of_eq
  field_simp
  ring

private lemma one_add_div_le_div (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) (hc' : c < 1) :
    1 + 3888 / (γ ^ 2 * c) ≤ 10 ^ 9 / (γ ^ 3 * c ^ 2) := by
  have h₁ : γ ^ 3 * c ^ 2 ≤ γ ^ 2 * c := by
    rw [(by ring : γ ^ 3 * c ^ 2 = γ ^ 2 * c * (γ * c))]
    exact mul_le_of_le_one_right (by positivity) ((mul_le_of_le_one_left hc.le hγ').trans hc'.le)
  have h₂ : 1 ≤ 1 / (γ ^ 3 * c ^ 2) :=
    one_le_one_div (by positivity) ((mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ hγ.le hγ')).trans (pow_le_one₀ hc.le hc'.le))
  calc 1 + 3888 / (γ ^ 2 * c) ≤ 1 / (γ ^ 3 * c ^ 2) + 3888 / (γ ^ 3 * c ^ 2) :=
        add_le_add h₂ (div_le_div_of_nonneg_left (by norm_num) (by positivity) h₁)
    _ ≤ 10 ^ 9 / (γ ^ 3 * c ^ 2) := by
        rw [← add_div]
        gcongr
        norm_num

/-- The threshold `veryLargeSumsetThreshold` of the count of very large sumsets is below the
explicit threshold. -/
lemma veryLargeSumsetThreshold_le_exp_explicitLogThreshold (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c)
    (hc' : c < 1) :
    veryLargeSumsetThreshold γ c ≤ exp (explicitLogThreshold γ c) := by
  have hK₁ := densityCoefficient_gt_one (τ := 3 + γ) (by linarith) hc hc'
  rw [veryLargeSumsetThreshold]
  calc (⌈(18 * densityCoefficient (3 + γ) c / γ) ^ (36 / γ)⌉₊ : ℝ) ≤
        (18 * densityCoefficient (3 + γ) c / γ) ^ (36 / γ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ exp (3888 / (γ ^ 2 * c)) + 1 := by grw [rpow_densityCoefficient_le_exp hγ hγ' hc hc']
    _ ≤ exp (1 + 3888 / (γ ^ 2 * c)) := by
        rw [exp_add]
        nlinarith [add_one_le_exp (1 : ℝ),
          one_le_exp (by positivity : (0 : ℝ) ≤ 3888 / (γ ^ 2 * c))]
    _ ≤ exp (explicitLogThreshold γ c) :=
        exp_le_exp.2 ((one_add_div_le_div hγ hγ' hc hc').trans
          (div_le_explicitLogThreshold hγ hγ' hc hc'))

/-!
### Consequences for `n` above the threshold
-/

variable {n : ℕ}

lemma div_le_log_of_exp_explicitLogThreshold_le (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c)
    (hc' : c < 1) (hn : exp (explicitLogThreshold γ c) ≤ n) :
    10 ^ 9 / (γ ^ 3 * c ^ 2) ≤ log n :=
  (div_le_explicitLogThreshold hγ hγ' hc hc').trans
    ((le_log_iff_exp_le ((exp_pos _).trans_le hn)).2 hn)

lemma nine_le_of_exp_explicitLogThreshold_le (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) (hc' : c < 1)
    (hn : exp (explicitLogThreshold γ c) ≤ n) : 9 ≤ n := by
  have h : (10 : ℝ) ^ 9 ≤ 10 ^ 9 / (γ ^ 3 * c ^ 2) :=
    le_div_self (by norm_num) (by positivity) ((mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ hγ.le hγ')).trans (pow_le_one₀ hc.le hc'.le))
  exact_mod_cast (by linarith [add_one_le_exp (explicitLogThreshold γ c),
    div_le_explicitLogThreshold hγ hγ' hc hc'] : (9 : ℝ) ≤ n)

end

end DenseSetsWithoutLargeSumsets
