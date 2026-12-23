/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ChangFreimanRuzsa.Covering.Container
public import DenseSetsWithoutLargeSumsets.SumsetEvents
public import LargeSumsetsFromMediumSizedSubsets.MediumSizedSubsets.Constant
import Mathlib.Tactic.Lemma

/-!
# Constants of the random set argument

This file defines the constants in the proof that a random set contains no pair of sets with a small
sumset, from *Dense sets without large sumsets* (Dahia, Marciano, Souza). The proof fixes a doubling
constant `C` and an error `γ`, moves the problem from `[n]` to `ZMod q` for a prime
`2 * n ≤ q ≤ 4 * n`, and needs `n` to be large and the density to be at least `n ^ (-α)`.

## Main definitions

* `changSizeExponent`: the exponent in the size bound of Chang's theorem.
* `ε`: the error `ε = γ / (4 * (γ + 2))`.
* `κ`: the doubling constant `κ = 6 * C ^ 2` given to Chang's theorem.
* `mediumSubsetConstant`: the constant of the Bollobás–Leader–Tiba theorem for `K = 2 * C` and `ε`.
* `smallSumsetConstant`: the maximum of the constant of Chang's theorem and
  `4 * mediumSubsetConstant`.
* `smallSumsetDensityExponent`: the exponent `α`.
* `smallSumsetSizeThreshold`, `smallSumsetGapThreshold`: the lower bounds on `n`.
-/

public section

namespace DenseSetsWithoutLargeSumsets

open ChangFreimanRuzsa LargeSumsetsFromMediumSizedSubsets

noncomputable section

/-- The exponent `10 ^ 10 * κ ^ 2 * (1 + log κ) ^ 3 + 2 * κ * log 2` in the size bound of Chang's
theorem in `ZMod q`, for doubling `κ` and a `2`-proper progression. -/
@[expose] def changSizeExponent (κ : ℝ) : ℝ :=
  10 ^ 10 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log 2

/-- The bound `exp (changSizeExponent κ) * k` on the size of the proper progression that Chang's
theorem gives for a set of size at most `k` and doubling at most `κ`. -/
@[expose] def changCarrierBound (k : ℕ) (κ : ℝ) : ℝ := Real.exp (changSizeExponent κ) * k

/-- The error `ε = γ / (4 * (γ + 2))`. -/
@[expose] def ε (γ : ℝ) : ℝ := γ / (4 * (γ + 2))

/-- The doubling constant `κ = 6 * C ^ 2` given to Chang's theorem. -/
@[expose] def κ (C : ℝ) : ℝ := 6 * C ^ (2 : ℕ)

/-- The exponent of Chang's theorem for doubling `κ C`. -/
@[expose] def changExponent (C : ℝ) : ℝ := changSizeExponent (κ C)

/-- The constant of the Bollobás–Leader–Tiba theorem, in its deterministic form, for `K = 2 * C` and
the error `ε γ`. -/
@[expose] def mediumSubsetConstant (C γ : ℝ) : ℝ :=
  8 * (MediumSizedSubsets.c (2 * C) (ε γ) + 2 * C + 1) ^ 2

/-- The maximum of `exp (changExponent C)` and `4 * mediumSubsetConstant C γ`. -/
@[expose] def smallSumsetConstant (C γ : ℝ) :
    ℝ := max (Real.exp (changExponent C)) (4 * mediumSubsetConstant C γ)

lemma one_le_mediumSubsetConstant {C : ℝ} (hC : 0 < 2 * C) (γ : ℝ) :
    1 ≤ mediumSubsetConstant C γ := by
  rw [mediumSubsetConstant]
  nlinarith [(MediumSizedSubsets.c (2 * C) (ε γ)).cast_nonneg (α := ℝ)]

lemma mediumSubsetConstant_le_smallSumsetConstant {C : ℝ} (hC : 0 < 2 * C) (γ : ℝ) :
    mediumSubsetConstant C γ ≤ smallSumsetConstant C γ := by
  unfold smallSumsetConstant
  grw [← le_max_right]
  linarith [one_le_mediumSubsetConstant hC γ]

lemma one_le_smallSumsetConstant {C : ℝ} (hC : 0 < 2 * C) (γ : ℝ) : 1 ≤ smallSumsetConstant C γ :=
  (one_le_mediumSubsetConstant hC γ).trans (mediumSubsetConstant_le_smallSumsetConstant hC γ)

lemma smallSumsetConstant_pos (C γ : ℝ) : 0 < smallSumsetConstant C γ :=
  (Real.exp_pos (changExponent C)).trans_le (le_max_left _ _)

/-- The scale `8 / ε γ` of the logarithmic condition on `n`. -/
@[expose] def smallSumsetLogScale (γ : ℝ) : ℝ := 8 / ε γ

/-- The scale `8 * mediumSubsetConstant C γ * √14 / ε γ`. -/
@[expose] def smallSumsetSqrtScale (C γ : ℝ) :
    ℝ := 8 * mediumSubsetConstant C γ * Real.sqrt 14 / ε γ

/-- The scale `8 * mediumSubsetConstant C γ * √K / ε γ` of the square root condition on `n`, where
`K = densityCoefficient (3 + γ) c`. -/
@[expose] def smallSumsetGapSqrtScale (C γ c : ℝ) : ℝ :=
  8 * mediumSubsetConstant C γ * Real.sqrt (densityCoefficient (3 + γ) c) / ε γ

lemma smallSumsetLogScale_pos {γ : ℝ} (hε : 0 < ε γ) : 0 < smallSumsetLogScale γ := by
  rw [smallSumsetLogScale]
  positivity

/-- A lower bound on `n` in terms of `C` and `γ`. It is the exponential of the maximum of four
quantities, so that `n` above it satisfies four conditions on `log n`. -/
@[expose] def smallSumsetAnalyticThreshold (C γ : ℝ) : ℝ :=
  Real.exp <| max (4 * Real.log (56 : ℝ) + 1) <|
    max (2 * changExponent C) <|
      max (2 * smallSumsetLogScale γ * Real.log (42 * smallSumsetConstant C γ * smallSumsetLogScale
        γ))
        ((4 * smallSumsetSqrtScale C γ * Real.log (84 * smallSumsetConstant C γ *
          smallSumsetSqrtScale C γ)) ^
          (2 : ℕ))

/-- The exponent `α`. The densities considered are those larger than `n ^ (-α)`. -/
@[expose] def smallSumsetDensityExponent (C γ : ℝ) : ℝ := min
    ((2 + γ) * ε γ / (12 * C ^ (2 : ℕ)))
    ((2 + γ) / (2 * Real.exp (containerExponent (κ C)))) / 2

lemma ε_pos {γ : ℝ} (hγ : 0 < γ) : 0 < ε γ := by
  unfold ε
  positivity

lemma ε_div_two (γ : ℝ) : ε γ / 2 = γ / (8 * (γ + 2)) := by
  rw [ε, div_div]
  ring

lemma ε_le_one_twelfth {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) : ε γ ≤ 1 / 12 := by
  rw [ε, div_le_iff₀ (by positivity)]
  linarith

lemma ε_lt_one_half {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) : ε γ < 1 / 2 :=
  (ε_le_one_twelfth hγ_pos hγ_le).trans_lt (by norm_num)

lemma half_le_one_sub_ε {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) : (1 / 2 : ℝ) ≤ 1 - ε γ := by
  linarith [ε_le_one_twelfth hγ_pos hγ_le]

lemma one_sub_three_mul_ε_pos {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) : 0 < 1 - 3 * ε γ := by
  linarith [ε_le_one_twelfth hγ_pos hγ_le]

/-- The lower bound on `n` in terms of `C` and `γ`. -/
@[expose] def smallSumsetSizeThreshold (C γ : ℝ) : ℝ := max (smallSumsetDensityExponent C γ)
    (max 2 (max ((36 * Real.exp (changExponent C)) ^ (2 : ℕ))
      (smallSumsetAnalyticThreshold C γ)))

/-- The lower bound on `n` in terms of `C`, `γ` and the gap `c` between the density and `1`. -/
@[expose] def smallSumsetGapThreshold (C γ c : ℝ) : ℝ :=
  max (smallSumsetSizeThreshold C γ) <| max
    ((2 * densityCoefficient (3 + γ) c * Real.exp (changExponent C)) ^ (2 : ℕ)) <|
    Real.exp <| max
      (2 * smallSumsetLogScale γ * Real.log
        (max 42 (3 * densityCoefficient (3 + γ) c) * smallSumsetConstant C γ * smallSumsetLogScale
          γ))
      ((4 * smallSumsetGapSqrtScale C γ c * Real.log
        (2 * max 42 (3 * densityCoefficient (3 + γ) c) * smallSumsetConstant C γ *
          smallSumsetGapSqrtScale C γ c)) ^ (2 : ℕ))

lemma smallSumsetSizeThreshold_le_smallSumsetGapThreshold (C γ c : ℝ) :
    smallSumsetSizeThreshold C γ ≤ smallSumsetGapThreshold C γ c :=
  le_max_left _ _

lemma two_le_smallSumsetSizeThreshold (C γ : ℝ) : (2 : ℝ) ≤ smallSumsetSizeThreshold C γ :=
  le_max_of_le_right (le_max_left _ _)

lemma smallSumsetAnalyticThreshold_le_smallSumsetSizeThreshold (C γ : ℝ) :
    smallSumsetAnalyticThreshold C γ ≤ smallSumsetSizeThreshold C γ :=
  le_max_of_le_right (le_max_of_le_right (le_max_right _ _))

lemma pos_of_smallSumsetSizeThreshold_lt {C γ : ℝ} {n : ℕ} (hn : smallSumsetSizeThreshold C γ < n) :
    0 < n := by
  rw [← Nat.cast_pos (α := ℝ)]
  linarith [two_le_smallSumsetSizeThreshold C γ]

end

end DenseSetsWithoutLargeSumsets
