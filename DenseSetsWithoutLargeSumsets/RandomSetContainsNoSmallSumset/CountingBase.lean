/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import DenseSetsWithoutLargeSumsets.Combinatorics.Additive.ProperGAP
public import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.ZModModel
import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.Thresholds
import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.WitnessPairs
import Mathlib.Tactic.Lemma

/-!
# The base of the counting bounds

Let `k = pairCardThreshold (3 + γ) n δ`, let `L = smallSumsetConstant C γ` and let
`β = mediumSubsetConstant C γ`. The number of proper progressions and the number of pairs of small
subsets of a progression are both bounded by powers of `3 * L * k`. This file bounds the quantities
of the counting argument by `3 * L * k`, and bounds `log (3 * L * k)` in terms of `log n`.

## Main definitions

* `zmodModelGAPs`: the proper progressions in `ZMod q` of dimension between `1` and `k` with at most
  `⌈changCarrierBound (2 * k) (κ C)⌉₊` points.
* `natCastPreimage`: the elements of `A` whose cast to `ℤ` lies in `T`.

## Main statements

* `log_three_mul_mul_pairCardThreshold_le`: `log (3 * L * k) ≤ ε γ * log n / 8`.
* `mul_sqrt_mul_log_three_mul_mul_pairCardThreshold_le`:
  `β * √k * log (3 * L * k) ≤ ε γ * log n / 8`.
-/

public section

namespace DenseSetsWithoutLargeSumsets

open Finset Real ChangFreimanRuzsa

noncomputable section

/-- The proper progressions in `ZMod q` of dimension between `1` and
`k = pairCardThreshold (3 + γ) n δ` with at most `⌈changCarrierBound (2 * k) (κ C)⌉₊` points, where
`q = zmodModelQ`. -/
abbrev zmodModelGAPs {γ C : ℝ} {n : ℕ} (δ : unitInterval)
    (hn : smallSumsetSizeThreshold C γ < n) :
    Finset (GAP (ZMod (zmodModelQ (γ := γ) (C := C) (n := n) hn))) := by
  classical
  exact (Finset.Icc 1 (pairCardThreshold (3 + γ) n δ)).biUnion fun d ↦
    properGAPsZModOfDim d
        ⌈changCarrierBound (2 * pairCardThreshold (3 + γ) n δ) (κ C)⌉₊
        (zmodModelQ_prime (γ := γ) (C := C) (n := n) hn).pos

/-- The elements of `A` whose cast to `ℤ` lies in `T`. -/
abbrev natCastPreimage (A : Finset ℕ) (T : Finset ℤ) : Finset ℕ :=
  A.filter fun a ↦ (a : ℤ) ∈ T

lemma natCastPreimage_subset (A : Finset ℕ) (T : Finset ℤ) : natCastPreimage A T ⊆ A :=
  filter_subset _ _

lemma natCastImage_natCastPreimage_eq_of_subset {A : Finset ℕ} {T : Finset ℤ}
    (hT : T ⊆ natCastImage A) :
    natCastImage (natCastPreimage A T) = T :=
  natCastImage_filter_mem_eq_of_subset hT

lemma one_sub_ε_mul_le_card_natCastPreimage {γ : ℝ} {A : Finset ℕ} {T : Finset ℤ} {k : ℕ}
    (hAcard : #A = k) (hT : T ⊆ natCastImage A) (hTlarge : (1 - ε γ) * #(natCastImage A) ≤ #T) :
    (1 - ε γ) * k ≤ #(natCastPreimage A T) := by
  rwa [← card_natCastImage (natCastPreimage A T), natCastImage_natCastPreimage_eq_of_subset hT,
    ← hAcard, ← card_natCastImage A]

lemma natCastImage_nonempty_of_card_eq {A : Finset ℕ} {k : ℕ} (hAcard : #A = k) (hk : 0 < k) :
    (natCastImage A).Nonempty :=
  card_pos.1 (by rwa [card_natCastImage, hAcard])

lemma two_le_pairCardThreshold_of_one_le {γ C : ℝ} {n : ℕ} {δ : unitInterval} (hγ_pos : 0 < γ)
    (hC_one : 1 ≤ C) (hn : smallSumsetSizeThreshold C γ < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1) :
    2 ≤ pairCardThreshold (3 + γ) n δ := by
  have hκ : 6 ≤ ⌈κ C⌉₊ := mod_cast (κ_ge_six_of_one_le hC_one).trans (Nat.le_ceil _)
  have h := two_mul_ceil_κ_sub_one_le_pairCardThreshold hγ_pos hC_one
    (one_lt_nat_of_smallSumsetSizeThreshold_lt hn) hδ_lower hδ_upper
  grind

private lemma four_le_pairCardThreshold {γ C : ℝ} {n : ℕ} {δ : unitInterval} (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ 1) (hC_one : 1 ≤ C) (hn : smallSumsetSizeThreshold C γ < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1) :
    (4 : ℝ) ≤ pairCardThreshold (3 + γ) n δ := by
  linarith [fourteen_mul_sq_lt_ε_mul_pairCardThreshold hγ_pos hC_one
      (one_lt_nat_of_smallSumsetSizeThreshold_lt hn) hδ_lower hδ_upper,
    mul_le_mul_of_nonneg_right (ε_le_one_twelfth hγ_pos hγ_le)
      (Nat.cast_nonneg (pairCardThreshold (3 + γ) n δ)),
    one_le_pow₀ hC_one (n := 2)]

private lemma two_le_mediumSubsetConstant_mul_sqrt {γ C : ℝ} {n : ℕ} {δ : unitInterval}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (hC_one : 1 ≤ C) (hn : smallSumsetSizeThreshold C γ < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hC_two : 0 < 2 * C) :
    2 ≤ mediumSubsetConstant C γ * √(pairCardThreshold (3 + γ) n δ) := by
  have h : 2 ≤ √(pairCardThreshold (3 + γ) n δ : ℝ) := le_sqrt_of_sq_le
    (by linarith [four_le_pairCardThreshold hγ_pos hγ_le hC_one hn hδ_lower hδ_upper])
  nlinarith [one_le_mediumSubsetConstant hC_two γ]

lemma ceil_mul_sqrt_succ_le_two_mul {γ C : ℝ} {n : ℕ} {δ : unitInterval} (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ 1) (hC_one : 1 ≤ C) (hn : smallSumsetSizeThreshold C γ < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hC_two : 0 < 2 * C) :
    ((⌈mediumSubsetConstant C γ * √(pairCardThreshold (3 + γ) n δ)⌉₊ + 1 : ℕ) : ℝ) ≤
      2 * mediumSubsetConstant C γ * √(pairCardThreshold (3 + γ) n δ) := by
  have h := two_le_mediumSubsetConstant_mul_sqrt hγ_pos hγ_le hC_one hn hδ_lower hδ_upper hC_two
  push_cast
  linarith [Nat.ceil_lt_add_one (zero_le_two.trans h)]

private lemma changCarrierBound_two_mul_le (C γ : ℝ) (k : ℕ) :
    changCarrierBound (2 * k) (κ C) ≤ 2 * (smallSumsetConstant C γ * k) := by
  rw [changCarrierBound, Nat.cast_mul, Nat.cast_two, mul_left_comm]
  gcongr
  exact le_max_left _ _

private lemma two_le_smallSumsetConstant_mul_pairCardThreshold {γ C : ℝ} {n : ℕ} {δ : unitInterval}
    (hγ_pos : 0 < γ) (hC_one : 1 ≤ C) (hn : smallSumsetSizeThreshold C γ < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hC_two : 0 < 2 * C) :
    2 ≤ smallSumsetConstant C γ * (pairCardThreshold (3 + γ) n δ) := by
  have hk : (2 : ℝ) ≤ pairCardThreshold (3 + γ) n δ :=
    mod_cast two_le_pairCardThreshold_of_one_le hγ_pos hC_one hn hδ_lower hδ_upper
  nlinarith [one_le_smallSumsetConstant hC_two γ]

lemma ceil_changCarrierBound_succ_le_three_mul_mul {γ C : ℝ} {n : ℕ} {δ : unitInterval}
    (hγ_pos : 0 < γ) (hC_one : 1 ≤ C) (hn : smallSumsetSizeThreshold C γ < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hC_two : 0 < 2 * C) :
    ((⌈changCarrierBound (2 * pairCardThreshold (3 + γ) n δ) (κ C)⌉₊ + 1 : ℕ) : ℝ) ≤
      3 * smallSumsetConstant C γ * (pairCardThreshold (3 + γ) n δ) := by
  have h : 0 ≤ changCarrierBound (2 * pairCardThreshold (3 + γ) n δ) (κ C) :=
    mul_nonneg (exp_pos _).le (Nat.cast_nonneg _)
  push_cast
  linarith [Nat.ceil_lt_add_one h, changCarrierBound_two_mul_le C γ (pairCardThreshold (3 + γ) n δ),
    two_le_smallSumsetConstant_mul_pairCardThreshold hγ_pos hC_one hn hδ_lower hδ_upper hC_two]

lemma two_mul_one_add_ε_le {γ : ℝ} (hγ_pos : 0 < γ) :
    2 * (1 + ε γ) ≤ (1 - 3 * ε γ) * (3 + γ) := by
  unfold ε
  field_simp
  nlinarith

lemma one_le_three_mul_mul_pairCardThreshold {γ C : ℝ} {n : ℕ} {δ : unitInterval} (hγ_pos : 0 < γ)
    (hC_one : 1 ≤ C) (hn : smallSumsetSizeThreshold C γ < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hC_two : 0 < 2 * C) :
    1 ≤ 3 * smallSumsetConstant C γ * (pairCardThreshold (3 + γ) n δ) := by
  linarith [two_le_smallSumsetConstant_mul_pairCardThreshold hγ_pos hC_one hn hδ_lower hδ_upper
    hC_two]

private lemma three_mul_mul_pairCardThreshold_pos {γ C : ℝ} {n : ℕ} {δ : unitInterval}
    (hγ_pos : 0 < γ) (hC_one : 1 ≤ C) (hn : smallSumsetSizeThreshold C γ < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hC_two : 0 < 2 * C) :
    0 < 3 * smallSumsetConstant C γ * (pairCardThreshold (3 + γ) n δ) :=
  zero_lt_one.trans_le (one_le_three_mul_mul_pairCardThreshold hγ_pos hC_one hn hδ_lower hδ_upper
    hC_two)

lemma ceil_changCarrierBound_le_three_mul_mul {γ C : ℝ} {n : ℕ} {δ : unitInterval} (hγ_pos : 0 < γ)
    (hC_one : 1 ≤ C) (hn : smallSumsetSizeThreshold C γ < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hC_two : 0 < 2 * C) :
    ⌈changCarrierBound (2 * pairCardThreshold (3 + γ) n δ) (κ C)⌉₊ ≤
      3 * smallSumsetConstant C γ * (pairCardThreshold (3 + γ) n δ) := by
  have h := ceil_changCarrierBound_succ_le_three_mul_mul hγ_pos hC_one hn hδ_lower
    hδ_upper hC_two
  push_cast at h
  linarith

lemma ceil_mul_sqrt_succ_le_three_mul_mul {γ C : ℝ} {n : ℕ} {δ : unitInterval} (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ 1) (hC_one : 1 ≤ C) (hn : smallSumsetSizeThreshold C γ < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hC_two : 0 < 2 * C) :
    ((⌈mediumSubsetConstant C γ * √(pairCardThreshold (3 + γ) n δ)⌉₊ + 1 : ℕ) : ℝ) ≤
      3 * smallSumsetConstant C γ * (pairCardThreshold (3 + γ) n δ) := by
  have hk := four_le_pairCardThreshold hγ_pos hγ_le hC_one hn hδ_lower hδ_upper
  have hL := (smallSumsetConstant_pos C γ).le
  have hs : √(pairCardThreshold (3 + γ) n δ : ℝ) ≤ pairCardThreshold (3 + γ) n δ :=
    sqrt_le_self_iff.2 (Or.inr (by linarith))
  grw [ceil_mul_sqrt_succ_le_two_mul hγ_pos hγ_le hC_one hn hδ_lower hδ_upper hC_two]
  linarith [mul_le_mul (mediumSubsetConstant_le_smallSumsetConstant hC_two γ) hs (sqrt_nonneg _) hL,
    mul_nonneg hL (zero_le_four.trans hk)]

lemma zmodModelQ_le_mul_three_mul_mul {γ C : ℝ} {n : ℕ} {δ : unitInterval} (hγ_pos : 0 < γ)
    (hC_one : 1 ≤ C) (hn : smallSumsetSizeThreshold C γ < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hC_two : 0 < 2 * C) :
    (zmodModelQ hn) ≤
      n * (3 * smallSumsetConstant C γ * (pairCardThreshold (3 + γ) n δ)) := by
  have hq : (zmodModelQ hn : ℝ) ≤ 4 * n := mod_cast zmodModelQ_le_four_mul hn
  nlinarith [cast_pos_of_smallSumsetSizeThreshold_lt hn,
    two_le_smallSumsetConstant_mul_pairCardThreshold hγ_pos hC_one hn hδ_lower hδ_upper hC_two]

private lemma three_mul_mul_pairCardThreshold_le {γ C c : ℝ} {n : ℕ} {δ : unitInterval}
    (hγ_pos : 0 < γ) (hc_pos : 0 < c) (hn : smallSumsetSizeThreshold C γ < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper_c : δ ≤ 1 - c) :
    3 * smallSumsetConstant C γ * (pairCardThreshold (3 + γ) n δ) ≤
      max 42 (3 * densityCoefficient (3 + γ) c) * smallSumsetConstant C γ * log n := by
  have hL := (smallSumsetConstant_pos C γ).le
  linarith [mul_le_mul_of_nonneg_left
      (pairCardThreshold_le_density_log_of_lower_density hγ_pos hc_pos hn hδ_lower hδ_upper_c)
      (mul_nonneg zero_le_three hL),
    mul_le_mul_of_nonneg_right (le_max_right 42 (3 * densityCoefficient (3 + γ) c))
      (mul_nonneg hL (log_natCast_nonneg n))]

/-- The logarithm of the base `3 * L * k` is at most `ε γ * log n / 8`. -/
lemma log_three_mul_mul_pairCardThreshold_le {γ C c : ℝ} {n : ℕ} {δ : unitInterval} (hγ_pos : 0 < γ)
    (hC_one : 1 ≤ C) (hc_pos : 0 < c) (hn : smallSumsetSizeThreshold C γ < n)
    (hn_gap : smallSumsetGapThreshold C γ c < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hδ_upper_c : δ ≤ 1 - c) (hC_two : 0 < 2 * C) (hε : 0 < ε γ) :
    log (3 * smallSumsetConstant C γ * (pairCardThreshold (3 + γ) n δ)) ≤
      ε γ * log (n : ℝ) / 8 := by
  have h := smallSumsetLogScale_mul_log_le_log (c := c) hε hn_gap
  rw [smallSumsetLogScale, div_mul_eq_mul_div, div_le_iff₀ hε] at h
  linarith [log_le_log (three_mul_mul_pairCardThreshold_pos hγ_pos hC_one hn hδ_lower hδ_upper
    hC_two)
    (three_mul_mul_pairCardThreshold_le hγ_pos hc_pos hn hδ_lower hδ_upper_c)]

/-- With `β = mediumSubsetConstant C γ`, the product `β * √k * log (3 * L * k)` is at most
`ε γ * log n / 8`. -/
lemma mul_sqrt_mul_log_three_mul_mul_pairCardThreshold_le {γ C c : ℝ} {n : ℕ} {δ : unitInterval}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (hC_one : 1 ≤ C) (hc_pos : 0 < c) (hc_lt : c < 1)
    (hn : smallSumsetSizeThreshold C γ < n) (hn_gap : smallSumsetGapThreshold C γ c < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hδ_upper_c : δ ≤ 1 - c) (hC_two : 0 < 2 * C) (hε : 0 < ε γ) :
    mediumSubsetConstant C γ * √(pairCardThreshold (3 + γ) n δ) *
        log (3 * smallSumsetConstant C γ * (pairCardThreshold (3 + γ) n δ)) ≤
      ε γ * log (n : ℝ) / 8 := by
  have hβ : 0 ≤ mediumSubsetConstant C γ := zero_le_one.trans (one_le_mediumSubsetConstant hC_two γ)
  have hk := sqrt_le_sqrt
    (pairCardThreshold_le_density_log_of_lower_density hγ_pos hc_pos hn hδ_lower hδ_upper_c)
  rw [sqrt_mul (zero_le_one.trans (one_lt_densityCoefficient hγ_pos hc_pos hc_lt).le)] at hk
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hk hβ)
    (log_le_log (three_mul_mul_pairCardThreshold_pos hγ_pos hC_one hn hδ_lower hδ_upper hC_two)
      (three_mul_mul_pairCardThreshold_le hγ_pos hc_pos hn hδ_lower hδ_upper_c))
    (log_nonneg (one_le_three_mul_mul_pairCardThreshold hγ_pos hC_one hn hδ_lower hδ_upper hC_two))
    (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right
    (smallSumsetGapSqrtScale_mul_log_le_sqrt_log hγ_pos hγ_le hC_two hε hc_pos hc_lt hn_gap)
    (sqrt_nonneg (log n))
  rw [mul_self_sqrt (log_natCast_nonneg n), smallSumsetGapSqrtScale, div_mul_eq_mul_div,
    div_mul_eq_mul_div, div_le_iff₀ hε] at h₂
  linarith

end

end DenseSetsWithoutLargeSumsets
