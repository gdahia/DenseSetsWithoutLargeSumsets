/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import DenseSetsWithoutLargeSumsets.Combinatorics.Additive.ProperGAP
public import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.ZModModel
import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.CountingBase
import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.Thresholds
import Mathlib.Tactic.Lemma

/-!
# The bound on the term of each dimension

Let `k = pairCardThreshold (3 + γ) n δ`, let `L = smallSumsetConstant C γ`, let
`β = mediumSubsetConstant C γ`, let `s = ⌈changCarrierBound (2 * k) (κ C)⌉₊` and let
`m = ⌈β * √k⌉₊`. The union bound over the proper progressions of dimension `d` in `ZMod q` with at
most `s` points, and over the pairs of subsets of size at most `m` of such a progression, has the
term

`N * ((m + 1) * (s + 1) ^ m) ^ 2 * exp (-(1 - 3 * ε γ) * d * k * log (1 / δ))`,

where `N ≤ q ^ (d + 1) * s ^ d` is the number of these progressions and `(m + 1) * (s + 1) ^ m`
bounds the number of these subsets. Since `q ≤ n * (3 * L * k)`, `s + 1 ≤ 3 * L * k` and
`m + 1 ≤ min (3 * L * k) (2 * β * √k)`, this term is at most

`exp ((d + 1) * (log n + 2 * log (3 * L * k)) + 4 * β * √k * log (3 * L * k)
  - (1 - 3 * ε γ) * d * k * log (1 / δ))`.

## Main statements

* `card_properGAPsZModOfDim_mul_mul_exp_le`: for `1 ≤ d ≤ k`, the term of dimension `d` is at most
  `n ^ (-(ε γ / 2))`.
-/

public section

namespace DenseSetsWithoutLargeSumsets

open Finset Real

noncomputable section

private lemma natCast_pow_le_exp {a m : ℕ} {B : ℝ} (hB : 0 < B) (ha : a ≤ B) :
    ((a ^ m : ℕ) : ℝ) ≤ exp (m * log B) := by
  rw [mul_comm, ← rpow_def_of_pos hB, rpow_natCast, Nat.cast_pow]
  exact pow_le_pow_left₀ a.cast_nonneg ha m

private lemma natCast_pow_mul_pow_le_exp {q s d : ℕ} {N B : ℝ} (hN : 0 < N) (hB : 1 ≤ B)
    (hq : q ≤ N * B) (hs : s ≤ B) :
    ((q ^ (d + 1) * s ^ d : ℕ) : ℝ) ≤ exp ((d + 1) * (log N + 2 * log B)) := by
  have hB₀ : 0 < B := by linarith
  rw [Nat.cast_mul]
  grw [mul_le_mul (natCast_pow_le_exp (mul_pos hN hB₀) hq) (natCast_pow_le_exp hB₀ hs) (by
    positivity) (by positivity)]
  rw [← exp_add, exp_le_exp, log_mul hN.ne' hB₀.ne']
  push_cast
  linarith [log_nonneg hB]

private lemma natCast_succ_mul_pow_le_exp {m s : ℕ} {B T : ℝ} (hB : 1 ≤ B)
    (hm : ((m + 1 : ℕ) : ℝ) ≤ B) (hs : ((s + 1 : ℕ) : ℝ) ≤ B) (hT : ((m + 1 : ℕ) : ℝ) ≤ 2 * T) :
    (((m + 1) * (s + 1) ^ m : ℕ) : ℝ) ≤ exp (2 * T * log B) := by
  have hB₀ : 0 < B := by linarith
  have h := mul_le_mul_of_nonneg_right hT (log_nonneg hB)
  rw [Nat.cast_mul]
  grw [mul_le_mul (hm.trans_eq (exp_log hB₀).symm) (natCast_pow_le_exp hB₀ hs) (by positivity) (by
    positivity)]
  rw [← exp_add, exp_le_exp]
  push_cast at h
  linarith

private lemma one_add_ε_mul_log_le {γ C : ℝ} {n : ℕ} {δ : unitInterval} {d : ℕ} (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ 1) (hn : smallSumsetSizeThreshold C γ < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hd : (1 : ℝ) ≤ d) :
    (1 + ε γ) * (d + 1) * log n ≤
      (1 - 3 * ε γ) * d * (pairCardThreshold (3 + γ) n δ) * log (1 / δ) := by
  have hk := mul_log_div_le_pairCardThreshold (γ := γ) (n := n) (δ := δ)
  rw [div_le_iff₀ (log_one_div_unitInterval_pos
    (zero_lt_one.trans (one_lt_nat_of_smallSumsetSizeThreshold_lt hn)) hδ_lower hδ_upper)] at hk
  have hd₀ : (0 : ℝ) ≤ d := zero_le_one.trans hd
  linarith [mul_le_mul_of_nonneg_left hk
      (mul_nonneg (one_sub_three_mul_ε_pos hγ_pos hγ_le).le hd₀),
    mul_le_mul_of_nonneg_right (two_mul_one_add_ε_le hγ_pos)
      (mul_nonneg hd₀ (log_natCast_nonneg n)),
    mul_nonneg (mul_nonneg (by linarith [ε_pos hγ_pos] : 0 ≤ 1 + ε γ) (log_natCast_nonneg n))
      (sub_nonneg.2 hd)]

private lemma summand_exponent_le {γ C c : ℝ} {n : ℕ} {δ : unitInterval} {d : ℕ} (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ 1) (hC_one : 1 ≤ C) (hc_pos : 0 < c) (hc_lt : c < 1)
    (hn : smallSumsetSizeThreshold C γ < n) (hn_gap : smallSumsetGapThreshold C γ c < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hδ_upper_c : δ ≤ 1 - c) (hC_two : 0 < 2 * C) (hε : 0 < ε γ)
    (hd : d ∈ Finset.Icc 1 (pairCardThreshold (3 + γ) n δ)) :
    (d + 1) * (log n +
        2 * log (3 * smallSumsetConstant C γ * (pairCardThreshold (3 + γ) n δ))) +
        4 * mediumSubsetConstant C γ * √(pairCardThreshold (3 + γ) n δ) *
          log (3 * smallSumsetConstant C γ * (pairCardThreshold (3 + γ) n δ)) -
        (1 - 3 * ε γ) * d * (pairCardThreshold (3 + γ) n δ) * log (1 / δ) ≤
      -(ε γ / 2) * log n := by
  obtain ⟨hd₁, -⟩ := mem_Icc.1 hd
  rify at hd₁
  have hlog := mul_nonneg hε.le (log_natCast_nonneg n)
  linarith [one_add_ε_mul_log_le hγ_pos hγ_le hn hδ_lower hδ_upper hd₁,
    mul_le_mul_of_nonneg_left
      (log_three_mul_mul_pairCardThreshold_le hγ_pos hC_one hc_pos hn hn_gap
        hδ_lower hδ_upper hδ_upper_c hC_two hε) (by positivity : 0 ≤ 2 * ((d : ℝ) + 1)),
    mul_sqrt_mul_log_three_mul_mul_pairCardThreshold_le hγ_pos hγ_le hC_one hc_pos hc_lt hn
      hn_gap hδ_lower hδ_upper hδ_upper_c hC_two hε,
    mul_nonneg hlog (sub_nonneg.2 hd₁)]

/-- Let `k = pairCardThreshold (3 + γ) n δ`, `s = ⌈changCarrierBound (2 * k) (κ C)⌉₊` and
`m = ⌈mediumSubsetConstant C γ * √k⌉₊`. For `1 ≤ d ≤ k`, the number of proper progressions of
dimension `d` in `ZMod q` with at most `s` points, times `((m + 1) * (s + 1) ^ m) ^ 2`, times
`exp (-(1 - 3 * ε γ) * d * k * log (1 / δ))`, is at most `n ^ (-(ε γ / 2))`. -/
lemma card_properGAPsZModOfDim_mul_mul_exp_le {γ C c : ℝ} {n : ℕ} {δ : unitInterval} {d : ℕ}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (hC_one : 1 ≤ C) (hc_pos : 0 < c) (hc_lt : c < 1)
    (hn : smallSumsetSizeThreshold C γ < n) (hn_gap : smallSumsetGapThreshold C γ c < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hδ_upper_c : δ ≤ 1 - c) (hC_two : 0 < 2 * C) (hε : 0 < ε γ)
    (hd : d ∈ Finset.Icc 1 (pairCardThreshold (3 + γ) n δ)) :
    #(properGAPsZModOfDim d
        ⌈changCarrierBound (2 * pairCardThreshold (3 + γ) n δ) (κ C)⌉₊
        (zmodModelQ_prime hn).pos) *
        ((((⌈mediumSubsetConstant C γ * √(pairCardThreshold (3 + γ) n δ)⌉₊ + 1) *
            (⌈changCarrierBound (2 * pairCardThreshold (3 + γ) n δ) (κ C)⌉₊ + 1) ^
              ⌈mediumSubsetConstant C γ * √(pairCardThreshold (3 + γ) n δ)⌉₊ : ℕ) : ℝ) *
          (((⌈mediumSubsetConstant C γ * √(pairCardThreshold (3 + γ) n δ)⌉₊ + 1) *
            (⌈changCarrierBound (2 * pairCardThreshold (3 + γ) n δ) (κ C)⌉₊ + 1) ^
              ⌈mediumSubsetConstant C γ * √(pairCardThreshold (3 + γ) n δ)⌉₊ : ℕ) : ℝ)) *
        exp (-((1 - 3 * ε γ) * d * (pairCardThreshold (3 + γ) n δ)) * log (1 / δ)) ≤
      n ^ (-(ε γ / 2)) := by
  have hn₀ := cast_pos_of_smallSumsetSizeThreshold_lt hn
  have hB := one_le_three_mul_mul_pairCardThreshold hγ_pos hC_one hn hδ_lower hδ_upper hC_two
  have hgap := ((Nat.cast_le (α := ℝ)).2 (card_properGAPsZModOfDim_le (d := d)
    (zmodModelQ_prime hn).pos)).trans (natCast_pow_mul_pow_le_exp hn₀ hB
      (zmodModelQ_le_mul_three_mul_mul hγ_pos hC_one hn hδ_lower hδ_upper hC_two)
      (ceil_changCarrierBound_le_three_mul_mul hγ_pos hC_one hn hδ_lower hδ_upper hC_two))
  have hsub := natCast_succ_mul_pow_le_exp hB
    (ceil_mul_sqrt_succ_le_three_mul_mul hγ_pos hγ_le hC_one hn hδ_lower hδ_upper hC_two)
    (ceil_changCarrierBound_succ_le_three_mul_mul hγ_pos hC_one hn hδ_lower hδ_upper
      hC_two)
    ((ceil_mul_sqrt_succ_le_two_mul hγ_pos hγ_le hC_one hn hδ_lower hδ_upper
      hC_two).trans_eq (mul_assoc _ _ _))
  grw [mul_le_mul_of_nonneg_right (mul_le_mul hgap (mul_le_mul hsub hsub (by positivity) (by
    positivity)) (by positivity) (by positivity)) (by positivity)]
  rw [← exp_add, ← exp_add, ← exp_add, rpow_def_of_pos hn₀, exp_le_exp]
  linarith [summand_exponent_le hγ_pos hγ_le hC_one hc_pos hc_lt hn hn_gap hδ_lower hδ_upper
    hδ_upper_c hC_two hε hd]

end

end DenseSetsWithoutLargeSumsets
