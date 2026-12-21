/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.EventSubset
import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.DimensionTerms
import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.LargeSubsetsGAP
import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.Thresholds
import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.WitnessPairProbability
import Mathlib.Tactic.Lemma
public import DenseSetsWithoutLargeSumsets.Probability.BinomialRandomSubset
public import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.Basic

/-!
# A random set contains no pair with a small sumset

Let `S` be a `δ`-random subset of `[n]` and let `k = pairCardThreshold (3 + γ) n δ`. This file
proves the result of Section 2 of *Dense sets without large sumsets* (Dahia, Marciano, Souza): the
probability that `S` contains `A + B` for some `A, B ⊆ [n]` of size `k` with `|A + B| ≤ C * k` is at
most `2 * k / n ^ (ε γ / 2)`.

The event is covered by the events `A' + B' ⊆ S`, where `(A', B')` ranges over the pairs of
`dimSmallWitnessPairs` for the proper progressions of `zmodModelGAPs`. The probability of each is at
most `δ ^ |A' + B'|`, and the sum of these bounds over the progressions of a given dimension is at
most `n ^ (-(ε γ / 2))`.

## Main definitions

* `smallSumsetMeasure n δ`: the distribution of a `δ`-random subset of `[n]`.

## Main statements

* `measureReal_pairSumsetIsSubset_le`: the probability is at most `2 * k / n ^ (ε γ / 2)`.
* `exists_forall_setBernoulli_real_pairSumsetIsSubset_le`: Lemma 2.1 of the paper, with the exponent
  `α` quantified and the random set distributed as `setBernoulli (Set.Icc 1 n) δ`.
-/

public section

namespace DenseSetsWithoutLargeSumsets

open Finset MeasureTheory
open scoped Finset Pointwise

noncomputable section

/-- The distribution of a `δ`-random subset of `[n]`. -/
abbrev smallSumsetMeasure (n : ℕ) (δ : unitInterval) :
    MeasureTheory.Measure (Finset ℕ) :=
  binomialFinsetSubset (Set.Icc 1 n) δ

/-- The probability that a `δ`-random subset of `[n]` contains `A + B` for some `A, B ⊆ [n]` of size
`k = pairCardThreshold (3 + γ) n δ` with `|A + B| ≤ C * k` is at most the sum of `δ ^ |A' + B'|`
over the progressions `P` of `zmodModelGAPs` and the pairs `(A', B')` of `dimSmallWitnessPairs` for
`P`. -/
private lemma measureReal_pairSumsetIsSubset_le_sum_pow {γ C c : ℝ} {n : ℕ} {δ : unitInterval}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (C_pos : 0 < C) (hc_pos : 0 < c) (hc_lt : c < 1)
    (hn : smallSumsetSizeThreshold C γ < n) (hn_gap : smallSumsetGapThreshold C γ c < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hδ_upper_c : δ ≤ 1 - c) :
    (smallSumsetMeasure n δ).real
        {S | pairSumsetIsSubset n (pairCardThreshold (3 + γ) n δ) 0
          (C * pairCardThreshold (3 + γ) n δ) S} ≤
      ∑ P ∈ zmodModelGAPs δ hn,
        ∑ ⟨A, B⟩ ∈ dimSmallWitnessPairs
            (zmodGAPPreimageContainer n (zmodModelEmbedding hn) P)
            P.dim (pairCardThreshold (3 + γ) n δ) C γ,
          (δ : ℝ) ^ #(A + B) := by
  grw [measureReal_mono (pairSumsetIsSubset_event_subset_zmodGAPPreimageDimSmallWitnessPairs hγ_pos
    hγ_le C_pos hc_pos hc_lt hn hn_gap hδ_lower hδ_upper hδ_upper_c) (measure_ne_top _ _)]
  grw [measureReal_biUnion_finset_le _ _]
  gcongr with P
  grw [measureReal_biUnion_finset_le _ _]
  apply sum_le_sum
  rintro ⟨A, B⟩ -
  exact measureReal_witnessPairSumsetIsSubset_le n A B

private lemma sum_sum_pow_le_two_mul_div {γ C c : ℝ} {n : ℕ} {δ : unitInterval} (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ 1) (C_pos : 0 < C) (hC_one : 1 ≤ C) (hc_pos : 0 < c) (hc_lt : c < 1)
    (hn : smallSumsetSizeThreshold C γ < n) (hn_gap : smallSumsetGapThreshold C γ c < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hδ_upper_c : δ ≤ 1 - c) :
    ∑ P ∈ zmodModelGAPs δ hn,
        ∑ ⟨A, B⟩ ∈ dimSmallWitnessPairs
            (zmodGAPPreimageContainer n (zmodModelEmbedding hn) P)
            P.dim (pairCardThreshold (3 + γ) n δ) C γ,
          (δ : ℝ) ^ #(A + B) ≤
      2 * (pairCardThreshold (3 + γ) n δ) / (n : ℝ) ^ (ε γ / 2) := by
  have hC_two : 0 < 2 * C := by positivity
  grw [sum_sum_pow_dimSmallWitnessPairs_le_sum_dim (zmodModelQ_prime hn).pos
    (zmodModelEmbedding_iso hn).bijOn.injOn
    (unitInterval_pos_of_density_lower hn hδ_lower) hδ_upper]
  grw [sum_le_card_nsmul _ _ ((n : ℝ) ^ (-(ε γ / 2))) ?_]
  · rw [Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul,
      Real.rpow_neg (cast_pos_of_smallSumsetSizeThreshold_lt hn).le, ← div_eq_mul_inv]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) (pairCardThreshold (3 + γ) n δ)]
  · intro d hd
    exact mod_cast card_properGAPsZModOfDim_mul_mul_exp_le hγ_pos hγ_le hC_one hc_pos hc_lt hn
      hn_gap
      hδ_lower hδ_upper hδ_upper_c hC_two (ε_pos hγ_pos) hd

/-- Let `S` be a `δ`-random subset of `[n]` and let `k = pairCardThreshold (3 + γ) n δ`. If
`n > smallSumsetGapThreshold C γ c` and `n ^ (-smallSumsetDensityExponent C γ) < δ ≤ 1 - c`, then
the probability that `S` contains `A + B` for some `A, B ⊆ [n]` of size `k` with `|A + B| ≤ C * k`
is at most `2 * k / n ^ (ε γ / 2)`. -/
lemma measureReal_pairSumsetIsSubset_le {γ C c : ℝ} {n : ℕ} {δ : unitInterval} (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ 1) (C_pos : 0 < C) (hc_pos : 0 < c) (hn_gap : smallSumsetGapThreshold C γ c < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : δ ≤ 1 - c) :
    (smallSumsetMeasure n δ).real
        {S | pairSumsetIsSubset n (pairCardThreshold (3 + γ) n δ) 0
          (C * pairCardThreshold (3 + γ) n δ) S} ≤
      2 * (pairCardThreshold (3 + γ) n δ) / n ^ (ε γ / 2) := by
  have hn := (smallSumsetSizeThreshold_le_smallSumsetGapThreshold C γ c).trans_lt hn_gap
  have hc_lt : c < 1 := by linarith [unitInterval_pos_of_density_lower hn hδ_lower]
  have hδ_lt : (δ : ℝ) < 1 := by linarith
  obtain hC | hC := le_or_gt 1 C
  · exact (measureReal_pairSumsetIsSubset_le_sum_pow hγ_pos hγ_le C_pos hc_pos hc_lt hn
      hn_gap hδ_lower hδ_lt hδ_upper).trans (sum_sum_pow_le_two_mul_div hγ_pos hγ_le C_pos hC
      hc_pos hc_lt hn hn_gap hδ_lower hδ_lt hδ_upper)
  · grw [measureReal_mono (s₂ := ∅) ?_ (measure_ne_top _ _)]
    · rw [measureReal_empty]
      positivity
    · rintro S ⟨A, B, -, -, hAcard, hBcard, -, hAB, -⟩
      exact hC.not_ge (one_le_of_card_add_le_mul_pairCardThreshold hγ_pos hn hδ_lower
        hδ_lt hAcard hBcard hAB)

/-- **Lemma 2.1.** Let `0 < γ ≤ 1`, `C > 1` and `c > 0`. There is `α > 0` such that, for all large
`n`, every `n ^ (-α) < δ ≤ 1 - c` and `k = ⌈(3 + γ) * log n / log (1 / δ)⌉`, the `δ`-random subset
of `[n]` contains a sumset `A + B` with `A, B ⊆ [n]`, `|A| = |B| = k` and `|A + B| ≤ C * k` with
probability at most `2 * k / n ^ (γ / (8 * (γ + 2)))`. -/
lemma exists_forall_setBernoulli_real_pairSumsetIsSubset_le {γ C c : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hC : 1 < C) (hc : 0 < c) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ δ : unitInterval, (n : ℝ) ^ (-α) < δ →
      δ ≤ 1 - c →
        (ProbabilityTheory.setBernoulli (Set.Icc 1 n) δ).real
            ((↑) '' {S : Finset ℕ | pairSumsetIsSubset n (pairCardThreshold (3 + γ) n δ) 0
              (C * pairCardThreshold (3 + γ) n δ) S}) ≤
          2 * pairCardThreshold (3 + γ) n δ / n ^ (γ / (8 * (γ + 2))) := by
  refine ⟨smallSumsetDensityExponent C γ, smallSumsetDensityExponent_pos_of_one_le hγ hC.le, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop ⌈smallSumsetGapThreshold C γ c⌉₊] with n hn δ hδ hδ'
  rw [← binomialFinsetSubset_real_eq_image (Set.finite_Icc 1 n), ← ε_div_two]
  exact measureReal_pairSumsetIsSubset_le hγ hγ' (by linarith) hc (Nat.lt_of_ceil_lt hn) hδ hδ'

end

end DenseSetsWithoutLargeSumsets
