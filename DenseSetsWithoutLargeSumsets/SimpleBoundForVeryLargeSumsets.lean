/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Tactic.Lemma
public import DenseSetsWithoutLargeSumsets.Probability.BinomialRandomSubset
public import DenseSetsWithoutLargeSumsets.SumsetEvents

/-!
# The union bound for sumsets of very large size

This file formalizes Section 4 of *Dense sets without large sumsets* (Dahia, Marciano, Souza). Let
`k = ⌈(3 + γ) * log n / log (1 / δ)⌉` and let `S` be a random subset of `[n]` that contains each
element independently with probability `δ`. The probability that `S` contains a sumset `A + B` with
`A, B ⊆ [n]`, `|A| = |B| = k` and `|A + B| ≥ (k + 1) * k / 2` is at most `k ^ 2 / n ^ (γ * k / 3)`.

The proof is a union bound over the pairs `(A, B)`, grouped by `m = |A + B|`. A fixed sumset of size
`m` is contained in `S` with probability at most `δ ^ m`. The pairs with `|A + B| ≤ m` are counted
with the Ruzsa covering lemma: there is `F ⊆ A` with `|F| ≤ m / k` and `A ⊆ F + B - B`, so the pair
is determined by `B`, by `F` and by a `k`-subset of `F + B - B`, a set of size at most `k ^ 3`.

## Main definitions

* `veryLargeSumsetEvent n k S`: the set `S` contains a sumset `A + B` with `A, B ⊆ [n]`,
  `|A| = |B| = k` and `|A + B| ≥ (k + 1) * k / 2`.
* `veryLargeSumsetStrictThreshold γ c`: the probability bound holds for `n` larger than this.

## Main statements

* `measureReal_veryLargeSumsetEvent_le`: the probability bound above, for
  `n ^ (-1 / 2) < δ ≤ 1 - c`.
* `eventually_forall_setBernoulli_real_veryLargeSumsetEvent_le`: Lemma 4.1 of the paper, for all
  large `n`, with the random set distributed as `setBernoulli (Set.Icc 1 n) δ`.
-/

public section

namespace DenseSetsWithoutLargeSumsets

open Finset MeasureTheory Real
open scoped Pointwise

noncomputable section

/-- The interval `[n]` as a set of integers. -/
private def integerInterval (n : ℕ) : Finset ℤ :=
  natCastImage (interval n)

private lemma card_integerInterval (n : ℕ) : #(integerInterval n) = n := by
  simp [integerInterval, card_natCastImage, interval]

private lemma natCastImage_injective : Function.Injective natCastImage :=
  image_injective Int.ofNat_injective

/-- The image in `ℤ` of a pair of finite sets of natural numbers. -/
private def castPair : Finset ℕ × Finset ℕ → Finset ℤ × Finset ℤ :=
  Prod.map natCastImage natCastImage

private lemma castPair_injective : Function.Injective castPair :=
  natCastImage_injective.prodMap natCastImage_injective

/-- The Ruzsa covering lemma for sets of integers, with a bound in `ℕ`: if `|A + B| ≤ m`, then there
is `F ⊆ A` with `|F| ≤ m / |B|` and `A ⊆ F + (B - B)`. -/
private lemma exists_subset_card_le_div_subset_add_sub {A B : Finset ℤ} {m : ℕ} (hB : B.Nonempty)
    (hAB : #(A + B) ≤ m) :
    ∃ F ⊆ A, #F ≤ m / #B ∧ A ⊆ F + (B - B) := by
  have hB₀ : (0 : ℝ) < #B := mod_cast hB.card_pos
  obtain ⟨F, hFA, hF, hcover⟩ := ruzsa_covering_add (K := m / #B) hB
    ((Nat.cast_le.2 hAB).trans (div_mul_cancel₀ _ hB₀.ne').ge)
  refine ⟨F, hFA, (Nat.le_div_iff_mul_le hB.card_pos).2 ?_, hcover⟩
  exact_mod_cast (le_div_iff₀ hB₀).1 hF

/-- If `|F| ≤ k` and `|B| = k`, then `|F + B - B| ≤ k ^ 3`. -/
private lemma card_add_sub_le_pow_three {F B : Finset ℤ} {k : ℕ} (hF : #F ≤ k) (hB : #B = k) :
    #(F + B - B) ≤ k ^ 3 := by
  subst hB
  grw [card_sub_le, Nat.mul_le_mul_right _ card_add_le]
  rw [pow_three']
  gcongr

/-- Every pair `(A, B)` of `k`-subsets of `[n]` with `|A + B| ≤ m` is given by a `k`-set `B`, a set
`F` with `|F| ≤ m / k` and a `k`-subset `A` of `F + B - B`. -/
private lemma setOf_card_add_le_subset_setOf_exists_covering (n k m : ℕ) :
    {(A, B) : Finset ℤ × Finset ℤ |
      A ⊆ integerInterval n ∧ B ⊆ integerInterval n ∧ #A = k ∧ #B = k ∧ #(A + B) ≤ m} ⊆
    {(A, B) : Finset ℤ × Finset ℤ |
      ∃ F : Finset ℤ, F ⊆ integerInterval n ∧ #F ≤ m / k ∧
        B ∈ (integerInterval n).powersetCard k ∧ A ∈ (F + B - B).powersetCard k} := by
  rintro ⟨A, B⟩ ⟨hA, hB, hAk, rfl, hAB⟩
  obtain hB₀ | hB₀ := B.eq_empty_or_nonempty
  · exact ⟨∅, by simp_all⟩
  · obtain ⟨F, hFA, hF, hcover⟩ := exists_subset_card_le_div_subset_add_sub hB₀ hAB
    exact ⟨F, hFA.trans hA, hF, mem_powersetCard.2 ⟨hB, rfl⟩,
      mem_powersetCard.2 ⟨by rwa [add_sub_assoc], hAk⟩⟩

/-- The pairs `(A, B)` such that `B` is a `k`-subset of `[n]` and `A` is a `k`-subset of `F + B - B`
for some `r`-subset `F` of `[n]`. -/
private def coverFinset (n k r : ℕ) : Finset (Finset ℤ × Finset ℤ) :=
  ((integerInterval n).powersetCard k).biUnion fun B ↦
    ((integerInterval n).powersetCard r).biUnion fun F ↦
      ((F + B - B).powersetCard k).image fun A ↦ (A, B)

private lemma coverFinset_card_le (n : ℕ) {k r : ℕ} (hrk : r ≤ k) :
    #(coverFinset n k r) ≤ n.choose k * n.choose r * (k ^ 3).choose k := by
  rw [coverFinset, mul_assoc]
  grw [card_biUnion_le, sum_le_card_nsmul _ _ (n.choose r * (k ^ 3).choose k) ?_]
  · simp [card_integerInterval]
  intro B hB
  grw [card_biUnion_le, sum_le_card_nsmul _ _ ((k ^ 3).choose k) ?_]
  · simp [card_integerInterval]
  intro F hF
  obtain ⟨-, hB⟩ := mem_powersetCard.1 hB
  obtain ⟨-, hF⟩ := mem_powersetCard.1 hF
  grw [card_image_le, card_powersetCard]
  exact Nat.choose_le_choose k (card_add_sub_le_pow_three (hF.trans_le hrk) hB)

/-- The pairs `(A, B)` of `k`-subsets of `[n]` with `|A + B| ≤ m`. -/
private abbrev smallSumsetPairs (n k m : ℕ) : Set (Finset ℕ × Finset ℕ) :=
  {(A, B) : Finset ℕ × Finset ℕ | A ⊆ interval n ∧ B ⊆ interval n ∧ #A = k ∧ #B = k ∧ #(A + B) ≤ m}

private lemma castPair_mem_coverFinset {n k m : ℕ} (hrn : m / k ≤ n) {p : Finset ℕ × Finset ℕ}
    (hp : p ∈ smallSumsetPairs n k m) :
    castPair p ∈ coverFinset n k (m / k) := by
  obtain ⟨hA, hB, hAk, hBk, hAB⟩ := hp
  obtain ⟨F₀, hF₀I, hF₀, hBmem, hAmem⟩ :=
    @setOf_card_add_le_subset_setOf_exists_covering n k m (castPair p)
      ⟨image_subset_image hA, image_subset_image hB, (card_natCastImage _).trans hAk,
        (card_natCastImage _).trans hBk, (card_natCastImage_add_natCastImage _ _).trans_le hAB⟩
  obtain ⟨F, hF₀F, hFI, hF⟩ := exists_subsuperset_card_eq hF₀I hF₀ (by rwa [card_integerInterval])
  obtain ⟨hAsub, hAcard⟩ := mem_powersetCard.1 hAmem
  simp only [coverFinset, mem_biUnion, mem_image, mem_powersetCard]
  exact ⟨_, mem_powersetCard.1 hBmem, F, ⟨hFI, hF⟩, _, ⟨hAsub.trans (by gcongr), hAcard⟩, rfl⟩

private lemma smallSumsetPairs_subset (n k m : ℕ) :
    smallSumsetPairs n k m ⊆ ↑((interval n).powersetCard k ×ˢ (interval n).powersetCard k) := by
  rintro ⟨A, B⟩ ⟨hA, hB, hAk, hBk, -⟩
  simp [*]

private lemma ncard_smallSumsetPairs_le (n k m : ℕ) :
    (smallSumsetPairs n k m).ncard ≤ n.choose k * n.choose k := by
  grw [Set.ncard_le_ncard (smallSumsetPairs_subset n k m) (finite_toSet _)]
  simp [interval]

private lemma ncard_smallSumsetPairs_le_of_le_div {n k m : ℕ} (hkm : k ≤ m / k) :
    (smallSumsetPairs n k m).ncard ≤ n ^ (k + m / k) * (k ^ 3).choose k := by
  grw [ncard_smallSumsetPairs_le n k m]
  refine le_mul_of_le_of_one_le ?_ (Nat.choose_pos (Nat.le_self_pow three_ne_zero k))
  obtain rfl | hn := n.eq_zero_or_pos
  · obtain rfl | hk := k.eq_zero_or_pos
    · simp
    · simp [Nat.choose_eq_zero_of_lt hk]
  · rw [pow_add]
    gcongr
    · exact Nat.choose_le_pow n k
    · exact (Nat.choose_le_pow n k).trans (Nat.pow_le_pow_right hn hkm)

/-- There are at most `n ^ (k + m / k) * (k ^ 3).choose k` pairs `(A, B)` of `k`-subsets of `[n]`
with `|A + B| ≤ m`. -/
private lemma ncard_smallSumsetPairs_le_pow (n k m : ℕ) :
    (smallSumsetPairs n k m).ncard ≤
      n ^ (k + m / k) * (k ^ 3).choose k := by
  obtain hnk | hkn := lt_or_ge n k
  · exact (ncard_smallSumsetPairs_le n k m).trans (by simp [Nat.choose_eq_zero_of_lt hnk])
  obtain hkm | hmk := le_total k (m / k)
  · exact ncard_smallSumsetPairs_le_of_le_div hkm
  rw [← Set.ncard_image_of_injective _ castPair_injective, pow_add]
  grw [Set.ncard_le_ncard (t := ↑(coverFinset n k (m / k))) ?_ (finite_toSet _)]
  · rw [Set.ncard_coe_finset]
    grw [coverFinset_card_le n hmk]
    gcongr <;> exact Nat.choose_le_pow _ _
  · rintro _ ⟨p, hp, rfl⟩
    exact castPair_mem_coverFinset (hmk.trans hkn) hp

/-- The inequality `∑ m, n ^ (k + m / k) * (k ^ 3).choose k * δ ^ m ≤ k ^ 2 / n ^ (γ * k / 3)` for
`k = pairCardThreshold (3 + γ) n δ`, where `m` ranges over `(k + 1) * k / 2 ≤ m ≤ k * k`. The left
side is the union bound for `veryLargeSumsetEvent n k`. -/
private def veryLargeSumsetAnalyticBound (γ : ℝ) (n : ℕ) (δ : unitInterval) : Prop :=
  ∑ m ∈ Icc ((pairCardThreshold (3 + γ) n δ + 1) * pairCardThreshold (3 + γ) n δ / 2)
      (pairCardThreshold (3 + γ) n δ * pairCardThreshold (3 + γ) n δ),
      (n ^ (pairCardThreshold (3 + γ) n δ + m / pairCardThreshold (3 + γ) n δ) *
        (pairCardThreshold (3 + γ) n δ ^ 3).choose (pairCardThreshold (3 + γ) n δ) : ℝ) *
        (δ : ℝ) ^ m
    ≤ (pairCardThreshold (3 + γ) n δ : ℝ) ^ 2 /
      (n : ℝ) ^ (γ * (pairCardThreshold (3 + γ) n δ : ℝ) / 3)

/-- The number `⌈(18 * q / γ) ^ (36 / γ)⌉` with `q = densityCoefficient (3 + γ) c`. If `n` is at
least this number, then `18 * log (q * log n) ≤ γ * log n`. -/
@[expose] def veryLargeSumsetThreshold (γ c : ℝ) : ℕ :=
  ⌈(18 * densityCoefficient (3 + γ) c / γ) ^ ((36 : ℝ) / γ)⌉₊

/-- One less than `veryLargeSumsetThreshold γ c`, so that `veryLargeSumsetStrictThreshold γ c < n`
implies `veryLargeSumsetThreshold γ c ≤ n`. -/
@[expose] def veryLargeSumsetStrictThreshold (γ c : ℝ) : ℕ :=
  veryLargeSumsetThreshold γ c - 1

private lemma veryLargeSumsetThreshold_le {γ c : ℝ} {n : ℕ}
    (hn : veryLargeSumsetStrictThreshold γ c < n) : veryLargeSumsetThreshold γ c ≤ n := by
  grind [veryLargeSumsetStrictThreshold]

private lemma one_lt_mul_densityCoefficient_div {γ c : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (hc_pos : 0 < c) (hc_lt : c < 1) : 1 < 18 * densityCoefficient (3 + γ) c / γ := by
  rw [one_lt_div hγ_pos]
  linarith [densityCoefficient_gt_one (add_pos three_pos hγ_pos) hc_pos hc_lt]

private lemma two_le_of_veryLargeSumsetStrictThreshold_lt {γ c : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (hc_pos : 0 < c) (hc_lt : c < 1) {n : ℕ} (hn : veryLargeSumsetStrictThreshold γ c < n) :
    2 ≤ n := by
  grw [← veryLargeSumsetThreshold_le hn]
  refine Nat.succ_le_of_lt (Nat.lt_ceil.2 ?_)
  rw [Nat.cast_one]
  exact one_lt_rpow (one_lt_mul_densityCoefficient_div hγ_pos hγ_le hc_pos hc_lt) (by positivity)

private lemma mul_log_le_log_of_veryLargeSumsetStrictThreshold_lt {γ c : ℝ} (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ 1) (hc_pos : 0 < c) (hc_lt : c < 1) {n : ℕ}
    (hn : veryLargeSumsetStrictThreshold γ c < n) :
    36 / γ * log (18 * densityCoefficient (3 + γ) c / γ) ≤ log n := by
  have hb₀ := zero_lt_one.trans (one_lt_mul_densityCoefficient_div hγ_pos hγ_le hc_pos hc_lt)
  rw [← log_rpow hb₀]
  exact log_le_log (rpow_pos_of_pos hb₀ _)
    ((Nat.le_ceil _).trans (mod_cast veryLargeSumsetThreshold_le hn))

private lemma eighteen_mul_log_mul_le {b γ L : ℝ} (hb : 1 < b) (hγ : 0 < γ)
    (h : 36 / γ * log b ≤ L) : 18 * log (b * (γ * L / 18)) ≤ γ * L := by
  have hL : 0 < L := (mul_pos (by positivity) (log_pos hb)).trans_le h
  have hy : 0 < γ * L / 18 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hγ] at h
  rw [log_mul (by positivity) hy.ne']
  linarith [log_le_half_self hy]

private lemma log_densityCoefficient_mul_log_le {γ c : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (hc_pos : 0 < c) (hc_lt : c < 1) {n : ℕ} (hn : veryLargeSumsetStrictThreshold γ c < n) :
    18 * log (densityCoefficient (3 + γ) c * log n) ≤ γ * log n := by
  have h : densityCoefficient (3 + γ) c * log n =
      18 * densityCoefficient (3 + γ) c / γ * (γ * log n / 18) := by
    field_simp
  rw [h]
  exact eighteen_mul_log_mul_le
    (one_lt_mul_densityCoefficient_div hγ_pos hγ_le hc_pos hc_lt) hγ_pos
    (mul_log_le_log_of_veryLargeSumsetStrictThreshold_lt hγ_pos hγ_le hc_pos hc_lt hn)

private lemma pairCardThreshold_pos {n : ℕ} {τ : ℝ} {δ : unitInterval} (hτ : 0 < τ)
    (hδ : 0 < (δ : ℝ)) (hδ_lt : (δ : ℝ) < 1) (hn : 1 < n) :
    0 < pairCardThreshold τ n δ := by
  rw [pairCardThreshold, Nat.ceil_pos]
  exact div_pos (mul_pos hτ (log_pos (mod_cast hn))) (log_pos (one_lt_one_div hδ hδ_lt))

private lemma log_pairCardThreshold_le {γ c : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (hc_pos : 0 < c)
    {n : ℕ} (hn : veryLargeSumsetStrictThreshold γ c < n) {δ : unitInterval} (hδ_pos : 0 < (δ : ℝ))
    (hδ_upper : δ ≤ 1 - c) (hk : 0 < pairCardThreshold (3 + γ) n δ) :
    18 * log (pairCardThreshold (3 + γ) n δ) ≤ γ * log n := by
  have hc_lt : c < 1 := by linarith
  grw [← log_densityCoefficient_mul_log_le hγ_pos hγ_le hc_pos hc_lt hn]
  gcongr
  exact pairCardThreshold_le_densityCoefficient_mul_log (by linarith) hc_pos
    (two_le_of_veryLargeSumsetStrictThreshold_lt hγ_pos hγ_le hc_pos hc_lt hn) hδ_pos hδ_upper

/-- The pairs `(A, B)` of `k`-subsets of `[n]` with `|A + B| = m`. -/
private def veryLargeSumsetPairSlice (n k m : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  ((interval n).powersetCard k ×ˢ (interval n).powersetCard k).filter fun (A, B) ↦
    #(A + B) = m

private lemma mem_veryLargeSumsetPairSlice {n k m : ℕ} {A B : Finset ℕ} :
    (A, B) ∈ veryLargeSumsetPairSlice n k m ↔
      A ⊆ interval n ∧ B ⊆ interval n ∧ #A = k ∧ #B = k ∧ #(A + B) = m := by
  simp only [veryLargeSumsetPairSlice, mem_filter, mem_product, mem_powersetCard]
  tauto

/-- There are at most `n ^ (k + m / k) * (k ^ 3).choose k` pairs `(A, B)` of `k`-subsets of `[n]`
with `|A + B| = m`. -/
private lemma card_veryLargeSumsetPairSlice_le (n k m : ℕ) :
    #(veryLargeSumsetPairSlice n k m) ≤ n ^ (k + m / k) * (k ^ 3).choose k := by
  rw [← Set.ncard_coe_finset]
  grw [Set.ncard_le_ncard ?_ ((finite_toSet _).subset (smallSumsetPairs_subset n k m))]
  · exact ncard_smallSumsetPairs_le_pow n k m
  · rintro ⟨A, B⟩ hp
    obtain ⟨hA, hB, hAk, hBk, hAB⟩ := mem_veryLargeSumsetPairSlice.1 (mem_coe.1 hp)
    exact ⟨hA, hB, hAk, hBk, hAB.le⟩

/-- The set `S` contains a sumset `A + B` with `A, B ⊆ [n]`, `|A| = |B| = k` and
`|A + B| ≥ (k + 1) * k / 2`. -/
@[expose] def veryLargeSumsetEvent (n k : ℕ) (S : Finset ℕ) : Prop :=
  ∃ A B : Finset ℕ,
    A ⊆ interval n ∧ B ⊆ interval n ∧ #A = k ∧ #B = k ∧
      (k + 1) * k / 2 ≤ #(A + B) ∧ A + B ⊆ S

/-- The union bound for `veryLargeSumsetEvent`, over the pairs `(A, B)` grouped by `m = |A + B|`.
Here `prob m` bounds the probability that a fixed sumset of size `m` is contained in the random
set. -/
private lemma measureReal_veryLargeSumsetEvent_le_sum {n k : ℕ} {δ : unitInterval} (prob : ℕ → ℝ)
    (hprob_nonneg : ∀ m, 0 ≤ prob m)
    (hpair : ∀ (m) (A B : Finset ℕ), (A, B) ∈ veryLargeSumsetPairSlice n k m →
      (binomialFinsetSubset (Set.Icc 1 n) δ).real {S : Finset ℕ | A + B ⊆ S} ≤ prob m) :
    (binomialFinsetSubset (Set.Icc 1 n) δ).real {S : Finset ℕ | veryLargeSumsetEvent n k S} ≤
      ∑ m ∈ Icc ((k + 1) * k / 2) (k * k),
        (n ^ (k + m / k) * (k ^ 3).choose k) * prob m := by
  have hsub : {S : Finset ℕ | veryLargeSumsetEvent n k S} ⊆
      ⋃ m ∈ Icc ((k + 1) * k / 2) (k * k),
        ⋃ p ∈ veryLargeSumsetPairSlice n k m, {S : Finset ℕ | (fun (A, B) ↦ A + B ⊆ S) p} := by
    rintro S ⟨A, B, hA, hB, hAk, hBk, hlarge, hS⟩
    refine Set.mem_iUnion₂.2 ⟨#(A + B), mem_Icc.2 ⟨hlarge, ?_⟩, Set.mem_iUnion₂.2 ⟨(A, B), ?_, hS⟩⟩
    · exact card_add_le.trans_eq (by simp [hAk, hBk])
    · exact mem_veryLargeSumsetPairSlice.2 ⟨hA, hB, hAk, hBk, rfl⟩
  grw [measureReal_mono hsub (measure_ne_top _ _), measureReal_biUnion_finset_le _ _]
  gcongr with m
  grw [measureReal_biUnion_finset_le _ _, sum_le_card_nsmul _ _ _ fun (A, B) ↦ hpair m A B]
  rw [nsmul_eq_mul]
  gcongr
  · exact hprob_nonneg m
  · exact_mod_cast card_veryLargeSumsetPairSlice_le n k m

/-- For fixed `A` and `B`, the probability that the random subset of `[n]` of density `δ` contains
`A + B` is at most `δ ^ |A + B|`. -/
private lemma measureReal_add_subset_le (n : ℕ) (δ : unitInterval) (A B : Finset ℕ) :
    (binomialFinsetSubset (Set.Icc 1 n) δ).real {S : Finset ℕ | A + B ⊆ S} ≤
      δ ^ #(A + B) :=
  binomialFinsetSubset_real_superset_nat δ (Set.finite_Icc 1 n)

/-- If `k = pairCardThreshold τ n δ` is positive, then `δ ^ m ≤ n ^ (-τ * m / k)`. -/
lemma unitInterval_pow_le_exp_div_mul_log {n : ℕ} (m : ℕ) {τ : ℝ} {δ : unitInterval} (hδ : 0 < δ)
    (hδ_lt : δ < 1) (hn : 1 < n) (hkpos : 0 < pairCardThreshold τ n δ) :
    δ ^ m ≤ (n : ℝ) ^ (-τ * m / pairCardThreshold τ n δ) := by
  have hδ₀ : (0 : ℝ) < δ := hδ
  have hk : (0 : ℝ) < pairCardThreshold τ n δ := mod_cast hkpos
  have hceil : τ * log n / log (1 / δ) ≤ pairCardThreshold τ n δ := Nat.le_ceil _
  rw [div_le_iff₀ (log_pos (one_lt_one_div hδ₀ hδ_lt)), one_div, log_inv] at hceil
  rw [← rpow_natCast, rpow_def_of_pos hδ₀, rpow_def_of_pos (by positivity), exp_le_exp,
    ← mul_div_assoc, le_div_iff₀ hk]
  linarith [mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg m)]

private lemma le_two_mul_div {k m : ℕ} (hk : 0 < k) (hm : (k + 1) * k / 2 ≤ m) :
    k ≤ 2 * (m / k) := by
  by_contra! h
  have h₁ : (m / k + 1) * k ≤ (k + 1) * k / 2 := by
    rw [Nat.le_div_iff_mul_le two_pos]
    nlinarith
  exact ((Nat.div_lt_iff_lt_mul hk).1 (Nat.lt_succ_self _)).not_ge (h₁.trans hm)

private lemma choose_cube_le_rpow {γ : ℝ} {n k : ℕ} (hn : (0 : ℝ) < n) (hk : 0 < k)
    (hlogk : 18 * log k ≤ γ * log n) :
    ((k ^ 3).choose k) ≤ (n : ℝ) ^ (γ * k / 6) := by
  have hk₀ : (0 : ℝ) < k := mod_cast hk
  grw [Nat.cast_le.2 (Nat.choose_le_pow (k ^ 3) k)]
  rw [← pow_mul, Nat.cast_pow, ← rpow_natCast, rpow_def_of_pos hk₀, rpow_def_of_pos hn, exp_le_exp,
    Nat.cast_mul, Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_right hlogk hk₀.le]

private lemma cast_add_div_add_le {γ : ℝ} (hγ : 0 < γ) {k m : ℕ} (hk : 0 < k)
    (hm : (k + 1) * k / 2 ≤ m) :
    ((k + m / k : ℕ) : ℝ) + -(3 + γ) * m / k ≤ -γ * k / 2 := by
  have hk₀ : (0 : ℝ) < k := mod_cast hk
  have h₁ : (k : ℝ) ≤ 2 * (m / k : ℕ) := mod_cast le_two_mul_div hk hm
  have h₂ : ((m / k : ℕ) : ℝ) * k ≤ m := mod_cast Nat.div_mul_le_self m k
  have h₃ : -(3 + γ) * m / k ≤ -(3 + γ) * (m / k : ℕ) := by
    rw [div_le_iff₀ hk₀]
    nlinarith
  push_cast
  nlinarith

/-- The summand of `veryLargeSumsetAnalyticBound` is at most `n ^ (-γ * k / 3)`. -/
private lemma rpow_mul_choose_mul_pow_le {γ δ : ℝ} (hγ : 0 < γ) {n k m : ℕ} (hn : 1 < n)
    (hk : 0 < k) (hm : (k + 1) * k / 2 ≤ m) (hlogk : 18 * log k ≤ γ * log n) (hδ₀ : 0 ≤ δ)
    (hδ : δ ^ m ≤ n ^ (-(3 + γ) * m / k)) :
    n ^ (k + m / k) * (k ^ 3).choose k * δ ^ m ≤ n ^ (-γ * k / 3) := by
  have hn₀ : (0 : ℝ) < n := by positivity
  grw [mul_le_mul (mul_le_mul_of_nonneg_left (choose_cube_le_rpow hn₀ hk hlogk) (by positivity)) hδ
    (by positivity) (by positivity)]
  rw [← rpow_natCast, ← rpow_add hn₀, ← rpow_add hn₀]
  exact rpow_le_rpow_of_exponent_le (mod_cast hn.le) (by linarith [cast_add_div_add_le hγ hk hm])

private lemma card_Icc_le_sq {k : ℕ} (hk : 0 < k) : #(Icc ((k + 1) * k / 2) (k * k)) ≤ k ^ 2 := by
  rw [Nat.card_Icc, sq]
  grind [(Nat.div_pos (by nlinarith) two_pos : 0 < (k + 1) * k / 2)]

private lemma sum_choose_mul_pow_le_sq_div {γ : ℝ} {n k : ℕ} {δ : unitInterval} (hγ_pos : 0 < γ)
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hlogk : 18 * log k ≤ γ * log n)
    (hpow : ∀ m : ℕ, (δ : ℝ) ^ m ≤ (n : ℝ) ^ (-(3 + γ) * m / k)) :
    ∑ m ∈ Icc ((k + 1) * k / 2) (k * k), (n ^ (k + m / k) * (k ^ 3).choose k : ℝ) * δ ^ m ≤
      k ^ 2 / n ^ (γ * k / 3) := by
  grw [sum_le_card_nsmul _ _ ((n : ℝ) ^ (-γ * k / 3)) ?_]
  · rw [nsmul_eq_mul, neg_mul, neg_div, rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv]
    gcongr
    exact_mod_cast card_Icc_le_sq hk
  · intro m hm
    obtain ⟨hm, -⟩ := mem_Icc.1 hm
    exact rpow_mul_choose_mul_pow_le hγ_pos hn hk hm hlogk (unitInterval.nonneg δ) (hpow m)

private lemma veryLargeSumsetAnalyticBound_of_lt {γ c : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (hc_pos : 0 < c) {n : ℕ} (hn : veryLargeSumsetStrictThreshold γ c < n) {δ : unitInterval}
    (hδ_lower : n ^ (-(1 / 2 : ℝ)) < (δ : ℝ)) (hδ_upper : δ ≤ 1 - c) :
    veryLargeSumsetAnalyticBound γ n δ := by
  have hδ₀ : (0 : ℝ) < δ := (rpow_nonneg (Nat.cast_nonneg n) _).trans_lt hδ_lower
  have hδ₁ : (δ : ℝ) < 1 := by linarith
  have hn₂ := two_le_of_veryLargeSumsetStrictThreshold_lt hγ_pos hγ_le hc_pos (by linarith) hn
  have hk := pairCardThreshold_pos (τ := 3 + γ) (by linarith) hδ₀ hδ₁ hn₂
  exact sum_choose_mul_pow_le_sq_div hγ_pos hn₂ hk
    (log_pairCardThreshold_le hγ_pos hγ_le hc_pos hn hδ₀ hδ_upper hk)
    fun m ↦ unitInterval_pow_le_exp_div_mul_log (τ := 3 + γ) m hδ₀ hδ₁ hn₂ hk

/-- The probability of `veryLargeSumsetEvent` is at most `k ^ 2 / n ^ (γ * k / 3)` when the union
bound `veryLargeSumsetAnalyticBound` holds. -/
private lemma measureReal_veryLargeSumsetEvent_le_of_analyticBound {γ : ℝ} {n : ℕ}
    {δ : unitInterval} (hanalytic : veryLargeSumsetAnalyticBound γ n δ) :
    (binomialFinsetSubset (Set.Icc 1 n) δ).real
      {S : Finset ℕ | veryLargeSumsetEvent n (pairCardThreshold (3 + γ) n δ) S} ≤
      (pairCardThreshold (3 + γ) n δ) ^ 2 /
        n ^ (γ * (pairCardThreshold (3 + γ) n δ) / 3) := by
  grw [measureReal_veryLargeSumsetEvent_le_sum (fun m ↦ (δ : ℝ) ^ m)
    (fun m ↦ pow_nonneg (unitInterval.nonneg δ) m) ?_]
  · exact hanalytic
  · intro m A B hp
    obtain ⟨-, -, -, -, rfl⟩ := mem_veryLargeSumsetPairSlice.1 hp
    exact measureReal_add_subset_le n δ A B

/-- Let `k = ⌈(3 + γ) * log n / log (1 / δ)⌉` and `n ^ (-1 / 2) < δ ≤ 1 - c`. If `n` is large, then
the random subset of `[n]` of density `δ` contains a sumset `A + B` with `A, B ⊆ [n]`,
`|A| = |B| = k` and `|A + B| ≥ (k + 1) * k / 2` with probability at most
`k ^ 2 / n ^ (γ * k / 3)`. -/
lemma measureReal_veryLargeSumsetEvent_le {γ c : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (hc_pos : 0 < c) {n : ℕ} (hn : veryLargeSumsetStrictThreshold γ c < n) {δ : unitInterval}
    (hδ_lower : n ^ (-(1 / 2 : ℝ)) < (δ : ℝ)) (hδ_upper : δ ≤ 1 - c) :
    (binomialFinsetSubset (Set.Icc 1 n) δ).real
      {S : Finset ℕ | veryLargeSumsetEvent n (pairCardThreshold (3 + γ) n δ) S} ≤
      (pairCardThreshold (3 + γ) n δ) ^ 2 /
        n ^ (γ * (pairCardThreshold (3 + γ) n δ) / 3) :=
  measureReal_veryLargeSumsetEvent_le_of_analyticBound
    (veryLargeSumsetAnalyticBound_of_lt hγ_pos hγ_le hc_pos hn hδ_lower hδ_upper)

/-- **Lemma 4.1.** Let `0 < γ ≤ 1`, `c > 0` and `k = ⌈(3 + γ) * log n / log (1 / δ)⌉`. For all large
`n` and every `n ^ (-1 / 2) < δ ≤ 1 - c`, the `δ`-random subset of `[n]` contains a sumset `A + B`
with `A, B ⊆ [n]`, `|A| = |B| = k` and `|A + B| ≥ (k + 1) * k / 2` with probability at most
`k ^ 2 / n ^ (γ * k / 3)`. -/
lemma eventually_forall_setBernoulli_real_veryLargeSumsetEvent_le {γ c : ℝ} (hγ : 0 < γ)
    (hγ' : γ ≤ 1) (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ δ : unitInterval, (n : ℝ) ^ (-(1 / 2 : ℝ)) < δ →
      δ ≤ 1 - c →
        (ProbabilityTheory.setBernoulli (Set.Icc 1 n) δ).real
            ((↑) '' {S : Finset ℕ | veryLargeSumsetEvent n (pairCardThreshold (3 + γ) n δ) S}) ≤
          pairCardThreshold (3 + γ) n δ ^ 2 / n ^ (γ * pairCardThreshold (3 + γ) n δ / 3) := by
  filter_upwards [Filter.eventually_gt_atTop (veryLargeSumsetStrictThreshold γ c)]
    with n hn δ hδ hδ'
  rw [← binomialFinsetSubset_real_eq_image (Set.finite_Icc 1 n)]
  exact measureReal_veryLargeSumsetEvent_le hγ hγ' hc hn hδ hδ'

end

end DenseSetsWithoutLargeSumsets
