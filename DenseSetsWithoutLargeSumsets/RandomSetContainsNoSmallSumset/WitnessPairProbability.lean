/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.WitnessPairs
import Aesop.Main
import Mathlib.Tactic.Lemma
public import DenseSetsWithoutLargeSumsets.Probability.BinomialRandomSubset

/-!
# The probability that a random set contains a given sumset

Let `S` be a `δ`-random subset of `[n]`. For a pair `(A', B')` of sets of integers, the probability
that `A' + B' ⊆ S` is at most `δ ^ |A' + B'|`. We sum this bound over the pairs in
`dimSmallWitnessPairs` and over the proper progressions of each dimension. This is the union bound
of Section 2 of *Dense sets without large sumsets* (Dahia, Marciano, Souza).

## Main statements

* `measureReal_witnessPairSumsetIsSubset_le`: the probability that `A' + B' ⊆ S` is at most
  `δ ^ |A' + B'|`.
* `sum_sum_pow_dimSmallWitnessPairs_le_sum_dim`: the sum of `δ ^ |A' + B'|` over the proper
  progressions `P` of dimension `1 ≤ d ≤ k` with at most `s` points and over the pairs `(A', B')` in
  `dimSmallWitnessPairs` of the preimage of `P` is at most the sum over `d` of the number of
  progressions times `((m + 1) * (s + 1) ^ m) ^ 2 * exp (-(1 - 3 * ε γ) * d * k * log (1 / δ))`,
  where `m = ⌈mediumSubsetConstant C γ * √k⌉₊`.
-/

public section

namespace DenseSetsWithoutLargeSumsets

open Finset MeasureTheory ChangFreimanRuzsa
open scoped Finset Pointwise

noncomputable section

private lemma toNat_injOn_of_subset_natCastImage {T : Finset ℤ} {S : Finset ℕ}
    (hT : T ⊆ natCastImage S) :
    Set.InjOn Int.toNat (T : Set ℤ) := by
  intro z hz w hw hzw
  obtain ⟨a, -, rfl⟩ := mem_image.1 (hT hz)
  obtain ⟨b, -, rfl⟩ := mem_image.1 (hT hw)
  simpa using hzw

/-- Let `S` be a `δ`-random subset of `[n]`. The probability that the sumset of the pair `p` is
contained in `S` is at most `δ ^ |A + B|`. -/
lemma measureReal_witnessPairSumsetIsSubset_le (n : ℕ) {δ : unitInterval}
    (A B : Finset ℤ) :
    (binomialFinsetSubset (Set.Icc 1 n) δ).real
        {S : Finset ℕ | witnessPairSumsetIsSubset (A, B) S} ≤
      δ ^ #(A + B) := by
  obtain h | ⟨S₀, hS₀⟩ :=
    Set.eq_empty_or_nonempty {S : Finset ℕ | witnessPairSumsetIsSubset (A, B) S}
  · rw [h, measureReal_empty]
    exact pow_nonneg (unitInterval.nonneg δ) _
  rw [← card_image_of_injOn (toNat_injOn_of_subset_natCastImage hS₀)]
  grw [measureReal_mono (s₂ := {S : Finset ℕ | (A + B).image Int.toNat ⊆ S}) ?_]
  · exact binomialFinsetSubset_real_superset_nat δ (Set.finite_Icc 1 n)
  intro S hS x hx
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
  obtain ⟨s, hs, rfl⟩ := mem_image.1 (hS hz)
  simpa using hs

private lemma pow_le_exp_neg_mul_log_one_div {δ : unitInterval} {m : ℕ} {L : ℝ}
    (hδ_pos : 0 < (δ : ℝ)) (hδ_lt : (δ : ℝ) < 1) (hL : L ≤ m) :
    δ ^ m ≤ Real.exp (-L * Real.log (1 / δ)) := by
  rw [one_div, Real.log_inv, neg_mul_neg, mul_comm, ← Real.rpow_def_of_pos hδ_pos,
    ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt.le hL

private lemma sum_dimSmallWitnessPairs_pow_le (P : Finset ℕ) (D k : ℕ) (C γ : ℝ) {δ : unitInterval}
    (hδ_pos : 0 < (δ : ℝ)) (hδ_lt : (δ : ℝ) < 1) :
    ∑ ⟨A, B⟩ ∈ dimSmallWitnessPairs P D k C γ, (δ : ℝ) ^ #(A + B) ≤
      (((⌈mediumSubsetConstant C γ * Real.sqrt k⌉₊ + 1) *
          (#(natCastImage P) + 1) ^
            ⌈mediumSubsetConstant C γ * Real.sqrt k⌉₊) *
        ((⌈mediumSubsetConstant C γ * Real.sqrt k⌉₊ + 1) *
          (#(natCastImage P) + 1) ^
            ⌈mediumSubsetConstant C γ * Real.sqrt k⌉₊)) *
        Real.exp (-((1 - 3 * ε γ) * D * k) * Real.log (1 / δ)) := by
  have h (A B : Finset ℤ) (hp : (A, B) ∈ dimSmallWitnessPairs P D k C γ) : (δ : ℝ) ^ #(A + B) ≤
      Real.exp (-((1 - 3 * ε γ) * (D : ℝ) * (k : ℝ)) * Real.log (1 / δ)) := by
    rw [dimSmallWitnessPairs, mem_filter] at hp
    obtain ⟨-, -, hAB⟩ := hp
    exact pow_le_exp_neg_mul_log_one_div hδ_pos hδ_lt hAB
  grw [sum_le_card_nsmul _ _ _ fun (A, B) ↦ h A B]
  rw [nsmul_eq_mul]
  gcongr
  exact mod_cast card_dimSmallWitnessPairs_le P D k C γ

/-- The sum of `δ ^ |A' + B'|` over the proper progressions `P` of dimension `1 ≤ d ≤ k` with at
most `s` points in `ZMod q` and over the pairs `(A', B')` in `dimSmallWitnessPairs` of the preimage
of `P` under `ψ`. For each `d` it is at most the number of progressions times
`((m + 1) * (s + 1) ^ m) ^ 2 * exp (-(1 - 3 * ε γ) * d * k * log (1 / δ))`, where
`m = ⌈mediumSubsetConstant C γ * √k⌉₊`. -/
lemma sum_sum_pow_dimSmallWitnessPairs_le_sum_dim {q n k s : ℕ} {ψ : ℕ → ZMod q} (hqpos : 0 < q)
    (hψinj : Set.InjOn ψ (interval n : Set ℕ)) {C γ : ℝ} {δ : unitInterval} (hδ_pos : 0 < (δ : ℝ))
    (hδ_lt : (δ : ℝ) < 1) :
    ∑ P ∈ (by
        classical
        exact (Finset.Icc 1 k).biUnion (fun d ↦ properGAPsZModOfDim d s hqpos) :
        Finset (GAP (ZMod q))),
        ∑ ⟨A, B⟩ ∈ dimSmallWitnessPairs (zmodGAPPreimageContainer n ψ P) P.dim k C γ,
          (δ : ℝ) ^ #(A + B) ≤
      ∑ d ∈ Finset.Icc 1 k,
        #(properGAPsZModOfDim d s hqpos) *
          (((⌈mediumSubsetConstant C γ * Real.sqrt k⌉₊ + 1) *
              (s + 1) ^
                ⌈mediumSubsetConstant C γ * Real.sqrt k⌉₊) *
            ((⌈mediumSubsetConstant C γ * Real.sqrt k⌉₊ + 1) *
              (s + 1) ^
                ⌈mediumSubsetConstant C γ * Real.sqrt k⌉₊)) *
          Real.exp (-((1 - 3 * ε γ) * d * k) * Real.log (1 / δ)) := by
  classical
  rw [sum_biUnion]
  · refine sum_le_sum ?_
    intro d _
    rw [mul_assoc, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ ?_
    intro P hP
    obtain ⟨-, rfl, hPs⟩ := (mem_properGAPsZModOfDim hqpos).1 hP
    have hcard := (card_zmodGAPPreimageContainer_le P hψinj).trans hPs
    grw [sum_dimSmallWitnessPairs_pow_le _ _ k C γ hδ_pos hδ_lt]
    rw [card_natCastImage]
    gcongr
  · intro d _ d' _ hdd'
    refine disjoint_left.2 ?_
    intro P hP hP'
    obtain ⟨-, hPd, -⟩ := (mem_properGAPsZModOfDim hqpos).1 hP
    obtain ⟨-, hPd', -⟩ := (mem_properGAPsZModOfDim hqpos).1 hP'
    exact hdd' (hPd.symm.trans hPd')

end

end DenseSetsWithoutLargeSumsets
