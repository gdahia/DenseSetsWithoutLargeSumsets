/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.CountingBase
public import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.WitnessPairs
import LargeSumsetsFromMediumSizedSubsets.AddCommGroup
import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.LargeSubsetsGAP
import Mathlib.Tactic.Lemma

/-!
# Sets that contain a small sumset contain the sumset of a small pair

Let `k = pairCardThreshold (3 + γ) n δ` and let `S` contain `A + B` for some `A, B ⊆ [n]` of size
`k` with `|A + B| ≤ C * k`. Theorem 2 of Bollobás, Leader and Tiba gives `A' ⊆ A'' ⊆ A` and
`B' ⊆ B'' ⊆ B` with `|A'|, |B'| ≤ mediumSubsetConstant C γ * √k`, `|A''|, |B''| ≥ (1 - ε γ) * k` and
`|A' + B'| ≥ (1 - ε γ) * |A'' + B''|`. By Chang's theorem, `A''` and `B''` are contained in the
preimage of a proper progression `P` of `ZMod q`, and
`(1 - ε γ) * |A'' + B''| ≥ (1 - 3 * ε γ) * P.dim * k`. So `(A', B')` is one of the pairs of
`dimSmallWitnessPairs` for `P`, and `A' + B' ⊆ S`.

## Main statements

* `pairSumsetIsSubset_event_subset_zmodGAPPreimageDimSmallWitnessPairs`: the sets `S` as above are
  covered by the events `witnessPairSumsetIsSubset p S`, where `P` ranges over `zmodModelGAPs` and
  `p` over the pairs of `dimSmallWitnessPairs` for `P`.
-/

public section

namespace DenseSetsWithoutLargeSumsets

open Finset ChangFreimanRuzsa LargeSumsetsFromMediumSizedSubsets
open scoped Pointwise

noncomputable section

private lemma one_le_dim_of_subset_zmodGAPPreimageContainer {γ : ℝ} {n q k : ℕ} {ψ : ℕ → ZMod q}
    {A₀ : Finset ℕ} {P : GAP (ZMod q)} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (hk : 2 ≤ k)
    (hψ : Set.InjOn ψ (interval n : Set ℕ)) (hA₀P : A₀ ⊆ zmodGAPPreimageContainer n ψ P)
    (hA₀large : (1 - ε γ) * k ≤ #A₀) :
    1 ≤ P.dim := by
  by_contra! hdim
  have h := (card_le_card hA₀P).trans (card_zmodGAPPreimageContainer_le P hψ)
  rw [card_toFinset_eq_one_of_dim_eq_zero (by grind), ← Nat.cast_le (α := ℝ), Nat.cast_one] at h
  have hε := ε_le_one_twelfth hγ_pos hγ_le
  linarith [mul_le_mul_of_nonneg_left (Nat.ofNat_le_cast (α := ℝ).2 hk) (by linarith : 0 ≤ 1 - ε γ)]

private lemma mem_dimSmallWitnessPairs_of_le {Q : Finset ℕ} {A' B' : Finset ℤ} {D k : ℕ} {C γ : ℝ}
    (hA'Q : A' ⊆ natCastImage Q) (hB'Q : B' ⊆ natCastImage Q)
    (hA' : #A' ≤ mediumSubsetConstant C γ * Real.sqrt k)
    (hB' : #B' ≤ mediumSubsetConstant C γ * Real.sqrt k) (hD : 1 ≤ D)
    (hlower : (1 - 3 * ε γ) * D * k ≤ #(A' + B')) :
    (A', B') ∈ dimSmallWitnessPairs Q D k C γ := by
  rw [dimSmallWitnessPairs, mem_filter, smallWitnessPairs, mem_filter, mem_product,
    mem_powerset, mem_powerset]
  exact ⟨⟨⟨hA'Q, hB'Q⟩, hA', hB'⟩, hD, hlower⟩

private lemma one_sub_mul_le_of_min_le {e C k N a b M : ℝ} (he : e ≤ 1 / 2) (hC : 0 < C)
    (hk : 0 ≤ k) (hN : N ≤ C * k) (ha : (1 - e) * k ≤ a) (hb : (1 - e) * k ≤ b)
    (hmin : min (min ((1 - e) * N) (2 * C * a)) (2 * C * b) ≤ M) :
    (1 - e) * N ≤ M := by
  have he₁ : 0 ≤ 1 - e := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hN he₁
  have h₂ := mul_nonneg hC.le (mul_nonneg he₁ hk)
  grw [← hmin]
  refine le_min (le_min le_rfl ?_) ?_
  · linarith [mul_le_mul_of_nonneg_left ha hC.le]
  · linarith [mul_le_mul_of_nonneg_left hb hC.le]

/-- Let `A, B ⊆ [n]` have size `k = pairCardThreshold (3 + γ) n δ` and `|A + B| ≤ C * k`, and let
`A₀ ⊆ A` and `B₀ ⊆ B` have size at least `(1 - ε γ) * k`. Then some progression `P` in
`zmodModelGAPs`, of dimension `d ≥ 1`, has a preimage that contains `A₀` and `B₀`, and
`(1 - 3 * ε γ) * d * k ≤ (1 - ε γ) * |A₀ + B₀|`. -/
private lemma exists_mem_zmodModelGAPs_subset_of_large_subsets {γ C c : ℝ} {n : ℕ}
    {δ : unitInterval} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (hc_pos : 0 < c) (hc_lt : c < 1)
    (hn : smallSumsetSizeThreshold C γ < n) (hn_gap : smallSumsetGapThreshold C γ c < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hδ_upper_c : δ ≤ 1 - c) {A B A₀ B₀ : Finset ℕ} (hAint : A ⊆ interval n)
    (hBint : B ⊆ interval n) (hAcard : #A = pairCardThreshold (3 + γ) n δ)
    (hBcard : #B = pairCardThreshold (3 + γ) n δ)
    (hAB : #(A + B) ≤ C * pairCardThreshold (3 + γ) n δ) (hA₀A : A₀ ⊆ A) (hB₀B : B₀ ⊆ B)
    (hA₀large : (1 - ε γ) * pairCardThreshold (3 + γ) n δ ≤ #A₀)
    (hB₀large : (1 - ε γ) * pairCardThreshold (3 + γ) n δ ≤ #B₀) :
    ∃ P ∈ zmodModelGAPs δ hn, 1 ≤ P.dim ∧
      A₀ ⊆ zmodGAPPreimageContainer n (zmodModelEmbedding hn) P ∧
      B₀ ⊆ zmodGAPPreimageContainer n (zmodModelEmbedding hn) P ∧
      (1 - 3 * ε γ) * P.dim * pairCardThreshold (3 + γ) n δ ≤
        (1 - ε γ) * #(natCastImage A₀ + natCastImage B₀) := by
  classical
  have hk := pairCardThreshold_pos_of_lower_density hγ_pos hn hδ_lower hδ_upper
  have hC := one_le_of_card_add_le_mul_pairCardThreshold hγ_pos hn hδ_lower hδ_upper
    hAcard hBcard hAB
  have hψ := zmodModelEmbedding_iso hn
  obtain ⟨P, hP, hA₀P, hB₀P, hPdim, hdim⟩ :=
    exists_zmodGAPPreimageContainer_of_large_subsets hγ_pos hγ_le hc_pos hc_lt hn hn_gap
      hδ_lower hδ_upper hδ_upper_c hAint hBint hAcard hBcard hA₀A hB₀B hA₀large hB₀large hAB
  obtain ⟨hPproper, hPdim_le, hPcard⟩ := (mem_properGAPsZModUpToDim _).1 hP
  have hdim₁ := one_le_dim_of_subset_zmodGAPPreimageContainer hγ_pos hγ_le
    (two_le_pairCardThreshold_of_one_le hγ_pos hC hn hδ_lower hδ_upper) hψ.bijOn.injOn hA₀P
    hA₀large
  refine ⟨P, mem_biUnion.2 ⟨P.dim, mem_Icc.2 ⟨hdim₁, hPdim_le⟩,
    (mem_properGAPsZModOfDim _).2 ⟨hPproper, rfl, hPcard⟩⟩, hdim₁, hA₀P, hB₀P, ?_⟩
  exact mul_mul_le_mul_card_natCastImage_add hγ_pos hγ_le hC
    (one_lt_nat_of_smallSumsetSizeThreshold_lt hn) hδ_lower hδ_upper hψ (hA₀A.trans hAint)
    (hB₀B.trans hBint) rfl hk hA₀large hB₀large hPdim hdim

/-- Let `k = pairCardThreshold (3 + γ) n δ`. If `S` contains `A + B` for some `A, B ⊆ [n]` of size
`k` with `|A + B| ≤ C * k`, then there are a progression `P` in `zmodModelGAPs` and a pair `p` in
`dimSmallWitnessPairs` of the preimage of `P` such that `S` contains the sumset of `p`. -/
lemma pairSumsetIsSubset_event_subset_zmodGAPPreimageDimSmallWitnessPairs {γ C c : ℝ} {n : ℕ}
    {δ : unitInterval} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (C_pos : 0 < C) (hc_pos : 0 < c)
    (hc_lt : c < 1) (hn : smallSumsetSizeThreshold C γ < n)
    (hn_gap : smallSumsetGapThreshold C γ c < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hδ_upper_c : δ ≤ 1 - c) :
    {S : Finset ℕ |
      pairSumsetIsSubset n (pairCardThreshold (3 + γ) n δ) 0
        (C * pairCardThreshold (3 + γ) n δ) S} ⊆
      ⋃ P ∈ zmodModelGAPs δ hn,
        ⋃ p ∈ dimSmallWitnessPairs
            (zmodGAPPreimageContainer n (zmodModelEmbedding hn) P)
            P.dim (pairCardThreshold (3 + γ) n δ) C γ,
          {S : Finset ℕ | witnessPairSumsetIsSubset p S} := by
  classical
  rintro S ⟨A, B, hAint, hBint, hAcard, hBcard, -, hAB, hABS⟩
  have hk := pairCardThreshold_pos_of_lower_density hγ_pos hn hδ_lower hδ_upper
  obtain ⟨A'', hA''A, B'', hB''B, A', hA'A'', B', hB'B'', hA''card, hB''card, hA'card, hB'card,
      hsum⟩ :=
    exists_subset_card_le_mul_sqrt_min_le_card_add (K := 2 * C) (ε := ε γ) (by positivity)
      (ε_pos hγ_pos) (natCastImage_nonempty_of_card_eq hAcard hk)
      (natCastImage_nonempty_of_card_eq hBcard hk)
  obtain ⟨P, hP, hdim₁, hA₀P, hB₀P, hlower⟩ :=
    exists_mem_zmodModelGAPs_subset_of_large_subsets hγ_pos hγ_le hc_pos hc_lt hn hn_gap hδ_lower
      hδ_upper hδ_upper_c hAint hBint hAcard hBcard hAB (natCastPreimage_subset A A'')
      (natCastPreimage_subset B B'') (one_sub_ε_mul_le_card_natCastPreimage hAcard hA''A hA''card)
      (one_sub_ε_mul_le_card_natCastPreimage hBcard hB''B hB''card)
  have hA₀ := natCastImage_natCastPreimage_eq_of_subset hA''A
  have hB₀ := natCastImage_natCastPreimage_eq_of_subset hB''B
  simp only [card_natCastImage, hAcard, hBcard, max_self] at hA''card hB''card hA'card hB'card
  rw [hA₀, hB₀] at hlower
  rw [← card_natCastImage (A + B)] at hAB
  have hA''B'' := (Nat.cast_le (α := ℝ)).2
    (card_le_card (natCastImage_add_subset hA''A hB''B subset_rfl))
  refine Set.mem_iUnion₂.2 ⟨P, hP, ?_⟩
  refine Set.mem_iUnion₂.2 ⟨(A', B'), ?_,
    natCastImage_add_subset (hA'A''.trans hA''A) (hB'B''.trans hB''B) hABS⟩
  refine mem_dimSmallWitnessPairs_of_le ?_ ?_ hA'card hB'card hdim₁ ?_
  · exact hA'A''.trans (hA₀.superset.trans (natCastImage_mono hA₀P))
  · exact hB'B''.trans (hB₀.superset.trans (natCastImage_mono hB₀P))
  · exact hlower.trans (one_sub_mul_le_of_min_le (ε_lt_one_half hγ_pos hγ_le).le C_pos
      (Nat.cast_nonneg _) (hA''B''.trans hAB) hA''card hB''card hsum)

end

end DenseSetsWithoutLargeSumsets
