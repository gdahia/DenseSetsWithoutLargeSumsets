/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.ZModModel
public import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.WitnessPairs
public import SumOfSetsInSeveralDimensions.FreimanDimension
import ChangFreimanRuzsa.Explicit
import ChangFreimanRuzsa.ExponentBounds
import SumOfSetsInSeveralDimensions.FreimanDimensionSumsetBounds
import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.SumsetGrowth
import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.Thresholds
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# A progression that contains two large subsets

Let `A, B ⊆ [n]` have size `k = pairCardThreshold (3 + γ) n δ` and satisfy `|A + B| ≤ C * k`. Let
`A₀ ⊆ A` and `B₀ ⊆ B` have size at least `(1 - ε γ) * k`, and let `X` be the image of `A₀ ∪ B₀` in
`ZMod q`. Then `|X + X| ≤ κ C * |X|`. By Chang's theorem, `X` is contained in a proper generalized
arithmetic progression of dimension at most `freimanDim X` with at most
`changCarrierBound (2 * k) (κ C)` points. Also `freimanDim X ≤ 2 * ⌈κ C⌉₊ - 1`, and Ruzsa's bound
for sumsets in several dimensions gives `|A₀ + B₀| ≥ (1 - 2 * ε γ) * freimanDim X * k`.

## Main statements

* `exists_zmodGAPPreimageContainer_of_large_subsets`: there is a proper progression `P` of dimension
  at most `freimanDim X` with at most `changCarrierBound (2 * k) (κ C)` points whose preimage in
  `[n]` contains `A₀` and `B₀`.
* `mul_mul_le_mul_card_natCastImage_add`: if `D ≤ freimanDim X`, then
  `(1 - 3 * ε γ) * D * k ≤ (1 - ε γ) * |A₀ + B₀|`.
-/

public section

namespace DenseSetsWithoutLargeSumsets

open Finset ChangFreimanRuzsa LargeSumsetsFromMediumSizedSubsets SumOfSetsInSeveralDimensions
open scoped Pointwise

noncomputable section

lemma one_le_of_card_add_le_mul_pairCardThreshold {G : Type*} [DecidableEq G] [Add G]
    [IsRightCancelAdd G] {γ C : ℝ} {n : ℕ} {δ : unitInterval} {A B : Finset G} (hγ_pos : 0 < γ)
    (hn : smallSumsetSizeThreshold C γ < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hAcard : #A = pairCardThreshold (3 + γ) n δ) (hBcard : #B = pairCardThreshold (3 + γ) n δ)
    (hAB : #(A + B) ≤ C * pairCardThreshold (3 + γ) n δ) :
    1 ≤ C :=
  one_le_of_card_add_le_mul
    (pairCardThreshold_pos_of_lower_density hγ_pos hn hδ_lower hδ_upper) hAcard hBcard hAB

private lemma card_image_eq_of_subset_interval {q n : ℕ} {ψ : ℕ → ZMod q} {S : Finset ℕ}
    (hψ : IsAddFreimanIso 2 (interval n) (ψ '' (interval n)) ψ) (hS : S ⊆ interval n) :
    #(S.image ψ) = #S :=
  card_image_of_injOn (hψ.bijOn.injOn.mono (coe_subset.2 hS))

private lemma half_le_card_image_union {γ : ℝ} {q n k : ℕ} {ψ : ℕ → ZMod q} {A₀ B₀ : Finset ℕ}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (hψ : IsAddFreimanIso 2 (interval n) (ψ '' (interval n)) ψ)
    (hA₀int : A₀ ⊆ interval n) (hA₀large : (1 - ε γ) * k ≤ #A₀) :
    (k : ℝ) / 2 ≤ #(A₀.image ψ ∪ B₀.image ψ) := by
  have h : #(A₀.image ψ) ≤ #(A₀.image ψ ∪ B₀.image ψ) := card_le_card subset_union_left
  rw [card_image_eq_of_subset_interval hψ hA₀int, ← Nat.cast_le (α := ℝ)] at h
  linarith [mul_le_mul_of_nonneg_right (half_le_one_sub_ε hγ_pos hγ_le)
    (Nat.cast_nonneg (α := ℝ) k)]

private lemma card_image_union_le_two_mul {q k : ℕ} {ψ : ℕ → ZMod q} {A B A₀ B₀ : Finset ℕ}
    (hAcard : #A = k) (hBcard : #B = k) (hA₀A : A₀ ⊆ A) (hB₀B : B₀ ⊆ B) :
    #(A₀.image ψ ∪ B₀.image ψ) ≤ 2 * k := by
  grind [card_union_le (A₀.image ψ) (B₀.image ψ), card_image_le (s := A₀) (f := ψ),
    card_image_le (s := B₀) (f := ψ), card_le_card hA₀A, card_le_card hB₀B]

private lemma exp_mul_card_image_union_le {γ C c : ℝ} {n q : ℕ} {δ : unitInterval} {ψ : ℕ → ZMod q}
    {A B A₀ B₀ : Finset ℕ} (hγ_pos : 0 < γ) (hc_pos : 0 < c) (hc_lt : c < 1)
    (hn : smallSumsetGapThreshold C γ c < n) (hq_lower : 2 * n ≤ q)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : δ ≤ 1 - c)
    (hAcard : #A = pairCardThreshold (3 + γ) n δ) (hBcard : #B = pairCardThreshold (3 + γ) n δ)
    (hA₀A : A₀ ⊆ A) (hB₀B : B₀ ⊆ B) :
    Real.exp (changExponent C) * #(A₀.image ψ ∪ B₀.image ψ) ≤ q := by
  have hX : (#(A₀.image ψ ∪ B₀.image ψ) : ℝ) ≤ 2 * pairCardThreshold (3 + γ) n δ :=
    mod_cast card_image_union_le_two_mul hAcard hBcard hA₀A hB₀B
  have hq := two_mul_densityCoefficient_mul_log_lt hγ_pos hc_pos hc_lt hn hq_lower
  rw [Real.exp_neg, ← div_eq_inv_mul, lt_div_iff₀' (Real.exp_pos _)] at hq
  grw [mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)]
  · exact hq.le
  · linarith [pairCardThreshold_le_density_log_of_lower_density hγ_pos hc_pos
      ((smallSumsetSizeThreshold_le_smallSumsetGapThreshold C γ c).trans_lt hn) hδ_lower hδ_upper]

private lemma card_image_union_add_le_κ_mul {γ C : ℝ} {n q k : ℕ} {ψ : ℕ → ZMod q}
    {A B A₀ B₀ : Finset ℕ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (hC_one : 1 ≤ C)
    (hψ : IsAddFreimanIso 2 (interval n) (ψ '' (interval n)) ψ) (hAint : A ⊆ interval n)
    (hBint : B ⊆ interval n) (hAcard : #A = k) (hBcard : #B = k) (hA₀A : A₀ ⊆ A) (hB₀B : B₀ ⊆ B)
    (hA₀large : (1 - ε γ) * k ≤ #A₀) (hAB : #(A + B) ≤ C * k) :
    #((A₀.image ψ ∪ B₀.image ψ) + (A₀.image ψ ∪ B₀.image ψ)) ≤
      κ C * #(A₀.image ψ ∪ B₀.image ψ) := by
  refine card_large_subset_union_add_union_le_κ_mul_card (image_subset_image hA₀A)
    (image_subset_image hB₀B) ((card_image_eq_of_subset_interval hψ hAint).trans hAcard)
    ((card_image_eq_of_subset_interval hψ hBint).trans hBcard) ?_
    (half_le_card_image_union hγ_pos hγ_le hψ (hA₀A.trans hAint) hA₀large) hC_one
  rwa [card_image_add_image_of_isAddFreimanIso hψ hAint hBint]

private lemma exp_lt_card_image_union {γ C : ℝ} {n q : ℕ} {δ : unitInterval} {ψ : ℕ → ZMod q}
    {A₀ B₀ : Finset ℕ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (hC_one : 1 ≤ C)
    (hn : smallSumsetSizeThreshold C γ < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hψ : IsAddFreimanIso 2 (interval n) (ψ '' (interval n)) ψ) (hA₀int : A₀ ⊆ interval n)
    (hA₀large : (1 - ε γ) * pairCardThreshold (3 + γ) n δ ≤ #A₀) :
    Real.exp (containerExponent (κ C)) < #(A₀.image ψ ∪ B₀.image ψ) := by
  linarith [two_mul_chang_size_threshold_lt_pairCardThreshold hγ_pos hC_one
    (one_lt_nat_of_smallSumsetSizeThreshold_lt hn) hδ_lower hδ_upper,
    half_le_card_image_union (B₀ := B₀) hγ_pos hγ_le hψ hA₀int hA₀large]

/-- A set larger than `exp (containerExponent κ)` meets the size condition of the explicit form of
Chang's theorem. -/
private lemma mul_sq_le_exp_containerExponent {κ : ℝ} (hκ : 0 ≤ κ) :
    7 * 10 ^ 7 * κ ^ 2 ≤ Real.exp (containerExponent κ) := by
  have h : 256 ≤ containerExponent κ := by
    have := iterationBound_nonneg hκ
    unfold containerExponent
    have : (0 : ℝ) ≤ 3 * translateCount κ * (iterationBound κ + 1) := by positivity
    linarith [(Nat.cast_nonneg (bohrGAPDim κ) : (0 : ℝ) ≤ bohrGAPDim κ)]
  grw [← Real.pow_div_factorial_le_exp _ (by linarith) 6]
  rw [le_div_iff₀ (by positivity), pow_succ (containerExponent κ) 5]
  grw [sq_le_containerExponent hκ, ← h]
  rw [mul_right_comm]
  gcongr
  norm_num [Nat.factorial]

private lemma freimanDim_le_two_mul_ceil_sub_one {q : ℕ} {K : ℝ} {X : Finset (ZMod q)}
    (hX : X.Nonempty) (hXX : #(X + X) ≤ K * #X) : freimanDim X ≤ 2 * ⌈K⌉₊ - 1 := by
  refine Nat.le_sub_one_of_lt ((Nat.cast_lt (α := ℝ)).1 ?_)
  push_cast
  linarith [freimanDim_le_two_mul_sub_one_of_card_add_le hX hXX, Nat.le_ceil K]

private lemma card_toFinset_le_ceil_changCarrierBound {C : ℝ} {q k : ℕ} {X : Finset (ZMod q)}
    {P : GAP (ZMod q)} (hXcard : #X ≤ 2 * k) (hPcard : #P.toFinset ≤ changCarrierBound #X (κ C)) :
    #P.toFinset ≤ ⌈changCarrierBound (2 * k) (κ C)⌉₊ := by
  rw [← Nat.cast_le (α := ℝ)]
  grw [hPcard, ← Nat.le_ceil]
  unfold changCarrierBound
  gcongr

private lemma nonempty_of_one_sub_ε_mul_le_card {γ : ℝ} {S : Finset ℕ} {k : ℕ} (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ 1) (hk : 0 < k) (hS : (1 - ε γ) * k ≤ #S) :
    S.Nonempty := by
  rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
  exact (mul_pos (by linarith [half_le_one_sub_ε hγ_pos hγ_le]) (Nat.cast_pos.2 hk)).trans_le hS

private lemma one_sub_two_mul_ε_mul_freimanDim_mul_le_card_add {γ C : ℝ} {n q : ℕ}
    {δ : unitInterval} {ψ : ℕ → ZMod q} {A₀ B₀ : Finset ℕ} {k : ℕ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (hC_one : 1 ≤ C) (hn_one : 1 < n) (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ))
    (hδ_upper : (δ : ℝ) < 1) (hψ : IsAddFreimanIso 2 (interval n) (ψ '' (interval n)) ψ)
    (hA₀int : A₀ ⊆ interval n) (hB₀int : B₀ ⊆ interval n)
    (hkdef : k = pairCardThreshold (3 + γ) n δ) (hkpos : 0 < k) (hA₀large : (1 - ε γ) * k ≤ #A₀)
    (hB₀large : (1 - ε γ) * k ≤ #B₀)
    (hdim_bound : freimanDim (A₀.image ψ ∪ B₀.image ψ) ≤ 2 * ⌈κ C⌉₊ - 1) :
    (1 - 2 * ε γ) * freimanDim (A₀.image ψ ∪ B₀.image ψ) * k ≤ #(A₀.image ψ + B₀.image ψ) := by
  subst hkdef
  obtain hr | hr := Nat.eq_zero_or_pos (freimanDim (A₀.image ψ ∪ B₀.image ψ))
  · simp [hr]
  have hA := (nonempty_of_one_sub_ε_mul_le_card hγ_pos hγ_le hkpos hA₀large).image ψ
  have hB := (nonempty_of_one_sub_ε_mul_le_card hγ_pos hγ_le hkpos hB₀large).image ψ
  have hdim := ((Nat.cast_le (α := ℝ)).2 hdim_bound).trans
    (two_mul_ceil_κ_sub_one_le_ε_mul_pairCardThreshold hγ_pos hC_one hn_one hδ_lower hδ_upper)
  rw [← card_image_eq_of_subset_interval hψ hA₀int] at hA₀large
  rw [← card_image_eq_of_subset_interval hψ hB₀int] at hB₀large
  obtain hBA | hAB := le_total #(B₀.image ψ) #(A₀.image ψ)
  · exact mul_mul_le_card_add_of_card_le hr hB hBA rfl hdim hA₀large hB₀large
  · rw [add_comm (A₀.image ψ)]
    exact mul_mul_le_card_add_of_card_le hr hA hAB (by rw [union_comm]) hdim hB₀large hA₀large

/-- The application of Chang's theorem to the image of `A₀ ∪ B₀` in `ZMod q`. -/
private lemma exists_tProperGAP_image_union_subset {γ C c : ℝ} {n : ℕ} {δ : unitInterval}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (hC : 1 ≤ C) (hc_pos : 0 < c) (hc_lt : c < 1)
    (hn : smallSumsetSizeThreshold C γ < n) (hn_gap : smallSumsetGapThreshold C γ c < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hδ_upper_c : δ ≤ 1 - c) {A B A₀ B₀ : Finset ℕ} (hAint : A ⊆ interval n)
    (hBint : B ⊆ interval n) (hAcard : #A = pairCardThreshold (3 + γ) n δ)
    (hBcard : #B = pairCardThreshold (3 + γ) n δ) (hA₀A : A₀ ⊆ A) (hB₀B : B₀ ⊆ B)
    (hA₀large : (1 - ε γ) * pairCardThreshold (3 + γ) n δ ≤ #A₀)
    (hAB : #(A + B) ≤ C * pairCardThreshold (3 + γ) n δ) :
    ∃ P : GAP (ZMod (zmodModelQ hn)),
      P.Proper 1 ∧
        ((A₀.image (zmodModelEmbedding hn) ∪ B₀.image (zmodModelEmbedding hn) :
          Finset (ZMod (zmodModelQ hn))) : Set (ZMod (zmodModelQ hn))) ⊆ P.toFinset ∧
        P.dim ≤ freimanDim
          (A₀.image (zmodModelEmbedding hn) ∪ B₀.image (zmodModelEmbedding hn)) ∧
        freimanDim (A₀.image (zmodModelEmbedding hn) ∪ B₀.image (zmodModelEmbedding hn)) ≤
          2 * ⌈κ C⌉₊ - 1 ∧
        #P.toFinset ≤ changCarrierBound
          (#(A₀.image (zmodModelEmbedding hn) ∪ B₀.image (zmodModelEmbedding hn))) (κ C) := by
  have hXX := card_image_union_add_le_κ_mul hγ_pos hγ_le hC (zmodModelEmbedding_iso hn) hAint
    hBint hAcard hBcard hA₀A hB₀B hA₀large hAB
  have hXlower := exp_lt_card_image_union (B₀ := B₀) hγ_pos hγ_le hC hn hδ_lower hδ_upper
    (zmodModelEmbedding_iso hn) (hA₀A.trans hAint) hA₀large
  have hXupper := exp_mul_card_image_union_le (ψ := zmodModelEmbedding hn) hγ_pos hc_pos hc_lt
    hn_gap (two_mul_le_zmodModelQ hn) hδ_lower hδ_upper_c hAcard hBcard hA₀A hB₀B
  obtain ⟨P, hP, hXP, hPdim, hPcard⟩ :=
    exists_tProperGAP_zmod_subset_dim_le_freimanDim_card_le _ (zmodModelQ_prime hn) le_rfl
      (two_le_κ_of_one_le hC) hXX
      ((mul_sq_le_exp_containerExponent (by linarith [two_le_κ_of_one_le hC])).trans hXlower.le)
      (by simpa [changExponent, changSizeExponent] using hXupper)
  exact ⟨P, hP.mono (P.body_eq ▸ ConvexBody.zero_mem_box _) zero_le_one (by norm_num), hXP, hPdim,
    freimanDim_le_two_mul_ceil_sub_one
    (card_pos.1 (mod_cast (Real.exp_pos _).trans hXlower)) hXX, hPcard⟩

/-- Let `A, B ⊆ [n]` have size `k = pairCardThreshold (3 + γ) n δ` and satisfy `|A + B| ≤ C * k`,
and let `A₀ ⊆ A`, `B₀ ⊆ B` have size at least `(1 - ε γ) * k`. Let `X` be the image of `A₀ ∪ B₀` in
`ZMod q`. Then there is a proper progression `P` of dimension at most `min k (freimanDim X)` with at
most `changCarrierBound (2 * k) (κ C)` points whose preimage in `[n]` contains `A₀` and `B₀`.
Moreover `freimanDim X ≤ 2 * ⌈κ C⌉₊ - 1`. -/
lemma exists_zmodGAPPreimageContainer_of_large_subsets {γ C c : ℝ} {n : ℕ} {δ : unitInterval}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (hc_pos : 0 < c) (hc_lt : c < 1)
    (hn : smallSumsetSizeThreshold C γ < n) (hn_gap : smallSumsetGapThreshold C γ c < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hδ_upper_c : δ ≤ 1 - c) {A B A₀ B₀ : Finset ℕ} (hAint : A ⊆ interval n)
    (hBint : B ⊆ interval n) (hAcard : #A = pairCardThreshold (3 + γ) n δ)
    (hBcard : #B = pairCardThreshold (3 + γ) n δ) (hA₀A : A₀ ⊆ A) (hB₀B : B₀ ⊆ B)
    (hA₀large : (1 - ε γ) * pairCardThreshold (3 + γ) n δ ≤ #A₀)
    (_hB₀large : (1 - ε γ) * pairCardThreshold (3 + γ) n δ ≤ #B₀)
    (hAB : #(A + B) ≤ C * pairCardThreshold (3 + γ) n δ) :
    ∃ P ∈ properGAPsZModUpToDim (pairCardThreshold (3 + γ) n δ)
        ⌈changCarrierBound (2 * pairCardThreshold (3 + γ) n δ) (κ C)⌉₊
        (zmodModelQ_prime hn).pos,
      A₀ ⊆ zmodGAPPreimageContainer n (zmodModelEmbedding hn) P ∧
        B₀ ⊆ zmodGAPPreimageContainer n (zmodModelEmbedding hn) P ∧
          P.dim ≤ freimanDim
              (A₀.image (zmodModelEmbedding hn) ∪
                B₀.image (zmodModelEmbedding hn)) ∧
            freimanDim
                (A₀.image (zmodModelEmbedding hn) ∪
                  B₀.image (zmodModelEmbedding hn))
              ≤ 2 * ⌈κ C⌉₊ - 1 := by
  have hC := one_le_of_card_add_le_mul_pairCardThreshold hγ_pos hn hδ_lower hδ_upper
    hAcard hBcard hAB
  obtain ⟨P, hP, hXP, hPdim, hdim, hPcard⟩ := exists_tProperGAP_image_union_subset hγ_pos hγ_le hC
    hc_pos hc_lt hn hn_gap hδ_lower hδ_upper hδ_upper_c hAint hBint hAcard hBcard hA₀A hB₀B
    hA₀large hAB
  refine ⟨P, (mem_properGAPsZModUpToDim (zmodModelQ_prime hn).pos).2 ⟨hP, ?_, ?_⟩,
    ?_, ?_, hPdim, hdim⟩
  · exact (hPdim.trans hdim).trans (two_mul_ceil_κ_sub_one_le_pairCardThreshold hγ_pos hC
      (one_lt_nat_of_smallSumsetSizeThreshold_lt hn) hδ_lower hδ_upper)
  · exact card_toFinset_le_ceil_changCarrierBound
      (card_image_union_le_two_mul hAcard hBcard hA₀A hB₀B)
      (by simpa [changCarrierBound, changSizeExponent] using hPcard)
  · intro a ha
    exact mem_filter.2 ⟨hA₀A.trans hAint ha, hXP (mem_union_left _ (mem_image_of_mem _ ha))⟩
  · intro b hb
    exact mem_filter.2 ⟨hB₀B.trans hBint hb, hXP (mem_union_right _ (mem_image_of_mem _ hb))⟩

private lemma one_sub_three_mul_mul_mul_le {e D r k N : ℝ} (he : e ≤ 1 / 3) (hD : D ≤ r)
    (hr : 0 ≤ r) (hk : 0 ≤ k) (h : (1 - 2 * e) * r * k ≤ N) :
    (1 - 3 * e) * D * k ≤ (1 - e) * N := by
  nlinarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1 - e),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ 1 - 3 * e)) hk,
    mul_nonneg (mul_nonneg (sq_nonneg e) hr) hk]

/-- Let `A₀, B₀ ⊆ [n]` have size at least `(1 - ε γ) * k`, where
`k = pairCardThreshold (3 + γ) n δ`, and let `X` be the image of `A₀ ∪ B₀` in `ZMod q`. If
`D ≤ freimanDim X ≤ 2 * ⌈κ C⌉₊ - 1`, then `(1 - 3 * ε γ) * D * k ≤ (1 - ε γ) * |A₀ + B₀|`. -/
lemma mul_mul_le_mul_card_natCastImage_add {γ C : ℝ} {n q : ℕ} {δ : unitInterval} {ψ : ℕ → ZMod q}
    {A₀ B₀ : Finset ℕ} {D k : ℕ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (hC_one : 1 ≤ C) (hn_one : 1 < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1)
    (hψ : IsAddFreimanIso 2 (interval n) (ψ '' (interval n)) ψ) (hA₀int : A₀ ⊆ interval n)
    (hB₀int : B₀ ⊆ interval n) (hkdef : k = pairCardThreshold (3 + γ) n δ) (hkpos : 0 < k)
    (hA₀large : (1 - ε γ) * k ≤ #A₀) (hB₀large : (1 - ε γ) * k ≤ #B₀)
    (hDdim : D ≤ freimanDim (A₀.image ψ ∪ B₀.image ψ))
    (hdim_bound : freimanDim (A₀.image ψ ∪ B₀.image ψ) ≤ 2 * ⌈κ C⌉₊ - 1) :
    (1 - 3 * ε γ) * D * k ≤
      (1 - ε γ) * #(natCastImage A₀ + natCastImage B₀) := by
  have h := one_sub_two_mul_ε_mul_freimanDim_mul_le_card_add hγ_pos hγ_le hC_one hn_one hδ_lower
    hδ_upper hψ hA₀int hB₀int hkdef hkpos hA₀large hB₀large hdim_bound
  rw [card_image_add_image_of_isAddFreimanIso hψ hA₀int hB₀int,
    ← card_natCastImage_add_natCastImage] at h
  exact one_sub_three_mul_mul_mul_le (by linarith [ε_le_one_twelfth hγ_pos hγ_le])
    (mod_cast hDdim) (Nat.cast_nonneg _) (Nat.cast_nonneg _) h

end

end DenseSetsWithoutLargeSumsets
