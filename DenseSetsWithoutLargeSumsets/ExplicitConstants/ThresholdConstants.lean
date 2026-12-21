/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

import Mathlib.Tactic.Lemma
public import DenseSetsWithoutLargeSumsets.ExplicitConstants.Basic
import DenseSetsWithoutLargeSumsets.Combinatorics.SimpleGraph.TriangleRemovalBound
import DenseSetsWithoutLargeSumsets.ExplicitConstants.DensityExponent

/-!
# The constants of the threshold for small sumsets

Bounds, in terms of `γ` and `c`, for the two constants that the lower bound on `n` for small sumsets
is built from: the constant of the theorem of Bollobás, Leader and Tiba and the exponent of Chang's
theorem.

## Main statements

* `mediumSubsetConstant_le`: the constant of Bollobás, Leader and Tiba is at most
  `10 ^ 12 * C ^ 2 / (γ * T) ^ 2`, where `C = moderateSumsetGapConstant (1 + γ) c` and
  `T = explicitRemovalConstant γ c`.
* `changExponent_le`: the exponent of Chang's theorem is at most `exp (8200 / c)`.
-/

public section

namespace DenseSetsWithoutLargeSumsets

open Real

noncomputable section

variable {γ c : ℝ}

/-!
### The constant of Bollobás, Leader and Tiba
-/

lemma explicitRemovalConstant_pos (hγ : 0 < γ) : 0 < explicitRemovalConstant γ c :=
  SimpleGraph.triangleRemovalBound_pos (by positivity)

lemma explicitRemovalConstant_le_one (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) :
    explicitRemovalConstant γ c ≤ 1 := by
  have h₀ : 0 < γ ^ 2 / exp (3 * 10 ^ 4 / c) := by positivity
  have h₁ : γ ^ 2 / exp (3 * 10 ^ 4 / c) ≤ 1 :=
    div_le_one_of_le₀ ((pow_le_one₀ hγ.le hγ').trans (one_le_exp (by positivity)))
      (exp_pos _).le
  rw [explicitRemovalConstant]
  grw [SimpleGraph.triangleRemovalBound_le_cube h₀]
  nlinarith [pow_le_one₀ h₀.le h₁ (n := 3)]

lemma mul_explicitRemovalConstant_le_one (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) :
    γ * explicitRemovalConstant γ c ≤ 1 :=
  (mul_le_of_le_one_right hγ.le (explicitRemovalConstant_le_one hγ hγ' hc)).trans hγ'

open LargeSumsetsFromMediumSizedSubsets MediumSizedSubsets in
private lemma div_D_div_le {x K : ℝ} (hx : 0 ≤ x) (hK : 1 ≤ K) :
    x / D K / (36 * (1 + 16 * D K ^ 7) ^ 2) ≤ x := by
  have hD := hundred_le_D hK
  rw [div_div]
  refine div_le_self hx (one_le_mul_of_one_le_of_one_le (by linarith) ?_)
  nlinarith [pow_nonneg (by linarith : 0 ≤ D K) 7]

open LargeSumsetsFromMediumSizedSubsets MediumSizedSubsets in
private lemma rho_le_div_thousand {K e : ℝ} (hK : 1 ≤ K) (he : 0 < e) (he₁ : e ≤ 1) :
    rho K e ≤ e / 1000 := by
  have hD := hundred_le_D hK
  rw [rho, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

open LargeSumsetsFromMediumSizedSubsets MediumSizedSubsets in
/-- The density parameter of Bollobás, Leader and Tiba is at least half the triangle removal
constant at `rho K e / D K / (36 * (1 + 16 * D K ^ 7) ^ 2)`. -/
private lemma triangleRemovalBound_le_two_mul_delta {K e : ℝ} (hK : 1 ≤ K) (he : 0 < e)
    (he₁ : e ≤ 1) :
    SimpleGraph.triangleRemovalBound (rho K e / D K / (36 * (1 + 16 * D K ^ 7) ^ 2)) ≤
      2 * delta K e := by
  have hD := hundred_le_D hK
  have hρ : 0 < rho K e := div_pos (pow_pos he 2) (by positivity)
  have hη : 0 < rho K e / D K / (36 * (1 + 16 * D K ^ 7) ^ 2) := by positivity
  have hηρ := div_D_div_le hρ.le hK
  rw [← div_le_iff₀' two_pos, delta, ArithmeticRemoval.removalBound]
  refine le_min (le_min ?_ ?_) le_rfl <;>
    linarith [SimpleGraph.triangleRemovalBound_le_cube hη, rho_le_div_thousand hK he he₁,
      pow_le_of_le_one hη.le (by linarith [rho_le_div_thousand hK he he₁])
        (by norm_num : (3 : ℕ) ≠ 0)]

open LargeSumsetsFromMediumSizedSubsets MediumSizedSubsets in
/-- The constant `D (4 * C)` of Bollobás, Leader and Tiba in Lemma 2.1 is at most `exp (1741 / c)`,
where `C = moderateSumsetGapConstant (1 + γ) c`. -/
private lemma D_le_exp (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) (hc' : c < 1) :
    D (4 * moderateSumsetGapConstant (1 + γ) c) ≤ exp (1741 / c) := by
  have hC₂ := two_le_moderateSumsetGapConstant hγ hγ' hc hc'
  rw [D, (by ring : (1741 : ℝ) / c = 13 / c + (3 : ℕ) * (576 / c)), exp_add, exp_natCast_mul]
  grw [← moderateSumsetGapConstant_le hγ hγ' hc hc']
  rw [mul_pow, ← mul_assoc]
  gcongr
  grw [(by norm_num : (100 : ℝ) * 4 ^ 3 ≤ 2 ^ 13)]
  exact_mod_cast two_pow_le_exp_div 13 hc hc'

open LargeSumsetsFromMediumSizedSubsets MediumSizedSubsets in
/-- The argument of the triangle removal constant in `delta` is at least
`γ ^ 2 / exp (3 * 10 ^ 4 / c)`. -/
private lemma le_rho_div (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) (hc' : c < 1) :
    γ ^ 2 / exp (3 * 10 ^ 4 / c) ≤
      rho (4 * moderateSumsetGapConstant (1 + γ) c) (ε γ / 2) /
        D (4 * moderateSumsetGapConstant (1 + γ) c) /
          (36 * (1 + 16 * D (4 * moderateSumsetGapConstant (1 + γ) c) ^ 7) ^ 2) := by
  set C := moderateSumsetGapConstant (1 + γ) c
  have hcap := hundred_le_D (K := 4 * C)
    (by linarith [two_le_moderateSumsetGapConstant hγ hγ' hc hc'])
  rw [rho]
  set cap := D (4 * C)
  have hA : cap ^ 2 * (1 + 16 * cap ^ 7) ^ 2 ≤ 289 * exp (27856 / c) := by
    rw [← mul_pow, (by ring : (27856 : ℝ) / c = (16 : ℕ) * (1741 / c)), exp_natCast_mul,
      (by ring : 289 * exp (1741 / c) ^ 16 = (17 * exp (1741 / c) ^ 8) ^ 2)]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    nlinarith [one_le_pow₀ (n := 7) (by linarith : 1 ≤ cap),
      pow_le_pow_left₀ (by linarith) (D_le_exp hγ hγ' hc hc') 8]
  have hE : 36000 * 289 * 576 * exp (27856 / c) ≤ exp (3 * 10 ^ 4 / c) := by
    rw [(by ring : (3 * 10 ^ 4 : ℝ) / c = 2144 / c + 27856 / c), exp_add]
    gcongr
    grw [(by norm_num : (36000 : ℝ) * 289 * 576 ≤ 2 ^ 33),
      (by exact_mod_cast two_pow_le_exp_div 33 hc hc' : (2 : ℝ) ^ 33 ≤ exp (33 / c))]
    gcongr
    norm_num
  rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ = 36000 * γ ^ 2 * (cap ^ 2 * (1 + 16 * cap ^ 7) ^ 2) := by ring
    _ ≤ 36000 * (576 * (ε γ / 2) ^ 2) * (289 * exp (27856 / c)) := by
        gcongr
        nlinarith [le_ε hγ hγ']
    _ = (ε γ / 2) ^ 2 * (36000 * 289 * 576 * exp (27856 / c)) := by ring
    _ ≤ (ε γ / 2) ^ 2 * exp (3 * 10 ^ 4 / c) := by gcongr

open LargeSumsetsFromMediumSizedSubsets MediumSizedSubsets in
/-- The density parameter `delta` of Bollobás, Leader and Tiba in Lemma 2.1 is at least
`3 / 8 * explicitRemovalConstant γ c`. -/
private lemma mul_explicitRemovalConstant_le_delta (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c)
    (hc' : c < 1) :
    3 / 8 * explicitRemovalConstant γ c ≤
      delta (4 * moderateSumsetGapConstant (1 + γ) c) (ε γ / 2) := by
  rw [explicitRemovalConstant]
  linarith [SimpleGraph.mul_triangleRemovalBound_le (by positivity) (le_rho_div hγ hγ' hc hc'),
    triangleRemovalBound_le_two_mul_delta (K := 4 * moderateSumsetGapConstant (1 + γ) c)
      (by linarith [two_le_moderateSumsetGapConstant hγ hγ' hc hc']) (div_pos (ε_pos hγ) two_pos)
      (by linarith [ε_le_one_twelfth hγ hγ'])]

open LargeSumsetsFromMediumSizedSubsets MediumSizedSubsets in
private lemma mul_delta_mul_div_mul_alpha {K e : ℝ} (hK : 1 ≤ K) (he : 0 < e) :
    e * delta K e * (36 / (e * alpha K e)) = 1296 * K := by
  have hα := alpha_pos hK he
  have hδ : delta K e = 36 * K * alpha K e := by
    rw [alpha, mul_div_cancel₀ _ (by linarith : 36 * K ≠ 0)]
  rw [hδ]
  field_simp
  ring

open LargeSumsetsFromMediumSizedSubsets MediumSizedSubsets in
/-- The sample constant `36 / (e * alpha K e)` of Bollobás, Leader and Tiba in Lemma 2.1 is at most
`331776 * C / (γ * T)`, where `C = moderateSumsetGapConstant (1 + γ) c`,
`T = explicitRemovalConstant γ c`, `K = 4 * C` and `e = ε γ / 2`. -/
private lemma mul_sampleConst_le (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) (hc' : c < 1) :
    γ * explicitRemovalConstant γ c *
        (36 / (ε γ / 2 * alpha (4 * moderateSumsetGapConstant (1 + γ) c) (ε γ / 2))) ≤
      331776 * moderateSumsetGapConstant (1 + γ) c := by
  have hK : 1 ≤ 4 * moderateSumsetGapConstant (1 + γ) c := by
    linarith [two_le_moderateSumsetGapConstant hγ hγ' hc hc']
  have he : 0 < ε γ / 2 := div_pos (ε_pos hγ) two_pos
  have hS : 0 < 36 / (ε γ / 2 * alpha (4 * moderateSumsetGapConstant (1 + γ) c) (ε γ / 2)) :=
    div_pos (by norm_num) (mul_pos he (alpha_pos hK he))
  linarith [mul_delta_mul_div_mul_alpha hK he, mul_le_mul
    (by linarith [le_ε hγ hγ'] : γ / 24 ≤ ε γ / 2)
    (mul_le_mul_of_nonneg_right (mul_explicitRemovalConstant_le_delta hγ hγ' hc hc') hS.le)
    (mul_nonneg (mul_nonneg (by norm_num) (explicitRemovalConstant_pos (c := c) hγ).le) hS.le)
    he.le]

open LargeSumsetsFromMediumSizedSubsets MediumSizedSubsets in
private lemma c_two_mul_eq {C e : ℝ} (hC : 1 ≤ 2 * C) (he : e ≤ 1) :
    MediumSizedSubsets.c (2 * C) e = 36 / (e / 2 * alpha (4 * C) (e / 2)) := by
  rw [MediumSizedSubsets.c, max_eq_left hC, min_eq_left he, ← mul_assoc]
  norm_num

open LargeSumsetsFromMediumSizedSubsets MediumSizedSubsets in
/-- The constant of Bollobás, Leader and Tiba in Lemma 2.1 is at most
`10 ^ 12 * C ^ 2 / (γ * T) ^ 2`, where `C = moderateSumsetGapConstant (1 + γ) c` and
`T = explicitRemovalConstant γ c`. -/
lemma mediumSubsetConstant_le (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) (hc' : c < 1) :
    mediumSubsetConstant (moderateSumsetGapConstant (1 + γ) c) γ ≤
      10 ^ 12 * moderateSumsetGapConstant (1 + γ) c ^ 2 /
        (γ * explicitRemovalConstant γ c) ^ 2 := by
  set C := moderateSumsetGapConstant (1 + γ) c
  set T := explicitRemovalConstant γ c
  set S := 36 / (ε γ / 2 * alpha (4 * C) (ε γ / 2)) with hS
  have hC₂ := two_le_moderateSumsetGapConstant hγ hγ' hc hc'
  have hT := explicitRemovalConstant_pos (c := c) hγ
  have hS₀ : 0 < S := div_pos (by norm_num) (mul_pos (div_pos (ε_pos hγ) two_pos)
    (alpha_pos (by linarith) (div_pos (ε_pos hγ) two_pos)))
  have hm : (max 1 S + 2 * C + 1) * (γ * T) ≤ 331780 * C := by
    nlinarith [mul_le_mul_of_nonneg_right (max_le_add_of_nonneg zero_le_one hS₀.le)
      (by positivity : (0 : ℝ) ≤ γ * T), mul_sampleConst_le hγ hγ' hc hc',
      mul_explicitRemovalConstant_le_one hγ hγ' hc]
  rw [mediumSubsetConstant,
    c_two_mul_eq (by linarith) (by linarith [ε_le_one_twelfth hγ hγ']), ← hS,
    le_div_iff₀ (by positivity)]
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
