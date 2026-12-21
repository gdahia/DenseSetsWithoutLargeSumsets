/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.Basic
import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.Thresholds
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Lemma

/-!
# The model of `[n]` in `ZMod q`

For `n > smallSumsetSizeThreshold C γ` we fix a prime `q` with `2 * n ≤ q ≤ 4 * n` and a map
`ℕ → ZMod q` that is a Freiman isomorphism of order `2` on `[n]`. We also record that such `n` and
every `δ` with `n ^ (-smallSumsetDensityExponent C γ) < δ < 1` satisfy `1 < n`, `0 < δ` and
`0 < pairCardThreshold (3 + γ) n δ`.

## Main definitions

* `zmodModelQ`: the prime `q`.
* `zmodModelEmbedding`: the map `ℕ → ZMod q`.

## Main statements

* `zmodModelEmbedding_iso`: `zmodModelEmbedding` is a Freiman isomorphism of order `2` from `[n]`
  onto its image.
* `pairCardThreshold_le_density_log_of_lower_density`: if `δ ≤ 1 - c`, then
  `pairCardThreshold (3 + γ) n δ ≤ densityCoefficient (3 + γ) c * log n`.
-/

public section

namespace DenseSetsWithoutLargeSumsets

open Nat hiding div_pos
open scoped Pointwise

noncomputable section

private lemma natCast_zmod_inj {q a b : ℕ} (ha : a < q) (hb : b < q) :
    (a : ZMod q) = b ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- For `n > 0` there is a prime `q` with `2 * n ≤ q ≤ 4 * n` for which the cast `ℕ → ZMod q` is a
Freiman isomorphism of order `2` from `[n]` to its image. -/
private lemma exists_zmod_model {n : ℕ} (hn : 0 < n) :
    ∃ q : ℕ, Nat.Prime q ∧ 2 * n ≤ q ∧ q ≤ 4 * n ∧ ∃ ψ : ℕ → ZMod q, IsAddFreimanIso 2 (interval n)
      (ψ '' (interval n)) ψ := by
  obtain ⟨q, hq, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * n) (by grind)
  refine ⟨q, hq, hq_gt.le, by grind, fun x ↦ (x : ZMod q), ?_⟩
  rw [isAddFreimanIso_two]
  simp only [interval, Finset.coe_Icc, Set.mem_Icc]
  constructor
  · apply Set.InjOn.bijOn_image
    intro a ha b hb hab
    exact (natCast_zmod_inj (by grind) (by grind)).1 hab
  · intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂
    exact_mod_cast natCast_zmod_inj (a := a₁ + b₁) (b := a₂ + b₂) (by grind) (by grind)

/-- A prime `q` with `2 * n ≤ q ≤ 4 * n` such that `[n]` is Freiman isomorphic of order `2` to a
subset of `ZMod q`. -/
def zmodModelQ {γ C : ℝ} {n : ℕ} (hn : smallSumsetSizeThreshold C γ < n) : ℕ :=
  Classical.choose (exists_zmod_model (pos_of_smallSumsetSizeThreshold_lt hn))

private lemma zmodModelQ_spec {γ C : ℝ} {n : ℕ} (hn : smallSumsetSizeThreshold C γ < n) :
    Nat.Prime (zmodModelQ hn) ∧ 2 * n ≤ zmodModelQ hn ∧
      zmodModelQ hn ≤ 4 * n ∧
        ∃ ψ : ℕ → ZMod (zmodModelQ hn),
          IsAddFreimanIso 2 (interval n) (ψ '' (interval n)) ψ :=
  Classical.choose_spec (exists_zmod_model (pos_of_smallSumsetSizeThreshold_lt hn))

lemma zmodModelQ_prime {γ C : ℝ} {n : ℕ} (hn : smallSumsetSizeThreshold C γ < n) :
    Nat.Prime (zmodModelQ hn) :=
  have ⟨h, _⟩ := zmodModelQ_spec hn
  h

lemma two_mul_le_zmodModelQ {γ C : ℝ} {n : ℕ} (hn : smallSumsetSizeThreshold C γ < n) :
    2 * n ≤ zmodModelQ hn :=
  have ⟨_, h, _⟩ := zmodModelQ_spec hn
  h

lemma zmodModelQ_le_four_mul {γ C : ℝ} {n : ℕ} (hn : smallSumsetSizeThreshold C γ < n) :
    zmodModelQ hn ≤ 4 * n :=
  have ⟨_, _, h, _⟩ := zmodModelQ_spec hn
  h

private lemma exists_isAddFreimanIso_zmodModelQ {γ C : ℝ} {n : ℕ}
    (hn : smallSumsetSizeThreshold C γ < n) :
    ∃ ψ : ℕ → ZMod (zmodModelQ hn),
      IsAddFreimanIso 2 (interval n) (ψ '' (interval n)) ψ := by
  obtain ⟨-, -, -, h⟩ := zmodModelQ_spec hn
  exact h

/-- A map `ℕ → ZMod q`, with `q = zmodModelQ hn`, that is a Freiman isomorphism of order `2` from
`[n]` onto its image. -/
def zmodModelEmbedding {γ C : ℝ} {n : ℕ} (hn : smallSumsetSizeThreshold C γ < n) :
    ℕ → ZMod (zmodModelQ hn) :=
  Classical.choose (exists_isAddFreimanIso_zmodModelQ hn)

/-- The map `zmodModelEmbedding` is a Freiman isomorphism of order `2` from `[n]` onto its image. -/
lemma zmodModelEmbedding_iso {γ C : ℝ} {n : ℕ} (hn : smallSumsetSizeThreshold C γ < n) :
    IsAddFreimanIso 2 (interval n) (zmodModelEmbedding hn '' (interval n))
      (zmodModelEmbedding hn) :=
  Classical.choose_spec (exists_isAddFreimanIso_zmodModelQ hn)

private lemma two_lt_nat_of_smallSumsetSizeThreshold_lt {C γ : ℝ} {n : ℕ}
    (hn : smallSumsetSizeThreshold C γ < n) : 2 < n :=
  mod_cast (two_le_smallSumsetSizeThreshold C γ).trans_lt hn

lemma one_lt_nat_of_smallSumsetSizeThreshold_lt {C γ : ℝ} {n : ℕ}
    (hn : smallSumsetSizeThreshold C γ < n) :
    1 < n :=
  one_lt_two.trans (two_lt_nat_of_smallSumsetSizeThreshold_lt hn)

lemma unitInterval_pos_of_density_lower {C γ : ℝ} {n : ℕ} {δ : unitInterval}
    (hn : smallSumsetSizeThreshold C γ < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) :
    0 < (δ : ℝ) :=
  (Real.rpow_pos_of_pos (cast_pos_of_smallSumsetSizeThreshold_lt hn) _).trans hδ_lower

lemma pairCardThreshold_pos_of_lower_density {γ C : ℝ} {n : ℕ} {δ : unitInterval} (hγ_pos : 0 < γ)
    (hn : smallSumsetSizeThreshold C γ < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : (δ : ℝ) < 1) :
    0 < pairCardThreshold (3 + γ) n δ :=
  pairCardThreshold_pos_of_density (by linarith) (unitInterval_pos_of_density_lower hn hδ_lower)
    hδ_upper (one_lt_nat_of_smallSumsetSizeThreshold_lt hn)

/-- If `n ^ (-smallSumsetDensityExponent C γ) < δ ≤ 1 - c`, then
`pairCardThreshold (3 + γ) n δ ≤ densityCoefficient (3 + γ) c * log n`. -/
lemma pairCardThreshold_le_density_log_of_lower_density {γ C c : ℝ} {n : ℕ} {δ : unitInterval}
    (hγ_pos : 0 < γ) (hc_pos : 0 < c) (hn : smallSumsetSizeThreshold C γ < n)
    (hδ_lower : n ^ (-smallSumsetDensityExponent C γ) < (δ : ℝ)) (hδ_upper : δ ≤ 1 - c) :
    (pairCardThreshold (3 + γ) n δ) ≤
      densityCoefficient (3 + γ) c * Real.log (n : ℝ) :=
  pairCardThreshold_le_densityCoefficient_mul_log (by linarith) hc_pos
    (two_lt_nat_of_smallSumsetSizeThreshold_lt hn).le (unitInterval_pos_of_density_lower hn
      hδ_lower)
    hδ_upper

end

end DenseSetsWithoutLargeSumsets
