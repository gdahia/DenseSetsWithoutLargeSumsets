/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Probability.Distributions.SetBernoulli
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Aesop.Main

/-!
# The binomial random subset

For a set `Ω` and `p ∈ [0, 1]`, the `p`-random subset of `Ω` contains each element of `Ω`
independently with probability `p`. This file defines its distribution as a measure on finsets and
computes the probability that it contains, or is equal to, a given finite set.

## Main definitions

* `binomialFinsetSubset Ω p`: the distribution of the `p`-random subset of `Ω`.

## Main statements

* `binomialFinsetSubset_real_eq_image`: for finite `Ω`, the `p`-random subset of `Ω` lies in a
  family of finsets with the same probability as a random set with distribution `setBernoulli Ω p`
  lies in its image.
* `binomialFinsetSubset_real_superset_nat`: the `p`-random subset of a finite set `Ω ⊆ ℕ` contains a
  given finite set `T` with probability at most `p ^ |T|`.
* `binomialFinsetSubset_real_singleton_nat_of_subset`: the `p`-random subset of a finite set `Ω ⊆ ℕ`
  is equal to a given `T ⊆ Ω` with probability `p ^ |T| * (1 - p) ^ (|Ω| - |T|)`.
-/

public section

open scoped BigOperators ENNReal

namespace DenseSetsWithoutLargeSumsets

open MeasureTheory ProbabilityTheory Finset

noncomputable section

/-- The distribution of the `p`-random subset of `Ω`, as a measure on finsets. It is the image of
`ProbabilityTheory.setBernoulli Ω p` under the map that sends a finite set to itself and an infinite
set to `∅`. -/
noncomputable def binomialFinsetSubset {α : Type*} (Ω : Set α) (p : unitInterval) :
    Measure (Finset α) := by
  classical
  exact (ProbabilityTheory.setBernoulli Ω p).map fun S ↦
    if hS : S.Finite then hS.toFinset else ∅

instance instIsFiniteMeasureBinomialFinsetSubset {α : Type*} (Ω : Set α) (p : unitInterval) :
    IsFiniteMeasure (binomialFinsetSubset Ω p) := by
  classical
  rw [binomialFinsetSubset]
  infer_instance

/-- A random set with distribution `setBernoulli Ω p` contains a given finite set `T ⊆ Ω` with
probability `p ^ |T|`. -/
private lemma setBernoulli_real_superset {α : Type*} [Countable α] {Ω T : Set α} (p : unitInterval)
    (hTΩ : T ⊆ Ω) (hT : T.Finite) :
    (ProbabilityTheory.setBernoulli Ω p).real {S : Set α | T ⊆ S} = p ^ T.ncard := by
  lift T to Finset α using hT
  have hmem (i : T) : (i : α) ∈ Ω := hTΩ i.property
  have hcyl : (fun q : α → Prop ↦ {i | q i}) ⁻¹' {S | ↑T ⊆ S} =
      cylinder T ({fun _ ↦ True} : Set (T → Prop)) := by
    ext q
    simp [mem_cylinder, Set.subset_def, funext_iff]
  rw [measureReal_def, setBernoulli_apply', hcyl, Measure.infinitePi_cylinder _ (by simp),
    Measure.pi_singleton]
  simp [bernoulliMeasure_def, hmem]

open scoped Classical in
private lemma measurable_dite_toFinset {α : Type*} [Countable α] :
    Measurable fun S : Set α ↦ if hS : S.Finite then hS.toFinset else ∅ := by
  have h : (fun S : Set α ↦ ((if hS : S.Finite then hS.toFinset else ∅ : Finset α) : Set α)) =
      fun S ↦ if S.Finite then S else ∅ := by
    ext S : 1
    split <;> simp
  rw [measurable_finset_iff_measurable_set, h]
  exact .ite .setOfPred_finite measurable_id measurable_const

/-- For finite `Ω`, the `p`-random subset of `Ω` lies in a family `A` of finsets with the same
probability as a random set with distribution `setBernoulli Ω p` lies in `A`. -/
lemma binomialFinsetSubset_real_eq_image {Ω : Set ℕ} (hΩ : Ω.Finite) (p : unitInterval)
    (A : Set (Finset ℕ)) :
    (binomialFinsetSubset Ω p).real A = (setBernoulli Ω p).real ((↑) '' A) := by
  rw [binomialFinsetSubset, map_measureReal_apply measurable_dite_toFinset
    A.to_countable.measurableSet]
  apply measureReal_congr
  filter_upwards [setBernoulli_ae_subset] with S hS
  have hfin := hΩ.subset hS
  refine ⟨fun h ↦ ⟨hfin.toFinset, by simpa [hfin] using h, hfin.coe_toFinset⟩, ?_⟩
  rintro ⟨T, hT, rfl⟩
  simpa using hT

/-- The `p`-random subset of a finite set `Ω ⊆ ℕ` contains a given finite set `T` with probability
at most `p ^ |T|`. -/
lemma binomialFinsetSubset_real_superset_nat {Ω : Set ℕ} (p : unitInterval) (hΩ : Ω.Finite)
    {T : Finset ℕ} :
    (binomialFinsetSubset Ω p).real {S : Finset ℕ | T ⊆ S} ≤ p ^ #T := by
  rw [binomialFinsetSubset_real_eq_image hΩ]
  by_cases hTΩ : (T : Set ℕ) ⊆ Ω
  · rw [← Set.ncard_coe_finset, ← setBernoulli_real_superset p hTΩ T.finite_toSet]
    refine measureReal_mono ?_
    rintro _ ⟨S, hS, rfl⟩
    simpa using hS
  · refine le_of_eq_of_le ?_ (pow_nonneg (unitInterval.nonneg p) _)
    rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
    filter_upwards [setBernoulli_ae_subset] with S hSΩ
    rintro ⟨S', hS', rfl⟩
    exact hTΩ ((coe_subset.2 hS').trans hSΩ)

/-- The `p`-random subset of a finite set `Ω ⊆ ℕ` is equal to a given `T ⊆ Ω` with probability
`p ^ |T| * (1 - p) ^ (|Ω| - |T|)`. -/
lemma binomialFinsetSubset_real_singleton_nat_of_subset {Ω : Set ℕ} (p : unitInterval)
    (hΩ : Ω.Finite) {T : Finset ℕ} (hTΩ : (T : Set ℕ) ⊆ Ω) :
    (binomialFinsetSubset Ω p).real ({T} : Set (Finset ℕ)) =
      p ^ #T * (1 - p) ^ (Ω.ncard - #T) := by
  rw [binomialFinsetSubset_real_eq_image hΩ, Set.image_singleton,
    setBernoulli_real_singleton p hTΩ hΩ, Set.ncard_sdiff' hTΩ hΩ, Set.ncard_coe_finset]

end

end DenseSetsWithoutLargeSumsets
