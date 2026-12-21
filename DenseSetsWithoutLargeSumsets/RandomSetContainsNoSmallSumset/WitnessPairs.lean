/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import DenseSetsWithoutLargeSumsets.Combinatorics.Additive.ProperGAP
public import DenseSetsWithoutLargeSumsets.RandomSetContainsNoSmallSumset.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Progressions and pairs of small subsets

The union bound of Section 2 of *Dense sets without large sumsets* (Dahia, Marciano, Souza) runs
over the proper generalized arithmetic progressions `P` of `ZMod q` and over the pairs `(A', B')` of
small subsets of the preimage of `P` in `[n]` with a large sumset. Here `A'` and `B'` are the sets
of size about `√k` given by Theorem 2 of Bollobás, Leader and Tiba. This file defines these families
and bounds the number of pairs.

## Main definitions

* `zmodGAPPreimageContainer n ψ P`: the elements of `[n]` that `ψ` maps into `P`.
* `smallWitnessPairs Q k C γ`: the pairs of subsets of `Q`, as sets of integers, of size at most
  `mediumSubsetConstant C γ * √k`.
* `dimSmallWitnessPairs Q D k C γ`: the pairs `(A', B')` in `smallWitnessPairs Q k C γ` with
  `|A' + B'| ≥ (1 - 3 * ε γ) * D * k`, for `D ≥ 1`.
* `witnessPairSumsetIsSubset p S`: the sumset of the pair `p` is contained in `S`.
* `properGAPsZModUpToDim D s hq`: the proper progressions of dimension at most `D` with at most `s`
  points in `ZMod q`.

## Main statements

* `card_zmodGAPPreimageContainer_le`: if `ψ` is injective on `[n]`, then
  `zmodGAPPreimageContainer n ψ P` has at most `|P|` elements.
* `card_dimSmallWitnessPairs_le`: with `m = ⌈mediumSubsetConstant C γ * √k⌉₊`, there are at most
  `((m + 1) * (|Q| + 1) ^ m) ^ 2` pairs in `dimSmallWitnessPairs Q D k C γ`.
-/

public section

namespace DenseSetsWithoutLargeSumsets

open Finset ChangFreimanRuzsa
open scoped Pointwise

noncomputable section

/-- The elements of `[n]` that `ψ` maps into the progression `P`. -/
@[expose] def zmodGAPPreimageContainer {q : ℕ} (n : ℕ) (ψ : ℕ → ZMod q) (P : GAP (ZMod q)) :
    Finset ℕ :=
  (interval n).filter fun x ↦ ψ x ∈ P.toFinset

lemma card_zmodGAPPreimageContainer_le {q n : ℕ} {ψ : ℕ → ZMod q} (P : GAP (ZMod q))
    (hψinj : Set.InjOn ψ (interval n : Set ℕ)) :
    #(zmodGAPPreimageContainer n ψ P) ≤ #P.toFinset := by
  rw [zmodGAPPreimageContainer,
    ← card_image_of_injOn (hψinj.mono (coe_subset.2 (filter_subset _ _)))]
  exact card_le_card (image_subset_iff.2 fun x hx ↦ (mem_filter.1 hx).2)

lemma natCastImage_mono {A B : Finset ℕ} (hAB : A ⊆ B) :
    natCastImage A ⊆ natCastImage B :=
  image_subset_image hAB

lemma natCastImage_filter_mem_eq_of_subset {A : Finset ℕ} {T : Finset ℤ} (hT : T ⊆ natCastImage A) :
    natCastImage (A.filter fun a ↦ (a : ℤ) ∈ T) = T := by
  ext z
  constructor
  · intro hz
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hz
    obtain ⟨-, haT⟩ := mem_filter.1 ha
    exact haT
  · intro hz
    obtain ⟨a, ha, rfl⟩ := mem_image.1 (hT hz)
    exact mem_image.2 ⟨a, mem_filter.2 ⟨ha, hz⟩, rfl⟩

lemma natCastImage_add_subset {A B S : Finset ℕ} {A' B' : Finset ℤ} (hA' : A' ⊆ natCastImage A)
    (hB' : B' ⊆ natCastImage B) (hAB : A + B ⊆ S) :
    A' + B' ⊆ natCastImage S := by
  grw [add_subset_add hA' hB']
  rw [← natCastImage_add]
  exact natCastImage_mono hAB

/-- The pairs `(A', B')` of sets of integers that are images of subsets of `P` and have at most
`mediumSubsetConstant C γ * √k` elements each. -/
@[expose] def smallWitnessPairs (P : Finset ℕ) (k : ℕ) (C γ : ℝ) :
    Finset (Finset ℤ × Finset ℤ) :=
  ((natCastImage P).powerset ×ˢ (natCastImage P).powerset).filter fun (A, B) ↦
    #A ≤ mediumSubsetConstant C γ * Real.sqrt k ∧ #B ≤ mediumSubsetConstant C γ * Real.sqrt k

/-- The pairs `(A', B')` in `smallWitnessPairs P k C γ` with `|A' + B'| ≥ (1 - 3 * ε γ) * D * k`,
where `D ≥ 1`. For `D = 0` the family is empty. -/
@[expose] def dimSmallWitnessPairs (P : Finset ℕ) (D k : ℕ) (C γ : ℝ) :
    Finset (Finset ℤ × Finset ℤ) := by
  classical
  exact (smallWitnessPairs P k C γ).filter fun (A, B) ↦
    1 ≤ D ∧ (1 - 3 * ε γ) * D * k ≤ #(A + B)

/-- The sumset of the pair `p` of sets of integers is contained in the image of `S`. -/
@[expose] def witnessPairSumsetIsSubset : Finset ℤ × Finset ℤ → Finset ℕ → Prop
  | (A, B), S => A + B ⊆ natCastImage S

/-- The proper progressions of dimension at most `D` with at most `s` points in `ZMod q`. -/
@[expose] def properGAPsZModUpToDim {q : ℕ} (D s : ℕ) (hq : 0 < q) :
    Finset (GAP (ZMod q)) := by
  classical
  exact (Finset.range (D + 1)).biUnion fun d ↦ properGAPsZModOfDim d s hq

lemma mem_properGAPsZModUpToDim {q D s : ℕ} (hq : 0 < q) {P : GAP (ZMod q)} :
    P ∈ properGAPsZModUpToDim D s hq ↔ P.Proper 1 ∧ P.dim ≤ D ∧ #P.toFinset ≤ s := by
  simp only [properGAPsZModUpToDim, mem_biUnion, mem_range, mem_properGAPsZModOfDim]
  grind

private lemma card_powerset_filter_card_le {α : Type*} (U : Finset α) (M : ℕ) :
    #(U.powerset.filter fun A ↦ #A ≤ M) ≤ (M + 1) * (#U + 1) ^ M := by
  classical
  have hsub : (U.powerset.filter fun A ↦ #A ≤ M) ⊆ (range (M + 1)).biUnion U.powersetCard := by
    intro A hA
    obtain ⟨hAU, hAM⟩ := mem_filter.1 hA
    exact mem_biUnion.2 ⟨#A, by grind, mem_powersetCard.2 ⟨mem_powerset.1 hAU, rfl⟩⟩
  grw [card_le_card hsub, card_biUnion_le]
  grw [sum_le_sum (g := fun _ ↦ (#U + 1) ^ M) ?_]
  · simp
  intro i hi
  rw [card_powersetCard]
  exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ _) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (mem_range_succ_iff.1 hi)))

/-- With `m = ⌈mediumSubsetConstant C γ * √k⌉₊`, there are at most `((m + 1) * (|P| + 1) ^ m) ^ 2`
pairs in `dimSmallWitnessPairs P D k C γ`. -/
lemma card_dimSmallWitnessPairs_le (P : Finset ℕ) (D k : ℕ) (C γ : ℝ) :
    #(dimSmallWitnessPairs P D k C γ) ≤
      (((⌈mediumSubsetConstant C γ * Real.sqrt k⌉₊ + 1) *
          (#(natCastImage P) + 1) ^
            ⌈mediumSubsetConstant C γ * Real.sqrt k⌉₊) *
        ((⌈mediumSubsetConstant C γ * Real.sqrt k⌉₊ + 1) *
          (#(natCastImage P) + 1) ^
            ⌈mediumSubsetConstant C γ * Real.sqrt k⌉₊)) := by
  classical
  grw [card_le_card (t :=
    ((natCastImage P).powerset.filter fun A ↦
      #A ≤ ⌈mediumSubsetConstant C γ * Real.sqrt (k : ℝ)⌉₊) ×ˢ
    ((natCastImage P).powerset.filter fun A ↦
      #A ≤ ⌈mediumSubsetConstant C γ * Real.sqrt (k : ℝ)⌉₊)) ?_]
  swap
  · rintro ⟨A, B⟩ hp
    rw [dimSmallWitnessPairs, mem_filter, smallWitnessPairs, mem_filter, mem_product] at hp
    obtain ⟨⟨⟨hA, hB⟩, h₁, h₂⟩, -⟩ := hp
    rw [mem_product, mem_filter, mem_filter]
    exact ⟨⟨hA, Nat.cast_le.1 (h₁.trans (Nat.le_ceil _))⟩,
      ⟨hB, Nat.cast_le.1 (h₂.trans (Nat.le_ceil _))⟩⟩
  · rw [card_product]
    exact Nat.mul_le_mul (card_powerset_filter_card_le _ _) (card_powerset_filter_card_le _ _)

end

end DenseSetsWithoutLargeSumsets
