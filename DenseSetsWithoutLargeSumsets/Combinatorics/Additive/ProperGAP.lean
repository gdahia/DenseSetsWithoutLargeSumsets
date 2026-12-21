/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ChangFreimanRuzsa.GAP.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The number of proper generalized arithmetic progressions in `ZMod q`

A generalized arithmetic progression `P : GAP (ZMod q)` is determined by its origin, its steps and
the bounds on its coefficients. If `P` is proper (`P.Proper 1`), a bound is less than the number of
points of `P`. This bounds the number of proper progressions of given dimension and size.

## Main definitions

* `properGAPsZModOfDim d s hq`: the proper progressions of dimension `d` with at most `s` points in
  `ZMod q`.

## Main statements

* `card_properGAPsZModOfDim_le`: there are at most `q ^ (d + 1) * s ^ d` of them.
-/

public section

namespace DenseSetsWithoutLargeSumsets

open Finset

noncomputable section

/-- A progression of dimension `0` has one point. -/
lemma card_toFinset_eq_one_of_dim_eq_zero {G : Type*} [DecidableEq G] [AddCommGroup G] {P : GAP G}
    (hdim : P.dim = 0) : #P.toFinset = 1 := by
  refine le_antisymm ?_ (card_pos.2 P.nonempty)
  grw [P.card_le_size]
  apply le_of_eq
  apply prod_eq_one
  intro i _
  exact absurd hdim i.pos.ne'

private lemma bound_lt_card_toFinset {G : Type*} [DecidableEq G] [AddCommGroup G] {P : GAP G}
    (hP : P.Proper 1) (i : Fin P.dim) : P.bound i < #P.toFinset := by
  rw [GAP.card_eq_size hP]
  exact single_le_prod (f := fun j ↦ P.bound j + 1) (fun _ _ ↦ Nat.le_add_left _ _) (mem_univ i)

/-- The proper progressions of dimension `d` with at most `s` points in `ZMod q`, as a set. -/
private def properGAPsZModOfDimSet (q d : ℕ) (s : ℝ) : Set (GAP (ZMod q)) :=
  {P : GAP (ZMod q) | P.Proper 1 ∧ P.dim = d ∧ #P.toFinset ≤ s}

/-- The data that determine a proper progression of dimension `d` with at most `s` points: the
origin, the steps, and the bounds on the coefficients. -/
private abbrev GapCode (q d s : ℕ) : Type :=
  (ZMod q) × (Fin d → ZMod q) × (Fin d → Fin s)

private def gapOfCode {q d s : ℕ} : GapCode q d s → GAP (ZMod q)
  | (origin, step, bound) =>
    { dim := d, origin := origin, step := step, bound := fun i ↦ bound i }

private lemma properGAPsZModOfDimSet_subset_range (q d s : ℕ) :
    properGAPsZModOfDimSet q d s ⊆ Set.range (gapOfCode (q := q) (d := d) (s := s)) := by
  rintro ⟨⟨m, origin, hom, body⟩, step, bound, hhom, hbody⟩ ⟨hP, rfl, hcard⟩
  change Fin m → ZMod q at step
  change Fin m → ℕ at bound
  have hhom' : hom = GAP.stepsHom step := hhom
  have hbody' : body = ConvexBody.box bound := hbody
  subst hhom' hbody'
  exact ⟨(origin, step, fun i ↦
    ⟨bound i, (bound_lt_card_toFinset hP i).trans_le (mod_cast hcard)⟩), rfl⟩

private lemma properGAPsZModOfDimSet_finite {q : ℕ} (d s : ℕ) (hq : 0 < q) :
    (properGAPsZModOfDimSet q d s).Finite := by
  have : NeZero q := ⟨hq.ne'⟩
  exact (Set.finite_range _).subset (properGAPsZModOfDimSet_subset_range q d s)

/-- The proper progressions of dimension `d` with at most `s` points in `ZMod q`. -/
def properGAPsZModOfDim {q : ℕ} (d s : ℕ) (hq : 0 < q) : Finset (GAP (ZMod q)) :=
  (properGAPsZModOfDimSet_finite d s hq).toFinset

lemma mem_properGAPsZModOfDim {q d s : ℕ} (hq : 0 < q) {P : GAP (ZMod q)} :
    P ∈ properGAPsZModOfDim d s hq ↔ P.Proper 1 ∧ P.dim = d ∧ #P.toFinset ≤ s := by
  simp [properGAPsZModOfDim, properGAPsZModOfDimSet]

private lemma card_gapCode {q d s : ℕ} [NeZero q] :
    Fintype.card (GapCode q d s) = q ^ (d + 1) * s ^ d := by
  simp [GapCode, Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, pow_succ,
    mul_assoc, mul_comm]

/-- There are at most `q ^ (d + 1) * s ^ d` proper progressions of dimension `d` with at most `s`
points in `ZMod q`. -/
lemma card_properGAPsZModOfDim_le {q d s : ℕ} (hq : 0 < q) :
    #(properGAPsZModOfDim d s hq) ≤ q ^ (d + 1) * s ^ d := by
  have : NeZero q := ⟨hq.ne'⟩
  classical
  grw [card_le_card (t := univ.image (gapOfCode (q := q) (d := d) (s := s))) ?_]
  · exact card_image_le.trans_eq card_gapCode
  · intro P hP
    rw [properGAPsZModOfDim, Set.Finite.mem_toFinset] at hP
    simpa using properGAPsZModOfDimSet_subset_range q d s hP

end

end DenseSetsWithoutLargeSumsets
