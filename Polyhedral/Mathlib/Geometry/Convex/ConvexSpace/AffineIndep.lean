/-
Copyright (c) 2026 Matt Dupraz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matt Dupraz, John Maar, kilianar, benni078
-/
module

public import Polyhedral.Mathlib.Geometry.Convex.ConvexSpace.Polytope.Basic
public import Mathlib.Data.Finset.Insert
public import Polyhedral.Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FunProp

/-!
# Affine independence in convex spaces

This file defines affine independence of families of points in a convex space. The API follows
`Mathlib.LinearAlgebra.AffineSpace.Independent`.

##  we dntMain definitions

* `Convexity.IsAffineIndep`: a family is affinely independent if its convex-combination
  map is injective.
* `Convexity.IsAffineIndepOn R p s`: the points of a family `p : ι → X` indexed by the elements
  of `s : Set ι` are affinely independent.

-/

@[expose] public section

namespace Convexity

variable {R X ι : Type*}

open ConvexSpace

section Semiring

variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
variable [ConvexSpace R X]
variable (R)

/-- A family of points is affinely independent if its convex-combination map is injective. -/
def IsAffineIndep (p : ι → X) : Prop :=
  Function.Injective (fun w : StdSimplex R ι ↦ iConvexComb w p)

/-- `IsAffineIndepOn R p s` states that the points in the family `p` that are indexed by the
elements of `s` are affinely independent over `R`. -/
def IsAffineIndepOn (p : ι → X) (s : Set ι) : Prop :=
  IsAffineIndep R fun x : s ↦ p x

attribute [fun_prop] IsAffineIndep

/-- A family with at most one point is affinely independent. -/
@[nontriviality]
lemma IsAffineIndep.of_subsingleton [Subsingleton ι] (p : ι → X) : IsAffineIndep R p :=
  fun _ _ _ ↦ Subsingleton.elim _ _

@[simp]
protected lemma IsAffineIndepOn.empty (p : ι → X) : IsAffineIndepOn R p ∅ :=
  .of_subsingleton R _

@[simp]
protected lemma IsAffineIndepOn.singleton (p : ι → X) (i : ι) : IsAffineIndepOn R p {i} :=
  .of_subsingleton R _

variable {R}

/-- An affinely independent family is injective. -/
protected lemma IsAffineIndep.injective {p : ι → X} (hp : IsAffineIndep R p) : p.Injective :=
  fun _ _ h ↦ StdSimplex.single_injective <| hp <| by simp [h]

/-- If a family is affinely independent, so is any subfamily given by composition of an embedding
into the index type with the original family. -/
@[to_fun (attr := fun_prop)]
lemma IsAffineIndep.comp_injective {κ : Type*} {p : ι → X} (hp : IsAffineIndep R p) {f : κ → ι}
    (hf : f.Injective) : IsAffineIndep R (p ∘ f) :=
  fun _ _ h ↦ StdSimplex.map_injective_iff.mpr hf <| hp <| by simpa [Function.comp_def] using h

end Semiring

section LinearOrder

variable [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R]
variable [ConvexSpace R X] [IsCancelConvexSpace R X]

/-- Two points of a cancellative convex space are affinely independent iff they are distinct. -/
@[simp]
lemma isAffineIndep_pair_iff {x y : X} : IsAffineIndep R ![x, y] ↔ x ≠ y := by
  refine ⟨fun h ↦ h.injective.ne Fin.zero_ne_one,
    fun hxy w₁ w₂ h ↦ StdSimplex.ext_fin_two_zero <| by_contra fun hne ↦ hxy ?_⟩
  rw [w₁.eq_duple_fin_two, w₂.eq_duple_fin_two] at h
  exact eq_of_convexCombPair_eq_of_ne hne (by simpa [iConvexComb_duple] using h)

variable (R)

/-- In a cancellative convex space, a family restricted to a pair of indices is affinely
independent iff it is injective on that pair. -/
lemma isAffineIndepOn_pair_iff {p : ι → X} {i j : ι} :
    IsAffineIndepOn R p {i, j} ↔ (p i = p j → i = j) := by
  classical
  refine ⟨fun h ↦ Set.injOn_pair.1 (Set.injOn_iff_injective.2 h.injective), fun hp ↦ ?_⟩
  obtain rfl | hij := eq_or_ne i j
  · rw [Set.pair_eq_singleton]; exact .singleton ..
  have he : (fun z : ({i, j} : Set ι) ↦ p z) =
      ![p i, p j] ∘ fun z ↦ if z.val = i then 0 else 1 := by
    ext ⟨z, rfl | rfl⟩ <;> simp [hij.symm]
  rw [IsAffineIndepOn, he]
  have hinj : (fun z : ({i, j} : Set ι) ↦ p z).Injective := (Set.injOn_pair.2 hp).injective
  exact (isAffineIndep_pair_iff.mpr (mt hp hij)).comp_injective (he ▸ hinj).of_comp

/-- In a cancellative convex space, two points are affinely independent as a set. Note that the
set is a singleton if `x = y`. -/
lemma IsAffineIndepOn.pair (x y : X) : IsAffineIndepOn R id {x, y} := by
  obtain rfl | hxy := eq_or_ne x y
  · simp
  · exact (isAffineIndepOn_pair_iff R).mpr (by simp)

/-- Two distinct points of a cancellative convex space are affinely independent. -/
alias ⟨_, IsAffineIndep.of_ne⟩ := isAffineIndep_pair_iff

end LinearOrder

end Convexity
