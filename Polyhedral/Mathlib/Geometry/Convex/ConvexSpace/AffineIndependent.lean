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

/-!
# Affine independence in convex spaces

This file defines affine independence of families of points in a convex space. The API follows
`Mathlib.LinearAlgebra.AffineSpace.Independent`.

##  we dntMain definitions

* `Convexity.IsAffineIndependent`: a family is affinely independent if its convex-combination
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
def IsAffineIndependent (p : ι → X) : Prop :=
  Function.Injective (fun w : StdSimplex R ι ↦ iConvexComb w p)

/-- `IsAffineIndepOn R p s` states that the points in the family `p` that are indexed by the
elements of `s` are affinely independent over `R`. -/
def IsAffineIndepOn (p : ι → X) (s : Set ι) : Prop :=
  IsAffineIndependent R fun x : s ↦ p x

/-- A family with at most one point is affinely independent. -/
lemma isAffineIndependent_of_subsingleton [Subsingleton ι] (p : ι → X) :
    IsAffineIndependent R p :=
  fun _ _ _ ↦ Subsingleton.elim _ _

@[simp]
lemma isAffineIndepOn_empty (p : ι → X) : IsAffineIndepOn R p ∅ :=
  isAffineIndependent_of_subsingleton R _

@[simp]
lemma IsAffineIndepOn.singleton (p : ι → X) (i : ι) : IsAffineIndepOn R p {i} :=
  isAffineIndependent_of_subsingleton R _

variable {R}

/-- An affinely independent family is injective. -/
protected lemma IsAffineIndependent.injective {p : ι → X} (hp : IsAffineIndependent R p) :
    p.Injective :=
  fun _ _ h ↦ StdSimplex.single_injective <| hp <| by simp [h]

/-- If a family is affinely independent, so is any subfamily given by composition of an embedding
into the index type with the original family. -/
lemma IsAffineIndependent.comp_embedding {κ : Type*} (f : κ ↪ ι) {p : ι → X}
    (hp : IsAffineIndependent R p) : IsAffineIndependent R (p ∘ f) := fun _ _ h ↦
  StdSimplex.map_injective f.injective <| hp <| by simpa [Function.comp_def] using h

end Semiring

section LinearOrder

variable [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R]
variable [ConvexSpace R X] [IsCancelConvexSpace R X]

/-- Two points of a cancellative convex space are affinely independent iff they are distinct. -/
lemma isAffineIndependent_pair_iff {x y : X} : IsAffineIndependent R ![x, y] ↔ x ≠ y := by
  refine ⟨fun h ↦ h.injective.ne Fin.zero_ne_one,
    fun hxy w₁ w₂ h ↦ StdSimplex.ext_fin_two_zero <| by_contra fun hne ↦ hxy ?_⟩
  rw [w₁.eq_duple_fin_two, w₂.eq_duple_fin_two] at h
  exact eq_of_convexCombPair_eq_of_ne hne (by simpa [iConvexComb_duple] using h)

variable (R)

/-- In a cancellative convex space, a family restricted to two distinct indices is affinely
independent iff the two points are distinct. -/
lemma isAffineIndepOn_pair_iff {p : ι → X} {i j : ι} (hij : i ≠ j) :
    IsAffineIndepOn R p {i, j} ↔ p i ≠ p j := by
  refine ⟨fun h ↦ h.injective.ne (a₁ := ⟨i, by simp⟩) (a₂ := ⟨j, by simp⟩) (by simpa), ?_⟩
  intro hp
  classical
  have he : (fun z : ({i, j} : Set ι) ↦ p z) =
      ![p i, p j] ∘ fun z ↦ if z.val = i then 0 else 1 := by
    ext ⟨z, rfl | rfl⟩ <;> simp [hij.symm]
  rw [IsAffineIndepOn, he]
  have hinj : (fun z : ({i, j} : Set ι) ↦ p z).Injective :=
    (Set.injOn_pair.2 (absurd · hp)).injective
  exact (isAffineIndependent_pair_iff.mpr hp).comp_embedding ⟨_, (he ▸ hinj).of_comp⟩

/-- In a cancellative convex space, two points are affinely independent as a set. Note that the
set is a singleton if `x = y`. -/
lemma isAffineIndepOn_pair (x y : X) : IsAffineIndepOn R id {x, y} := by
  obtain rfl | hxy := eq_or_ne x y
  · simp
  · exact (isAffineIndepOn_pair_iff R hxy).mpr hxy

/-- Two distinct points of a cancellative convex space are affinely independent. -/
lemma isAffineIndependent_of_ne {x y : X} (h : x ≠ y) : IsAffineIndependent R ![x, y] :=
  isAffineIndependent_pair_iff.mpr h

end LinearOrder

end Convexity
