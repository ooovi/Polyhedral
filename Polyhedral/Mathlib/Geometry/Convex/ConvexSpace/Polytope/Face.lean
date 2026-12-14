/-
Copyright (c) 2026 Moritz Firsching, Olivia Röhrig, Martin Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Firsching, Martin Winter, Olivia Röhrig
-/
module

public import Polyhedral.Mathlib.Geometry.Convex.ConvexSpace.Polytope.Lattice
public import Polyhedral.Mathlib.Geometry.Convex.ConvexSpace.Set.Face.Lattice

import Polyhedral.Mathlib.Geometry.Convex.Cone.Pointed.Finite.Face.Grade
import Polyhedral.Mathlib.Geometry.Convex.ConvexSpace.Polytope.Homogenization
import Polyhedral.Mathlib.Geometry.Convex.ConvexSpace.Set.Face.Homogenization

/-! This file proves results about faces of polytopes. -/

public section

variable {R V A X : Type*}

open Convexity IsConvexSet Affine

namespace Convexity

section DivisionSemiring

variable [DivisionSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
variable [ConvexSpace R X] [IsCancelConvexSpace R X]

variable {P : Set X}

open Finset in
/-- Krein-Milman theorem for polytopes: every polytope is the convex hull of its vertices,
that is, of the finite set of points whose singletons are faces. -/
theorem exists_finset_convexHull_isFaceOf_singleton (hP : IsPolytope R P) :
    ∃ s : Finset X, convexHull R s = P ∧ ∀ x ∈ s, IsFaceOf R {x} P := by
  classical
  suffices h : ∀ t : Finset X, ∀ P : Set X, convexHull R t = P →
      ∃ s : Finset X, convexHull R s = P ∧ ∀ x ∈ s, IsFaceOf R {x} P by
    obtain ⟨t, ht⟩ := hP.exists_finset_convexHull
    exact h t P ht
  intro t
  induction t using Finset.strongInduction with
  | _ t ih =>
    intro P hP
    by_cases hex : ∃ x ∈ t, x ∈ convexHull R (t.erase x)
    · -- a redundant generator can be dropped and the induction hypothesis applies
      obtain ⟨x, hxt, hx⟩ := hex
      refine ih (t.erase x) (erase_ssubset hxt) P ?_
      rw [← hP]
      refine subset_antisymm (convexHull_mono (coe_subset.mpr (erase_subset x t))) ?_
      refine IsConvexSet.convexHull.convexHull_subset_iff.mpr ?_
      intro y hy
      rcases eq_or_ne y x with rfl | hne
      · exact hx
      · exact subset_convexHull_self (mem_coe.mpr (mem_erase.mpr ⟨hne, hy⟩))
    · -- otherwise every generator is a vertex
      push Not at hex
      refine ⟨t, hP, fun x hxt => ?_⟩
      have h := IsFaceOf.singleton_convexHull_insert (hex x hxt)
      rwa [← coe_insert, insert_erase hxt, hP] at h

alias krein_milman := exists_finset_convexHull_isFaceOf_singleton

end DivisionSemiring

section Field

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable [AddCommGroup V] [Module R V]
variable [AddTorsor V A] [ConvexSpace R A] [IsAffineConvexSpace R V A]

variable {C F : Set A}

include V in
/-- Faces of polytopes are polytopes. -/
theorem IsPolytope.face_isPolytope (hC : IsPolytope R C) (hF : IsFaceOf R F C) :
    IsPolytope R (F : Set A) := by
  let : ConvexSpace R (Homogenization R A) := ConvexSpace.ofModule
  have homF := (IsHomogenization.canonical R A).homogenize_isFaceOf hC.isConvexSet hF
  have := PointedCone.IsFaceOf.fg (IsPolytope.homogenize_fg _ hC) homF
  convert this.dehomogenize_isPolytope (fun _ a b ↦ weight_pos_of_mem_homogenize a b)
  rw [dehomogenize_homogenize _  hF.isConvexSet]

open ConvexSet

include V in
instance {P : Polytope R A} : CoeOut (Face (P : ConvexSet R A)) (Polytope R A) where
  coe F := ⟨_, IsPolytope.face_isPolytope P.isPolytope F.isFaceOf⟩

include V in
/-- The face lattice of a polytope as a graded order with grading given by the dimensions of
homogenization cones.

This is private since it does not yet have the correct grading (off-by-one).
-/
private noncomputable instance Polytope.faceHomogenizationGradeOrder (P : Polytope R A) :
    GradeOrder ℕ (Face (P : ConvexSet R A)) := by
  let : ConvexSpace R (Homogenization R A) := ConvexSpace.ofModule
  let ℋ := IsHomogenization.canonical R A
  have : (homogenize _ (P : ConvexSet R A)).FG := IsPolytope.homogenize_fg ℋ P.isPolytope
  let := PointedCone.FG.gradeOrder_finrank this
  refine GradeOrder.liftRight _ (face_homogenizeIso ℋ P).strictMono ?_
  exact fun x y ↦ (apply_covBy_apply_iff _).mpr

end Field

end Convexity
