/-
Copyright (c) 2026 Moritz Firsching, Olivia Röhrig, Martin Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Firsching, Olivia Röhrig, Martin Winter
-/
module

public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Polyhedral.Mathlib.Geometry.Convex.Cone.Pointed.Lineal

import Polyhedral.Mathlib.Geometry.Convex.Cone.Pointed.Finite.Face.Basic
import Polyhedral.Mathlib.Geometry.Convex.ConvexSpace.Polytope.Face
import Polyhedral.Mathlib.Geometry.Convex.ConvexSpace.Polytope.Homogenization
import Polyhedral.Mathlib.Geometry.Convex.ConvexSpace.Set.Face.Homogenization

/-!
# Krein-Milman theorem for finitely generated cones

Every salient finitely generated cone is spanned by its rays, that is, by the finite set of its
1-dimensional faces.

## Main statements

* `PointedCone.FG.exists_finset_hull_isFaceOf_hull_singleton` (Krein-Milman): a salient FG cone
  is the conic hull of finitely many vectors, each spanning a face of the cone.

## Implementation notes

The proof slices the cone with an affine hyperplane `g = 1`, where `g` is strictly positive on
the nonzero elements of the cone (`PointedCone.FG.exists_le_positive`). This
dehomogenizes the cone to a polytope, to which the Krein-Milman theorem for polytopes
(`Convexity.exists_finset_convexHull_isFaceOf_singleton`) applies; the vertices are then
homogenized back to rays.
-/

@[expose] public section

namespace PointedCone

variable {R M : Type*}

section Field

variable [Field R] [LinearOrder R] [IsOrderedRing R]
variable [AddCommGroup M] [Module R M]

variable {C : PointedCone R M}

open Affine Convexity in
/-- Krein-Milman theorem: every finitely generated cone is spanned by its rays, that is,
by the finite set of its 1-dimensional faces. -/
theorem FG.exists_finset_hull_isFaceOf_hull_singleton (hfg : C.FG) (hsal : C.Salient) :
    ∃ s : Finset M, hull R s = C ∧ ∀ x ∈ s, (R ∙₊ x).IsFaceOf C := by
  classical
  obtain rfl | hC0 := eq_or_ne C ⊥
  · exact ⟨∅, by simp⟩
  -- a linear functional that is positive on all nonzero elements of `C`
  obtain ⟨g, hgC⟩ := hfg.salient_iff_exists_le_positive.mp hsal
  -- the weight-one slice of `C` is nonempty
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC0
  have hgx : 0 < g x := hgC hx hx0
  have : Nonempty (AffineSubspace.comap g.toAffineMap {1}) := ⟨⟨(g x)⁻¹ • x, by simp [hgx.ne']⟩⟩
  -- view `C` as the homogenization of its weight-one slice
  let ℋ : IsHomogenization R (AffineSubspace.comap g.toAffineMap {1}) M :=
    .ofWeightNeZero fun h ↦ by simp [h] at hgx
  let : ConvexSpace R M := .ofModule
  let : ConvexSpace R (AffineSubspace.comap g.toAffineMap {1}) := .ofAddTorsor
  have hgℋ : C ≤ ℋ.weight.positive := by simpa [ℋ] using hgC
  have hhom : homogenize ℋ (Convexity.dehomogenize ℋ C) = C :=
    homogenize_dehomogenize_of_le_positive hgℋ
  -- the slice is a polytope; apply the Krein-Milman theorem for polytopes
  obtain ⟨s, hs, hsf⟩ := exists_finset_convexHull_isFaceOf_singleton <|
    hfg.dehomogenize_isPolytope hgℋ
  -- the homogenized vertices span `C`, and each spans a face of `C`
  refine ⟨s.image ℋ.ofPoint, ?_, Finset.forall_mem_image.mpr fun p hp ↦ ?_⟩
  · rw [Finset.coe_image, hull_image_ofPoint_eq_homogenize_convexHull, hs, hhom]
  · simpa [← homogenize_singleton, hhom] using
      ℋ.homogenize_isFaceOf (dehomogenize_isConvexSet ℋ C) (hsf p hp)

@[deprecated (since := "2026-12-11")]
alias FG.krein_milman := FG.exists_finset_hull_isFaceOf_hull_singleton

end Field

end PointedCone
