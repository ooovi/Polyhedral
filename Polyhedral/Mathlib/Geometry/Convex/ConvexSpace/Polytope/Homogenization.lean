/-
Copyright (c) 2026 Olivia Röhrig, Martin Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Martin Winter, Olivia Röhrig
-/
module

public import Polyhedral.Mathlib.Geometry.Convex.ConvexSpace.Polytope.Basic
public import Polyhedral.Mathlib.Geometry.Convex.ConvexSpace.Set.Homogenization

import Polyhedral.Mathlib.Geometry.Convex.ConvexSpace.Homogenization

/-! This file proves results about the relation between polytopes and FG cones via
homogenization. -/

public section

variable {R V W A : Type*}

open Convexity Affine IsHomogenization

section Ring

variable [Ring R] [PartialOrder R] [IsStrictOrderedRing R]
variable [AddCommGroup V] [Module R V]
variable [AddCommGroup W] [Module R W] [ConvexSpace R W]
variable [AddTorsor V A] [ConvexSpace R A] [IsAffineConvexSpace R V A]

variable [IsModuleConvexSpace R W]

variable (ℋ : IsHomogenization R A W)

open PointedCone

namespace Convexity

/-- The homogenization of a polytope is a finitely generated cone. -/
theorem IsPolytope.homogenize_fg {C : Set A} (hCfg : IsPolytope R C) :
    (homogenize ℋ C).FG := by
  obtain ⟨t, rfl⟩ := hCfg.exists_finset_convexHull
  use t.map ⟨_, ℋ.ofPoint_injective⟩
  simp only [Finset.coe_map, Function.Embedding.coeFn_mk, homogenize,
    PointedCone.hull]
  rw [ℋ.ofPoint.isAffineMap.image_convexHull t]
  exact (PointedCone.hull_convexHull (ℋ.ofPoint '' t)).symm

/-- A convex set is a polytope iff its homogenization is a finitely generated cone. -/
theorem isPolytope_iff_homogenize_fg {C : Set A} (hC : IsConvexSet R C) :
    IsPolytope R C ↔ (homogenize ℋ C).FG := by classical
  refine ⟨IsPolytope.homogenize_fg _, fun hfg ↦ ?_⟩
  -- get cone generators that lie in the embedding of A
  obtain ⟨g, hg, hs⟩ := homogenize_fg_ofPoint_range hfg
  -- show the un-embedded generators generate C
  have hC' : C = convexHull R (ℋ.ofPoint ⁻¹' (g : Set W)) := by
    apply le_antisymm
    · intro x hx
      rw [← preimage_hull_eq_convexHull_preimage hs]
      simp only [hg, homogenize]
      exact Submodule.mem_span_of_mem <| Set.mem_image_of_mem ℋ.ofPoint hx
    · apply hC.convexHull_subset_iff.mpr
      intro x hx
      simp only [Set.mem_preimage, SetLike.mem_coe] at hx
      have := Set.mem_preimage.mpr <| Submodule.mem_span_of_mem (R := Nonneg R) hx
      simp_rw [hg, homogenize] at this
      rw [preimage_hull_eq_convexHull_preimage (Set.image_subset_range ℋ.ofPoint C)] at this
      rw [← hC.convexHull_eq_self]
      simpa [hC.convexHull_eq_self, Set.preimage_image_eq _ ℋ.ofPoint_injective]
  rw [hC']
  exact IsPolytope.convexHull_of_finite (g.finite_toSet.preimage ℋ.ofPoint_injective.injOn)

end Convexity

end Ring

section Field

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable [AddCommGroup V] [Module 𝕜 V]
variable [AddCommGroup W] [Module 𝕜 W] [ConvexSpace 𝕜 W]
variable [AddTorsor V A] [ConvexSpace 𝕜 A] [IsAffineConvexSpace 𝕜 V A]

variable [IsModuleConvexSpace 𝕜 W]

variable {ℋ : IsHomogenization 𝕜 A W}

open Pointwise Submodule in
/-- Dehomogenizing a finitely generated positive cone yields a polytope. -/
theorem PointedCone.FG.dehomogenize_isPolytope {C : PointedCone 𝕜 W} (h : C.FG)
    (hc : C ≤ ℋ.weight.positive) : IsPolytope 𝕜 (Convexity.dehomogenize ℋ C : Set A) := by
  rw [isPolytope_iff_homogenize_fg ℋ (dehomogenize_isConvexSet ℋ C)]
  simpa [homogenize_dehomogenize_of_le_positive hc]

@[deprecated (since := "2026-12-11")]
alias FG.dehomogenize_isPolytope := PointedCone.FG.dehomogenize_isPolytope

end Field
