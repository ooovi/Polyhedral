/-
Copyright (c) 2026 Martin Winter, Olivia Röhrig. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Martin Winter, Olivia Röhrig
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.AffineSpace
public import Polyhedral.Mathlib.Geometry.Convex.ConvexSpace.Polytope.Basic

import Polyhedral.Mathlib.Geometry.Convex.Cone.Pointed.Finite.MinkowskiWeyl
import Polyhedral.Mathlib.Geometry.Convex.ConvexSpace.Polytope.Homogenization

/-!
# Intersections of polytopes

We show that finite intersections of polytopes are polytopes.

## Main statements

* `Convexity.IsPolytope.inter`: the intersection of two polytopes is a polytope.
* `Convexity.IsPolytope.sInter`: the intersection of a finite nonempty set of polytopes is a
  polytope.
* `Convexity.IsPolytope.biInter`: the same, written as a bounded indexed intersection.
-/

public section

namespace Convexity

open Affine

variable {𝕜 V A : Type*}
variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable [AddCommGroup V] [Module 𝕜 V]
variable [AffineSpace V A] [ConvexSpace 𝕜 A] [IsAffineConvexSpace 𝕜 V A]

variable {P₁ P₂ : Set A}

include V

/- TODO: generalize to division rings once `PointedCone.inf_fg` is proven over `DivisionRing`. -/
/-- The intersection of two polytopes is a polytope. -/
protected theorem IsPolytope.inter (hP₁ : IsPolytope 𝕜 P₁) (hP₂ : IsPolytope 𝕜 P₂) :
    IsPolytope 𝕜 (P₁ ∩ P₂) := by
  let : ConvexSpace 𝕜 (Homogenization 𝕜 A) := .ofModule
  let ℋ := IsHomogenization.canonical 𝕜 A
  simpa [hP₁.isConvexSet, hP₂.isConvexSet] using
    (PointedCone.inf_fg (hP₁.homogenize_fg ℋ) (hP₂.homogenize_fg ℋ)).dehomogenize_isPolytope
      (inf_le_left.trans <| homogenize_le_weight_positive ℋ P₁)

/-- The intersection of a finite nonempty set of polytopes is a polytope. -/
protected theorem IsPolytope.sInter {s : Set (Set A)} (hs : s.Finite) (hs' : s.Nonempty)
    (h : ∀ P ∈ s, IsPolytope 𝕜 P) : IsPolytope 𝕜 (⋂₀ s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp at hs'
  | @insert P t _ _ ih =>
    simp only [Set.mem_insert_iff, forall_eq_or_imp, Set.sInter_insert] at ⊢ h
    obtain rfl | htt := t.eq_empty_or_nonempty
    · simpa using h.1
    · exact h.1.inter (ih htt h.2)

/-- The intersection `⋂ P ∈ s, P` over a finite nonempty set `s` of polytopes is a polytope. -/
protected theorem IsPolytope.biInter {s : Set (Set A)} (hs : s.Finite) (hs' : s.Nonempty)
    (h : ∀ P ∈ s, IsPolytope 𝕜 P) : IsPolytope 𝕜 (⋂ P ∈ s, P) :=
  Set.sInter_eq_biInter (s := s) ▸ IsPolytope.sInter hs hs' h

end Convexity
