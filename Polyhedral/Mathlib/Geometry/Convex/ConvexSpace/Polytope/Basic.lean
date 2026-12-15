/-
Copyright (c) 2026 Martin Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Martin Winter, Olivia Röhrig
-/
module

public import Mathlib.Geometry.Convex.Polytope.Basic
public import Polyhedral.Mathlib.Geometry.Convex.ConvexSpace.Set.Hull

import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Geometry.Convex.ConvexSpace.AffineSpace
import Mathlib.Algebra.Group.Pointwise.Finset.Scalar

/-! This file introduces `IsPolytope` and proves basic properties about convex polytopes. -/

@[expose] public section

noncomputable section

namespace Convexity

variable {R X Y V A : Type*}

open ConvexSpace IsPolytope

namespace IsPolytope

section Semiring

variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
variable [ConvexSpace R X]

variable {P : Set X}

variable [ConvexSpace R Y] {f : X → Y}

/-- The product of two polytopes is a polytope. -/
protected lemma prod {P₁ : Set X} {P₂ : Set Y} (hP₁ : IsPolytope R P₁) (hP₂ : IsPolytope R P₂) :
    IsPolytope R (P₁ ×ˢ P₂) := by classical
  obtain ⟨v₁, rfl⟩ := hP₁.exists_finset_convexHull
  obtain ⟨v₂, rfl⟩ := hP₂.exists_finset_convexHull
  rw [← convexHull_prod, ← Finset.coe_product]
  exact convexHull_of_finite (Finset.finite_toSet _)

end Semiring

end IsPolytope

end Convexity
