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

/-- Construct a polytope from a finite set of generators. -/
lemma of_finset {P : Set X} (t : Finset X) (h : convexHull R (t : Set X) = P) :
    IsPolytope R P :=
  h ▸ convexHull_of_finite t.finite_toSet

/-- Construct a polytope from a finite set of generators. -/
lemma of_finite {P : Set X} {t : Set X} (ht : t.Finite) (h : convexHull R t = P) :
    IsPolytope R P :=
  h ▸ convexHull_of_finite ht

variable [ConvexSpace R Y] {f : X → Y}

/-- The product of two polytopes is a polytope. -/
protected lemma prod {P₁ : Set X} {P₂ : Set Y} (hP₁ : IsPolytope R P₁) (hP₂ : IsPolytope R P₂) :
    IsPolytope R (P₁ ×ˢ P₂) := by classical
  obtain ⟨v₁, rfl⟩ := hP₁.exists_finset_convexHull
  obtain ⟨v₂, rfl⟩ := hP₂.exists_finset_convexHull
  apply of_finset (v₁ ×ˢ v₂)
  rw [Finset.coe_product, convexHull_prod]

end Semiring

section Field

variable [Field R] [PartialOrder R] [IsStrictOrderedRing R]
variable [ConvexSpace R X]
variable [AddCommGroup V] [Module R V]
variable [AddTorsor V X]

variable {P P₁ P₂ : Set X}

protected theorem inter (hP₁ : IsPolytope R P₁) (hP₂ : IsPolytope R P₂) :
    IsPolytope R (P₁ ∩ P₂) := by
  -- TODO:
  -- * homogenize to a cone
  -- * use that the homogenization is FG
  -- * use orderIso structure
  sorry

protected theorem sInter {s : Set (Set X)} (hs : s.Finite) (hs' : s.Nonempty)
    (h : ∀ P ∈ s, IsPolytope R P) : IsPolytope R (⋂₀ s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp at hs'
  | insert _ _ h' =>
    rename Set (Set X) => t
    simp only [Set.mem_insert_iff, forall_eq_or_imp, Set.sInter_insert] at ⊢ h
    by_cases htt : t.Nonempty
    · exact IsPolytope.inter h.1 (h' htt h.2)
    · rw [Set.not_nonempty_iff_eq_empty] at htt
      simp [htt, h.1]

protected theorem iInter {s : Set (Set X)} (hs : s.Finite) (hs' : s.Nonempty)
    (h : ∀ P ∈ s, IsPolytope R P) : IsPolytope R (⋂ P ∈ s, P) := by
  rw [← Set.sInter_eq_biInter]
  exact IsPolytope.sInter hs hs' h

end Field

end IsPolytope

end Convexity
