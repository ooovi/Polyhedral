/-
Copyright (c) 2026 Matt Dupraz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matt Dupraz, John Maar, kilianar, benni078
-/
module

public import Mathlib.LinearAlgebra.Dimension.Basic
public import Polyhedral.Mathlib.Geometry.Convex.ConvexSpace.AffineIndep

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Polyhedral.Mathlib.Geometry.Convex.ConvexSpace.Set.Order

/-!
# Simplices in convex spaces

This file defines simplices as convex hulls of finite affinely independent sets.

## Main definitions

* `Convexity.IsSimplex`: a set is a simplex if it is the convex hull of a finite affinely
  independent set.

## Main results

* `Convexity.IsSimplex.isPolytope`: every simplex is a polytope.
* `Convexity.IsSimplex.subsingleton`: a set with at most one point is a simplex.
* `Convexity.IsSimplex.convexHull_pair`: in a cancellative convex space, the convex hull of two
  points is a simplex.
-/

@[expose] public section

namespace Convexity

variable {R X : Type*}

section Semiring

variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
variable [ConvexSpace R X]
variable (R)

/-- A simplex is the convex hull of a finite affinely independent set. -/
def IsSimplex (P : Set X) : Prop :=
  ∃ t : Finset X, IsAffineIndepOn R id (t : Set X) ∧ P = convexHull R t

variable {R}

/-- The convex hull of an affinely independent finite set is a simplex. -/
lemma IsAffineIndepOn.isSimplex_convexHull {t : Set X} (ht : t.Finite)
    (h : IsAffineIndepOn R id t) : IsSimplex R (convexHull R t) :=
  ⟨ht.toFinset, by simpa using h, by simp⟩

namespace IsSimplex

/-- Every simplex is a polytope. -/
lemma isPolytope {P : Set X} (hP : IsSimplex R P) : IsPolytope R P :=
  hP.imp fun _ ht ↦ ht.2

/-- Every simplex is a convex set. -/
lemma isConvexSet {P : Set X} (hP : IsSimplex R P) : IsConvexSet R P :=
  hP.isPolytope.isConvexSet

/-- The convex hull of a simplex is the simplex itself. -/
lemma convexHull_eq_self {P : Set X} (hP : IsSimplex R P) :
    convexHull R P = P := hP.isConvexSet.convexHull_eq_self

variable (R X)

/-- The empty set is a simplex. -/
@[simp] protected lemma empty : IsSimplex R (∅ : Set X) :=
  ⟨∅, by simp⟩

variable {X}

/-- A singleton is a simplex. -/
@[simp] protected lemma singleton (x : X) : IsSimplex R {x} :=
  ⟨{x}, by simp⟩

/-- A set with at most one point is a simplex. -/
lemma of_subsingleton {P : Set X} (hP : P.Subsingleton) : IsSimplex R P :=
  hP.induction_on (by simp) (by simp)

end IsSimplex

end Semiring

section LinearOrder

section Semiring

variable [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R]
variable [ConvexSpace R X] [IsCancelConvexSpace R X]

variable (R) in
/-- In a cancellative convex space, the convex hull of two points is a simplex. -/
lemma IsSimplex.convexHull_pair (x y : X) : IsSimplex R (convexHull R {x, y}) :=
  IsAffineIndepOn.isSimplex_convexHull (Set.toFinite {x, y}) (IsAffineIndepOn.pair R x y)

end Semiring

section DivisionRing

variable {𝕜 V} [DivisionRing 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable [AddCommGroup V] [Module 𝕜 V] [ConvexSpace 𝕜 V] [IsModuleConvexSpace 𝕜 V]

/-- In a module of rank at most one, every polytope is a simplex. -/
lemma IsPolytope.isSimplex_of_rank_le_one {P : Set V} (hP : IsPolytope 𝕜 P)
    (h : Module.rank 𝕜 V ≤ 1) : IsSimplex 𝕜 P := by
  obtain ⟨t, rfl⟩ := hP
  obtain ⟨v, hv⟩ := rank_le_one_iff.mp h
  choose c hc using hv
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have hg : IsAffineMap 𝕜 (· • v : 𝕜 → V) := .linearMap (.toSpanSingleton 𝕜 V v)
  have := congr_arg ((· • v) '' ·) <| (t.image c).convexHull_eq_convexHull_min'_max' (ht.image c)
  simp only [Finset.coe_image, hg.image_convexHull, Set.image_image, hc, Set.image_id',
    Set.image_pair] at this
  exact this ▸ IsSimplex.convexHull_pair (R := 𝕜) ..

end DivisionRing

end LinearOrder

end Convexity
