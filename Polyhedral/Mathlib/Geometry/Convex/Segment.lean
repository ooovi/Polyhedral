/-
Copyright (c) 2026 Olivia Röhrig. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Röhrig
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.Geometry.Convex.Hull
public import Mathlib.Geometry.Convex.Segment

import Polyhedral.Mathlib.Geometry.Convex.Hull

/-!
# Segments and convex hulls

## Main results

* `Convexity.convexHull_pair_eq_Icc`: the convex hull of two points is the segment between them.
-/

public section

namespace Convexity

section Semiring

variable {R X : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] [ConvexSpace R X]

variable (R) in
/-- The convex hull of two points is the segment between them. -/
@[simp]
lemma convexHull_pair_eq_Icc (x y : X) : convexHull R {x, y} = Icc R x y := by
  refine Set.Subset.antisymm ?_ <| (Icc_subset_iff_mem_of_isConvexSet .convexHull x y).2 <|
    Set.pair_subset_iff.1 subset_convexHull_self
  rw [← Matrix.range_cons_cons_empty x y ![], convexHull_range, Set.range_subset_iff]
  exact fun w ↦ w.eq_duple_fin_two ▸ by simp [iConvexComb_duple, convexCombPair_mem_Icc]

variable (R) in
/-- A segment is a convex set. -/
protected lemma IsConvexSet.Icc (x y : X) : IsConvexSet R (Icc R x y) :=
  convexHull_pair_eq_Icc R x y ▸ .convexHull

end Semiring

section DivisionRing

variable {𝕜} [DivisionRing 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- In a linearly ordered division ring, the convex hull of a nonempty finite set is the segment
between its minimum and maximum. -/
lemma convexHull_eq_Icc_min'_max' (s : Finset 𝕜) (hs : s.Nonempty) :
    convexHull 𝕜 (s : Set 𝕜) = Icc 𝕜 (s.min' hs) (s.max' hs) := by
  refine (convexHull_min (fun x hx ↦ ?_) (isConvexSet_Icc 𝕜 _ _)).antisymm <|
    convexHull_pair_eq_Icc 𝕜 (s.min' hs) (s.max' hs) ▸
      convexHull_mono (Set.pair_subset (s.min'_mem hs) (s.max'_mem hs))
  suffices h : ∀ a b : 𝕜, a ≤ x → x ≤ b → x ∈ Icc 𝕜 a b from
    h _ _ (s.min'_le x hx) (s.le_max' x hx)
  intro a b hax hxb
  obtain rfl | hab := (hax.trans hxb).eq_or_lt
  · exact le_antisymm hxb hax ▸ left_mem_Icc 𝕜 x x
  have hba := sub_pos.2 hab
  refine ⟨1 - (x - a) / (b - a), (x - a) / (b - a),
    sub_nonneg.2 <| div_le_one_of_le₀ (sub_le_sub_right hxb a) hba.le,
    div_nonneg (sub_nonneg.2 hax) hba.le, sub_add_cancel _ _, ?_⟩
  simp [convexCombPair_eq_sum, sub_mul, sub_add_eq_add_sub, add_sub_assoc, ← mul_sub, hba.ne']

end DivisionRing

end Convexity
