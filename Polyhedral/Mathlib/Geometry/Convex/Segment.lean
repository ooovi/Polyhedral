/-
Copyright (c) 2026 Olivia Röhrig. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Röhrig
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.Geometry.Convex.Hull
public import Mathlib.Geometry.Convex.Segment

import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Polyhedral.Mathlib.Geometry.Convex.Hull
import Mathlib.Tactic.Positivity

/-!
# Segments and convex hulls

## Main results

* `Convexity.convexHull_pair_eq_Icc`: the convex hull of two points is the segment between them.
* `exists_convexCombPair_convexCombPair_eq`: medial law for convex combinations.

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
  refine (convexHull_min (fun x hx ↦ ?_) (IsConvexSet.Icc 𝕜 _ _)).antisymm <|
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

section Pair
variable {R M : Type*}
variable [DivisionSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [ConvexSpace R M]

/-- Medial law for convex combinations: `(x₁ ∘ y₁) ∘ (x₂ ∘ y₂) = u ∘ v` for some `u ∈ [x₁, x₂]` and
`v ∈ [y₁, y₂]`, where the outer weights are `a * a₁ + b * a₂` and `a * b₁ + b * b₂`.

See `convexCombPair_convexCombPair_convexCombPair_comm` for explicit `u` and `v`. -/
theorem exists_convexCombPair_convexCombPair_eq {a b a₁ b₁ a₂ b₂ : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (hab₁ : a₁ + b₁ = 1)
    (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) (hab₂ : a₂ + b₂ = 1) (x₁ x₂ y₁ y₂ : M) :
    ∃ u ∈ Icc R x₁ x₂, ∃ v ∈ Icc R y₁ y₂,
      convexCombPair a b ha hb hab (convexCombPair a₁ b₁ ha₁ hb₁ hab₁ x₁ y₁)
        (convexCombPair a₂ b₂ ha₂ hb₂ hab₂ x₂ y₂) =
      convexCombPair (a * a₁ + b * a₂) (a * b₁ + b * b₂) (by positivity) (by positivity)
        (by simp [add_add_add_comm, ← mul_add, hab₁, hab₂, hab]) u v := by
  have normalize (p q : R) (hp : 0 ≤ p) (hq : 0 ≤ q) :
      ∃ c d : R, ∃ (_ : 0 ≤ c) (_ : 0 ≤ d) (_ : c + d = 1), p = (p + q) * c := by
    rcases eq_or_ne (p + q) 0 with h | h
    · obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg hp hq).1 h
      exact ⟨1, 0, by simp⟩
    · have hpq := inv_nonneg.2 (add_nonneg hp hq)
      exact ⟨_, _, mul_nonneg hpq hp, mul_nonneg hpq hq, by rw [← mul_add, inv_mul_cancel₀ h],
        (mul_inv_cancel_left₀ h p).symm⟩
  obtain ⟨c, d, hc, hd, hcd, H⟩ := normalize _ _ (mul_nonneg ha ha₁) (mul_nonneg hb ha₂)
  obtain ⟨c', d', hc', hd', hcd', H'⟩ := normalize _ _ (mul_nonneg ha hb₁) (mul_nonneg hb hb₂)
  exact ⟨_, convexCombPair_mem_Icc hc hd hcd, _, convexCombPair_mem_Icc hc' hd' hcd',
    convexCombPair_convexCombPair_convexCombPair_comm (H := H) (H' := H') ..⟩

/-- Medial law for segments: if `z₁ ∈ [x₁, y₁]`, `z₂ ∈ [x₂, y₂]` and `z ∈ [z₁, z₂]`, then
`z ∈ [u, v]` for some `u ∈ [x₁, x₂]` and `v ∈ [y₁, y₂]`. -/
lemma exists_mem_Icc_of_mem_Icc_Icc {x₁ x₂ y₁ y₂ z₁ z₂ z : M}
    (hz₁ : z₁ ∈ Icc R x₁ y₁) (hz₂ : z₂ ∈ Icc R x₂ y₂) (hz : z ∈ Icc R z₁ z₂) :
    ∃ u ∈ Icc R x₁ x₂, ∃ v ∈ Icc R y₁ y₂, z ∈ Icc R u v := by
  obtain ⟨_, _, ha₁, hb₁, hab₁, rfl⟩ := hz₁
  obtain ⟨_, _, ha₂, hb₂, hab₂, rfl⟩ := hz₂
  obtain ⟨_, _, ha, hb, hab, rfl⟩ := hz
  obtain ⟨u, hu, v, hv, h⟩ :=
    exists_convexCombPair_convexCombPair_eq ha hb hab ha₁ hb₁ hab₁ ha₂ hb₂ hab₂ x₁ x₂ y₁ y₂
  exact ⟨u, hu, v, hv, h ▸ ⟨_, _, _, _, _, rfl⟩⟩

/-- Medial law for half-open segments: if `z₁ ∈ [x₁, y₁)`, `z₂ ∈ [x₂, y₂]` and `z ∈ [z₁, z₂)`, then
`z ∈ [u, v)` for some `u ∈ [x₁, x₂]` and `v ∈ [y₁, y₂]`. -/
lemma exists_mem_Ico_of_mem_Ico_Icc {x₁ x₂ y₁ y₂ z₁ z₂ z : M}
    (hz₁ : z₁ ∈ Ico R x₁ y₁) (hz₂ : z₂ ∈ Icc R x₂ y₂) (hz : z ∈ Ico R z₁ z₂) :
    ∃ u ∈ Icc R x₁ x₂, ∃ v ∈ Icc R y₁ y₂, z ∈ Ico R u v := by
  obtain ⟨_, _, ha₁, hb₁, hab₁, rfl⟩ := hz₁
  obtain ⟨_, _, ha₂, hb₂, hab₂, rfl⟩ := hz₂
  obtain ⟨_, _, ha, hb, hab, rfl⟩ := hz
  obtain ⟨u, hu, v, hv, h⟩ := exists_convexCombPair_convexCombPair_eq ha.le hb hab ha₁.le hb₁ hab₁
    ha₂ hb₂ hab₂ x₁ x₂ y₁ y₂
  exact ⟨u, hu, v, hv, h ▸ ⟨_, _, by positivity, by positivity, _, rfl⟩⟩

/-- Medial law for open segments: if `z₁ ∈ (x₁, y₁)`, `z₂ ∈ [x₂, y₂]` and `z ∈ [z₁, z₂)`, then
`z ∈ (u, v)` for some `u ∈ [x₁, x₂]` and `v ∈ [y₁, y₂]`. -/
lemma exists_mem_Ioo_of_mem_Ioo_Icc {x₁ x₂ y₁ y₂ z₁ z₂ z : M}
    (hz₁ : z₁ ∈ Ioo R x₁ y₁) (hz₂ : z₂ ∈ Icc R x₂ y₂) (hz : z ∈ Ico R z₁ z₂) :
    ∃ u ∈ Icc R x₁ x₂, ∃ v ∈ Icc R y₁ y₂, z ∈ Ioo R u v := by
  obtain ⟨_, _, ha₁, hb₁, hab₁, rfl⟩ := hz₁
  obtain ⟨_, _, ha₂, hb₂, hab₂, rfl⟩ := hz₂
  obtain ⟨_, _, ha, hb, hab, rfl⟩ := hz
  obtain ⟨u, hu, v, hv, h⟩ := exists_convexCombPair_convexCombPair_eq ha.le hb hab ha₁.le hb₁.le
    hab₁ ha₂ hb₂ hab₂ x₁ x₂ y₁ y₂
  exact ⟨u, hu, v, hv, h ▸ ⟨_, _, by positivity, by positivity, _, rfl⟩⟩

end Pair

end Convexity
