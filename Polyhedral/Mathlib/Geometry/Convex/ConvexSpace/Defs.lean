/-
Copyright (c) 2026 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Polyhedral.Mathlib.Data.Finsupp.Basic

/-!
# Missing lemmas about convex spaces

This file contains material destined for `Mathlib/Geometry/Convex/ConvexSpace/Defs.lean`.
-/

public section

namespace Convexity

attribute [simp] StdSimplex.nonneg

namespace StdSimplex

variable {R X Y : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]

/-- A standard simplex on `Fin 2` is determined by its two weights. -/
lemma eq_duple_fin_two (w : StdSimplex R (Fin 2)) :
    w = .duple 0 1 (w.weights_nonneg 0) (w.weights_nonneg 1) w.total_fin_two :=
  ext <| Finsupp.ext <| Fin.forall_fin_two.mpr ⟨by simp, by simp⟩

/-- A standard simplex on `Fin 2` is determined by its weight at `0`. -/
lemma ext_fin_two_zero {w₁ w₂ : StdSimplex R (Fin 2)} (h : w₁.weights 0 = w₂.weights 0) : w₁ = w₂ :=
  ext <| Finsupp.ext <| Fin.forall_fin_two.mpr
    ⟨h, add_left_cancel <| by rw [total_fin_two, h, total_fin_two]⟩

/-- A standard simplex on `Fin 2` is determined by its weight at `1`. -/
lemma ext_fin_two_one {w₁ w₂ : StdSimplex R (Fin 2)} (h : w₁.weights 1 = w₂.weights 1) : w₁ = w₂ :=
  ext <| Finsupp.ext <| Fin.forall_fin_two.mpr
    ⟨add_right_cancel <| by rw [total_fin_two, h, total_fin_two], h⟩

/-- Injective maps of index types correspond to injective maps of standard simplices. -/
@[simp]
lemma map_injective_iff {f : X → Y} : (StdSimplex.map (R := R) f).Injective ↔ f.Injective where
  mp hf x y hxy := by
    have h : single x = single y := hf <| ext <| by simp [map, Finsupp.mapDomain_single, hxy]
    exact Finsupp.single_left_injective one_ne_zero congr(weights $h)
  mpr hf _ _ h := ext <| Finsupp.mapDomain_injective hf congr(weights $h)

end StdSimplex

section iConvexComb
variable {R M I : Type*}
variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] [ConvexSpace R M]

/-- Evaluating convex combinations is affine in the weights. -/
@[fun_prop]
lemma isAffineMap_sConvexComb :
    IsAffineMap R (sConvexComb : StdSimplex R M → M) :=
  ⟨sConvexComb_sConvexComb⟩

/-- Taking convex combinations of a fixed family of points is affine in the weights. -/
@[fun_prop]
lemma isAffineMap_iConvexComb {f : I → M} :
    IsAffineMap R (fun w : StdSimplex R I ↦ iConvexComb w f) :=
  isAffineMap_sConvexComb.comp (StdSimplex.isAffineMap_map R f)

lemma iConvexComb_duple (i j : I) (a b : R) (ha hb hab) (x : I → M) :
    iConvexComb (.duple i j ha hb hab) x = convexCombPair a b ha hb hab (x i) (x j) := by
  simp [iConvexComb, convexCombPair]

end iConvexComb

/-- Medial law for binary convex combinations: `(x₁ ∘ y₁) ∘ (x₂ ∘ y₂) = (x₁ ∘ x₂) ∘ (y₁ ∘ y₂)`.
The outer weights on the right are `a * a₁ + b * a₂` and `a * b₁ + b * b₂`; the inner weights
`(c, d)` and `(c', d')` are any convex weights with `a * a₁ = (a * a₁ + b * a₂) * c` and
`a * b₁ = (a * b₁ + b * b₂) * c'`, i.e. `(a * a₁, b * a₂)` and `(a * b₁, b * b₂)` normalized.
Over a field, `c = a * a₁ / (a * a₁ + b * a₂)` works.

See `exists_convexCombPair_convexCombPair_eq` for a version that chooses `c = c'` and `d = d'`. -/
theorem convexCombPair_convexCombPair_convexCombPair_comm {R M : Type*} [Semiring R]
    [PartialOrder R] [IsStrictOrderedRing R] [ConvexSpace R M] {a b a₁ b₁ a₂ b₂ c d c' d' : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (hab₁ : a₁ + b₁ = 1)
    (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) (hab₂ : a₂ + b₂ = 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d = 1) (hc' : 0 ≤ c') (hd' : 0 ≤ d') (hcd' : c' + d' = 1)
    (H : a * a₁ = (a * a₁ + b * a₂) * c) (H' : a * b₁ = (a * b₁ + b * b₂) * c')
    (x₁ y₁ x₂ y₂ : M) :
    convexCombPair a b ha hb hab (convexCombPair a₁ b₁ ha₁ hb₁ hab₁ x₁ y₁)
        (convexCombPair a₂ b₂ ha₂ hb₂ hab₂ x₂ y₂) =
      convexCombPair (a * a₁ + b * a₂) (a * b₁ + b * b₂)
        (add_nonneg (mul_nonneg ha ha₁) (mul_nonneg hb ha₂))
        (add_nonneg (mul_nonneg ha hb₁) (mul_nonneg hb hb₂))
        (by rw [add_add_add_comm, ← mul_add, ← mul_add, hab₁, hab₂, mul_one, mul_one, hab])
        (convexCombPair c d hc hd hcd x₁ x₂) (convexCombPair c' d' hc' hd' hcd' y₁ y₂) := by
  have hd₁ : (a * a₁ + b * a₂) * d = b * a₂ :=
    add_left_cancel (a := (a * a₁ + b * a₂) * c) <| by rw [← mul_add, hcd, mul_one, ← H]
  have hd₂ : (a * b₁ + b * b₂) * d' = b * b₂ :=
    add_left_cancel (a := (a * b₁ + b * b₂) * c') <| by rw [← mul_add, hcd', mul_one, ← H']
  simp only [convexCombPair_def _ _ _ x₁, convexCombPair_def _ _ _ x₂,
    convexCombPair_def _ _ _ y₁, convexCombPair_iConvexComb_iConvexComb]
  congr 1
  ext
  simp [← H, hd₁, ← H', hd₂, add_add_add_comm]

-- PR #43261

section IsCancelConvexSpace

variable {R X Y : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] [ConvexSpace R X]
  [ConvexSpace R Y]

variable (R X) in
/-- A convex space is *cancellative* if a point of positive weight can be cancelled from a convex
combination, namely if two convex combinations which agree except that one puts positive weight on
`x` where the other puts it on `y` are equal, then `x = y`.

Torsion-free modules over linearly ordered scalars are cancellative,
and so are affine spaces over such modules.
See `Convexity.IsCancelConvexSpace.of_module`, `Convexity.IsCancelConvexSpace.of_addTorsor`. -/
class IsCancelConvexSpace : Prop where
  /-- A point of positive weight can be cancelled from a convex combination. -/
  eq_of_sConvexComb {a : R} (ha : 0 < a) {w : X →₀ R} {w₁ w₂ : StdSimplex R X} {x y : X}
    (hw₁ : w₁.weights = .single x a + w) (hw₂ : w₂.weights = .single y a + w)
    (hw : w₁.sConvexComb = w₂.sConvexComb) : x = y

export IsCancelConvexSpace (eq_of_sConvexComb)

section
variable [IsCancelConvexSpace R X] {a b : R} {x y z : X}

open Finsupp

/-- A point of positive weight can be cancelled from a convex combination after mapping it to a
cancellative convex space along an affine map. -/
protected lemma IsAffineMap.eq_of_sConvexComb {f : Y → X} (hf : IsAffineMap R f) {a : R}
    (ha : 0 < a) {w : Y →₀ R} {w₁ w₂ : StdSimplex R Y} {x y : Y}
    (hw₁ : w₁.weights = .single x a + w) (hw₂ : w₂.weights = .single y a + w)
    (h : w₁.sConvexComb = w₂.sConvexComb) : f x = f y :=
  eq_of_sConvexComb (w := w.mapDomain f) (w₁ := w₁.map f) (w₂ := w₂.map f) ha
    (by simp [hw₁, mapDomain_add]) (by simp [hw₂, mapDomain_add])
    (by rw [← hf.map_sConvexComb, ← hf.map_sConvexComb, h])

lemma IsCancelConvexSpace.of_injective {f : Y → X} (hf : IsAffineMap R f) (hfinj : f.Injective) :
    IsCancelConvexSpace R Y where
  eq_of_sConvexComb ha _ _ _ _ _ hw₁ hw₂ h := hfinj <| hf.eq_of_sConvexComb ha hw₁ hw₂ h

/-- A point of positive weight can be cancelled from an indexed convex combination. -/
lemma eq_of_iConvexComb {I : Type*} (w : StdSimplex R I) {i : I} (hi : 0 < w.weights i)
    {f g : I → X} (hfg : ∀ j ≠ i, f j = g j) (h : w.iConvexComb f = w.iConvexComb g) :
    f i = g i := by
  classical
  replace hfg : (w.weights.erase i).mapDomain f = (w.weights.erase i).mapDomain g := by
    congr! 1 with j hj
    simp_all
  refine eq_of_sConvexComb (w := (w.weights.erase i).mapDomain f) (w₁ := w.map f) (w₂ := w.map g)
    hi ?_ ?_ h
  · simp only [StdSimplex.weights_map]
    exact mapDomain_eq_single_add_mapDomain_erase f i
  · simp only [StdSimplex.weights_map]
    rw [mapDomain_eq_single_add_mapDomain_erase g i, hfg]

lemma convexCombPair_left_injective ⦃a b : R⦄ (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) (y : X) :
    Function.Injective fun x ↦ convexCombPair a b ha.le hb hab x y := fun x₁ x₂ h ↦
  eq_of_sConvexComb (w := .single y b) (w₁ := .duple x₁ y ha.le hb hab)
    (w₂ := .duple x₂ y ha.le hb hab) ha (by simp) (by simp) h

lemma convexCombPair_right_injective (ha : 0 ≤ a) (hb : 0 < b) (hab : a + b = 1) (x : X) :
    Function.Injective fun y ↦ convexCombPair a b ha hb.le hab x y := fun y z hyz ↦
  convexCombPair_left_injective hb ha ((add_comm _ _).trans hab) x <| by
    dsimp only
    rw [convexCombPair_symm, convexCombPair_symm (x := z)]
    exact hyz

@[simp]
lemma convexCombPair_left_inj (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    convexCombPair a b ha.le hb hab x z = convexCombPair a b ha.le hb hab y z ↔ x = y :=
  (convexCombPair_left_injective ha hb hab z).eq_iff

@[simp]
lemma convexCombPair_right_inj (ha : 0 ≤ a) (hb : 0 < b) (hab : a + b = 1) :
    convexCombPair a b ha hb.le hab x y = convexCombPair a b ha hb.le hab x z ↔ y = z :=
  (convexCombPair_right_injective ha hb hab x).eq_iff

@[simp]
lemma convexCombPair_eq_left (ha : 0 ≤ a) (hb : 0 < b) (hab : a + b = 1) :
    convexCombPair a b ha hb.le hab x y = x ↔ y = x := by
  simpa using convexCombPair_right_inj ha hb hab (x := x) (z := x)

@[simp]
lemma convexCombPair_eq_right (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    convexCombPair a b ha.le hb hab x y = y ↔ x = y := by
  simpa using convexCombPair_left_inj ha hb hab (y := y) (z := y)

end

end IsCancelConvexSpace

-- end PR #43261

section LinearOrder

variable {R X : Type*} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R]
  [ConvexSpace R X] [IsCancelConvexSpace R X]

/-- In a cancellative convex space, two convex combinations of `x` and `y` with different weights
agree only if `x = y`. -/
lemma eq_of_convexCombPair_eq_of_ne {a a' b b' : R} {ha : 0 ≤ a} {ha' : 0 ≤ a'}
    {haa' : a + a' = 1} {hb : 0 ≤ b} {hb' : 0 ≤ b'} {hbb' : b + b' = 1} (hab : a ≠ b) {x y : X}
    (h : convexCombPair a a' ha ha' haa' x y = convexCombPair b b' hb hb' hbb' x y) : x = y := by
  wlog hlt : a < b generalizing a a' b b'
  · exact this hab.symm h.symm (hab.lt_or_gt.resolve_left hlt)
  obtain ⟨d, rfl⟩ := exists_add_of_le hlt.le
  obtain rfl : a' = d + b' := add_left_cancel (a := a) <| by rw [haa', ← hbb', add_assoc]
  refine eq_of_sConvexComb (w := .single x a + .single y b') (pos_of_lt_add_right hlt) ?_ ?_ h.symm
    <;> simp [Finsupp.single_add, add_assoc, add_left_comm]

end LinearOrder

end Convexity
