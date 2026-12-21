/-
Copyright (c) 2026 Matt Dupraz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matt Dupraz, John Maar, kilianar, benni078
-/
module

public import Polyhedral.Mathlib.Geometry.Convex.ConvexSpace.Polytope.Basic
public import Mathlib.Data.Finset.Insert
public import Polyhedral.Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Data.Fin.VecNotation
public import Polyhedral.Mathlib.Geometry.Convex.ConvexSpace.Set.Face.Lattice
public import Mathlib.Tactic.FunProp

/-!
# Affine independence in convex spaces

This file defines affine independence of families of points in a convex space. The API follows
`Mathlib.LinearAlgebra.AffineSpace.Independent`.

##  Main definitions

* `Convexity.IsAffineIndep`: a family is affinely independent if its convex-combination
  map is injective.
* `Convexity.IsAffineIndepOn R p s`: the points of a family `p : ι → X` indexed by the elements
  of `s : Set ι` are affinely independent.

-/

@[expose] public section

namespace Convexity

variable {R 𝕜 X ι : Type*}

open ConvexSpace

section Semiring

variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
variable [ConvexSpace R X]
variable (R)

/-- A family of points is affinely independent if its convex-combination map is injective. -/
def IsAffineIndep (p : ι → X) : Prop :=
  Function.Injective (fun w : StdSimplex R ι ↦ iConvexComb w p)

/-- `IsAffineIndepOn R p s` states that the points in the family `p` that are indexed by the
elements of `s` are affinely independent over `R`. -/
def IsAffineIndepOn (p : ι → X) (s : Set ι) : Prop :=
  IsAffineIndep R fun x : s ↦ p x

attribute [fun_prop] IsAffineIndep

namespace IsAffineIndep

/-- A family with at most one point is affinely independent. -/
@[nontriviality]
lemma of_subsingleton [Subsingleton ι] (p : ι → X) : IsAffineIndep R p :=
  fun _ _ _ ↦ Subsingleton.elim _ _

variable {R} {p : ι → X}

/-- An affinely independent family is injective. -/
protected lemma injective (hp : IsAffineIndep R p) : p.Injective :=
  fun _ _ h ↦ StdSimplex.single_injective <| hp <| by simp [h]

/-- If a family is affinely independent, so is any subfamily given by composition of an embedding
into the index type with the original family. -/
@[to_fun (attr := fun_prop)]
lemma comp_injective {κ : Type*} (hp : IsAffineIndep R p) {f : κ → ι} (hf : f.Injective) :
    IsAffineIndep R (p ∘ f) :=
  fun _ _ h ↦ StdSimplex.map_injective_iff.mpr hf <| hp <| by simpa [Function.comp_def] using h

/-- A convex combination of an affinely independent family lies in the convex hull of a
subfamily if and only if its weights are supported on the subfamily. -/
theorem iConvexComb_mem_convexHull_image_iff {s : Set ι} (hp : IsAffineIndep R p)
    (w : StdSimplex R ι) :
    w.iConvexComb p ∈ convexHull R (p '' s) ↔ ↑w.support ⊆ s := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ IsConvexSet.convexHull.iConvexComb_mem fun i hi ↦
    subset_convexHull_self ⟨i, h (Finsupp.mem_support_iff.2 hi), rfl⟩⟩
  rw [Set.image_eq_range, convexHull_range] at h
  obtain ⟨v, hv⟩ := h
  -- `v` is a combination over `s`; pushed forward to `ι` it has the same convex combination
  obtain rfl : v.map Subtype.val = w := hp <| by simpa using hv
  grw [StdSimplex.weights_map, Finsupp.mapDomain_support]
  simp

/-- A point of an affinely independent family lies in the convex hull of a subfamily if and only
if it belongs to the subfamily. -/
protected theorem mem_convexHull_iff (hp : IsAffineIndep R p) (i : ι) (s : Set ι) :
    p i ∈ convexHull R (p '' s) ↔ i ∈ s := by
  simpa using hp.iConvexComb_mem_convexHull_image_iff (.single i)

/-- If `s ⊆ t` are sets of points of an affinely independent family, then the convex hull of `s`
is a face of the convex hull of `t`. -/
theorem convexHull_isFaceOf_convexHull (hp : IsAffineIndep R p) {s t : Set X}
    (ht : t ⊆ .range p) (hst : s ⊆ t) :
    IsFaceOf R (convexHull R s) (convexHull R t) :=  by
  refine ⟨.convexHull, convexHull_mono hst, ?_⟩
  rintro _ _ _ hx hy hz ⟨a, b, ha, hb, hab, rfl⟩
  obtain ⟨s, rfl⟩ := Set.subset_range_iff_exists_image_eq.1 (hst.trans ht)
  obtain ⟨v, rfl⟩ := convexHull_range (R := R) p ▸ convexHull_mono ht hx
  obtain ⟨w, rfl⟩ := convexHull_range (R := R) p ▸ convexHull_mono ht hy
  rw [← isAffineMap_iConvexComb.map_convexCombPair, hp.iConvexComb_mem_convexHull_image_iff] at hz
  refine (hp.iConvexComb_mem_convexHull_image_iff v).mpr fun i hi ↦ hz ?_
  have := Finsupp.mem_support_iff.mp hi
  simpa using by positivity

/-- An affinely independent family is affinely independent on every set of indices. -/
lemma isAffineIndepOn {p : ι → X} (hp : IsAffineIndep R p) (s : Set ι) :
    IsAffineIndepOn R p s :=
  hp.comp_injective Subtype.val_injective

end IsAffineIndep

namespace IsAffineIndepOn

/-- Affine independence on a set of indices passes to subsets. -/
lemma mono {p : ι → X} {s t : Set ι} (ht : IsAffineIndepOn R p t) (hst : s ⊆ t) :
    IsAffineIndepOn R p s :=
  IsAffineIndep.comp_injective ht (Set.inclusion_injective hst)

@[simp]
protected lemma empty (p : ι → X) : IsAffineIndepOn R p ∅ :=
  .of_subsingleton R _

@[simp]
protected lemma singleton (p : ι → X) (i : ι) : IsAffineIndepOn R p {i} :=
  .of_subsingleton R _

end IsAffineIndepOn

end Semiring

section LinearOrder

variable [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R]
variable [ConvexSpace R X] [IsCancelConvexSpace R X]

/-- Two points of a cancellative convex space are affinely independent iff they are distinct. -/
@[simp]
lemma isAffineIndep_pair_iff {x y : X} : IsAffineIndep R ![x, y] ↔ x ≠ y := by
  refine ⟨fun h ↦ h.injective.ne Fin.zero_ne_one,
    fun hxy w₁ w₂ h ↦ StdSimplex.ext_fin_two_zero <| by_contra fun hne ↦ hxy ?_⟩
  rw [w₁.eq_duple_fin_two, w₂.eq_duple_fin_two] at h
  exact eq_of_convexCombPair_eq_of_ne hne (by simpa [iConvexComb_duple] using h)

variable (R)

/-- In a cancellative convex space, a family restricted to a pair of indices is affinely
independent iff it is injective on that pair. -/
lemma isAffineIndepOn_pair_iff {p : ι → X} {i j : ι} :
    IsAffineIndepOn R p {i, j} ↔ (p i = p j → i = j) := by
  classical
  refine ⟨fun h ↦ Set.injOn_pair.1 (Set.injOn_iff_injective.2 h.injective), fun hp ↦ ?_⟩
  obtain rfl | hij := eq_or_ne i j
  · rw [Set.pair_eq_singleton]; exact .singleton ..
  have he : (fun z : ({i, j} : Set ι) ↦ p z) =
      ![p i, p j] ∘ fun z ↦ if z.val = i then 0 else 1 := by
    ext ⟨z, rfl | rfl⟩ <;> simp [hij.symm]
  rw [IsAffineIndepOn, he]
  have hinj : (fun z : ({i, j} : Set ι) ↦ p z).Injective := (Set.injOn_pair.2 hp).injective
  exact (isAffineIndep_pair_iff.mpr (mt hp hij)).comp_injective (he ▸ hinj).of_comp

/-- In a cancellative convex space, two points are affinely independent as a set. Note that the
set is a singleton if `x = y`. -/
lemma IsAffineIndepOn.pair (x y : X) : IsAffineIndepOn R id {x, y} := by
  obtain rfl | hxy := eq_or_ne x y
  · simp
  · exact (isAffineIndepOn_pair_iff R).mpr (by simp)

/-- Two distinct points of a cancellative convex space are affinely independent. -/
alias ⟨_, IsAffineIndep.of_ne⟩ := isAffineIndep_pair_iff

end LinearOrder

section DivisionSemiring

variable [DivisionSemiring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [ConvexSpace 𝕜 X]
variable {p : ι → X}

namespace IsAffineIndep

/-- A set is a face of the convex hull of an affinely independent family if and only if it is the
convex hull of the points of the family it contains. In particular, the faces are exactly the
convex hulls of the subfamilies. -/
theorem isFaceOf_convexHull_range_iff (hp : IsAffineIndep 𝕜 p) {F : Set X} :
    IsFaceOf 𝕜 F (convexHull 𝕜 (Set.range p)) ↔ convexHull 𝕜 (p '' (p ⁻¹' F)) = F :=
  ⟨fun hF ↦ (Set.image_preimage_eq_inter_range ▸ hF.eq_convexHull_inter).symm,
    fun h ↦ h ▸ hp.convexHull_isFaceOf_convexHull le_rfl (Set.image_subset_range ..)⟩

open ConvexSet in
/-- The faces of the convex hull of an affinely independent family `p : ι → X` correspond to the
subsets of `ι`. In particular, the face lattice of a simplex is a Boolean lattice. -/
def faceOrderIso (hp : IsAffineIndep 𝕜 p) : Face (.convexHull 𝕜 (Set.range p)) ≃o Set ι :=
  Equiv.toOrderIso
    { toFun F := p ⁻¹' F
      invFun s := ⟨.convexHull 𝕜 (p '' s),
        hp.convexHull_isFaceOf_convexHull le_rfl (Set.image_subset_range ..)⟩
      left_inv F := SetLike.coe_injective <| hp.isFaceOf_convexHull_range_iff.1 F.isFaceOf
      right_inv s := Set.ext (hp.mem_convexHull_iff · s) }
    (fun _ _ h ↦ Set.preimage_mono h) fun _ _ h ↦ convexHull_mono (Set.image_mono h)

end IsAffineIndep

end DivisionSemiring

end Convexity
