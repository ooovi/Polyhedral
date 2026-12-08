module

public import Mathlib.Geometry.Convex.Segment
public import Polyhedral.Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Positivity

public section

namespace Convexity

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
