module

public import Polyhedral.Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.Geometry.Convex.Hull
public import Mathlib.Tactic.Ring

public section

namespace Convexity

variable {R X : Type*}

section OrderedConvexSpace

variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
  [PartialOrder X] [ConvexSpace R X] [IsOrderedConvexSpace R X]

variable (R)

protected lemma IsConvexSet.Iic (a : X) : IsConvexSet R (Set.Iic a) := by
  refine .of_sConvexComb_mem fun w hw ↦ ?_
  change w.sConvexComb ≤ a
  rw [← iConvexComb_id' w, ← iConvexComb_const w a]
  exact iConvexComb_le_iConvexComb_of_support fun x hx ↦ hw (by simpa using hx)

protected lemma IsConvexSet.Ici (a : X) : IsConvexSet R (Set.Ici a) := by
  refine .of_sConvexComb_mem fun w hw ↦ ?_
  change a ≤ w.sConvexComb
  rw [← iConvexComb_id' w, ← iConvexComb_const w a]
  exact iConvexComb_le_iConvexComb_of_support fun x hx ↦ hw (by simpa using hx)

protected lemma IsConvexSet.Icc (a b : X) : IsConvexSet R (Set.Icc a b) := by
  simpa [Set.Ici_inter_Iic] using
    (IsConvexSet.Ici R a).inter (IsConvexSet.Iic R b)

lemma convexHull_pair_subset_Icc_of_le (a b : X) (hab : a ≤ b) :
    convexHull R {a, b} ⊆ Set.Icc a b :=
  (IsConvexSet.Icc R a b).convexHull_subset_iff.mpr
    (Set.pair_subset (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab))

end OrderedConvexSpace

section Semiring

variable [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]

variable (R)

private lemma mem_convexHull_pair_of_weights {a b x p q : R}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (hcomb : p * a + q * b = x) :
    x ∈ convexHull R ({a, b} : Set R) := by
  have ha : a ∈ convexHull R ({a, b} : Set R) := subset_convexHull_self (by simp)
  have hb : b ∈ convexHull R ({a, b} : Set R) := subset_convexHull_self (by simp)
  rw [← hcomb]
  simpa [convexCombPair_eq_sum, smul_eq_mul] using
    (IsConvexSet.convexHull (R := R) (s := ({a, b} : Set R))).convexCombPair_mem
      ha hb hp hq hpq

lemma Icc_zero_one_subset_convexHull [ExistsAddOfLE R] :
    Set.Icc 0 1 ⊆ convexHull R ({0, 1} : Set R) := by
  rintro x ⟨hx0, hx1⟩
  obtain ⟨d, hd, hxd⟩ := exists_nonneg_add_of_le hx1
  exact mem_convexHull_pair_of_weights R hd hx0 (by simpa [add_comm] using hxd) (by simp)

@[simp]
lemma convexHull_zero_one_eq_Icc [ExistsAddOfLE R] :
    convexHull R ({0, 1} : Set R) = Set.Icc 0 1 :=
  Set.Subset.antisymm (convexHull_pair_subset_Icc_of_le R 0 1 zero_le_one)
    (Icc_zero_one_subset_convexHull R)

end Semiring

section DivisionRing

variable {𝕜} [DivisionRing 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

variable (𝕜) in
/-- In a linearly ordered division ring, an interval lies in the convex hull of its endpoints. -/
lemma Icc_subset_convexHull_pair (a b : 𝕜) : Set.Icc a b ⊆ convexHull 𝕜 {a, b} := by
  rintro x ⟨hax, hxb⟩
  have hba := sub_nonneg.2 (hax.trans hxb)
  convert IsConvexSet.convexHull.convexCombPair_mem (subset_convexHull_self (Set.mem_insert a {b}))
    (subset_convexHull_self (Set.mem_insert_of_mem a rfl))
    (sub_nonneg.2 (div_le_one_of_le₀ (sub_le_sub_right hxb a) hba))
    (div_nonneg (sub_nonneg.2 hax) hba) (sub_add_cancel _ _)
  rw [convexCombPair_eq_sum, smul_eq_mul, smul_eq_mul, sub_mul, one_mul, sub_add_eq_add_sub,
    add_sub_assoc, ← mul_sub, div_mul_cancel_of_imp, add_sub_cancel]
  exact fun h ↦ sub_eq_zero.2 <| le_antisymm (sub_eq_zero.1 h ▸ hxb) hax

@[simp]
lemma convexHull_pair_eq_Icc (a b : 𝕜) (hab : a ≤ b) : convexHull 𝕜 {a, b} = Set.Icc a b :=
  Set.Subset.antisymm (convexHull_pair_subset_Icc_of_le 𝕜 a b hab)
    (Icc_subset_convexHull_pair 𝕜 a b)

/-- In a linearly ordered division ring, the convex hull of a nonempty finite set is the convex hull
of its minimum and maximum. -/
lemma _root_.Finset.convexHull_eq_convexHull_min'_max' (s : Finset 𝕜) (hs : s.Nonempty) :
    convexHull 𝕜 (s : Set 𝕜) = convexHull 𝕜 {s.min' hs, s.max' hs} := by
  apply le_antisymm
  · refine convexHull_min ?_ .convexHull
    exact (fun x hx ↦ Icc_subset_convexHull_pair 𝕜 _ _ ⟨s.min'_le x hx, s.le_max' x hx⟩)
  · exact convexHull_mono (Set.pair_subset (s.min'_mem hs) (s.max'_mem hs))

end DivisionRing

end Convexity
