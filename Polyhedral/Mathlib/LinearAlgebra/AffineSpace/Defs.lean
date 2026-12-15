/-
Copyright (c) 2026 Martin Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Martin Winter
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! This file proves results about affine spans. -/

@[expose] public section

namespace Affine

section Ring

variable (R : Type*) [Ring R]
variable {V : Type*} [AddCommGroup V] [Module R V]
variable {A : Type*} [AddTorsor V A]

noncomputable def rank (s : Set A) := Module.rank R (affineSpan R s).direction

noncomputable def finrank (s : Set A) := Module.finrank R (affineSpan R s).direction

lemma finrank_empty [Nontrivial R] : finrank R (∅ : Set A) = 0 := by
  rw [finrank, AffineSubspace.span_empty, AffineSubspace.direction_bot]
  exact Module.finrank_eq_of_rank_eq (rank_bot R V)

end Ring

end Affine
