/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import NumericTheory.Basic
public import NumericTheory.Sum
public import NumericTheory.Matmul
public import NumericTheory.Linalg
public import NumericTheory.Algebra

/-!
# NumericTheory

The theory companion of Numeric: the correspondence between Numeric's arrays and Mathlib's
objects (`Fin n → α`, `Matrix`, `Finset.sum`, …), so that Mathlib's results transfer to the
executable arrays. See `PLAN.md` in Numeric for the plan.
-/
