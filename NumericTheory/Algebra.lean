/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import NumericTheory.Matmul
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Algebraic operations on arrays

Numeric's `+`, `-`, `*`, `/` broadcast their arguments. On two arrays of the same shape they act
entry by entry, which is the pointwise operation on functions and matrices (`Matrix.hadamard` for
`*`), and multiplying by the 0-dimensional array `scalar c` is the scalar multiplication `c • ·`.

## Main statements

* `Numeric.NDArray.shape_add_of_shape_eq`, …: the operations keep a common shape.
* `Numeric.NDArray.toMatrix_add`, `toMatrix_sub`, `toMatrix_neg`: on matrices, the operations are
  the pointwise ones; `Numeric.NDArray.toMatrix_mul` : `*` is the Hadamard product.
* `Numeric.NDArray.toVec_add`, …: the same on vectors.
* `Numeric.NDArray.getElem_scalar_mul`, `Numeric.NDArray.toMatrix_scalar_mul`,
  `Numeric.NDArray.toVec_scalar_mul`: multiplying by `scalar c` is `c • ·`.
-/

@[expose] public section

namespace Numeric

namespace NDArray

universe u

variable {α : Type u} [Storage α] {s : Shape} {a b : NDArray α}

/-! ### Operations on arrays of the same shape -/

theorem broadcastShapes_of_shape_eq (ha : a.shape = s) (hb : b.shape = s) :
    broadcastShapes a.shape b.shape = some s := by
  rw [ha, hb, broadcastShapes_self]

theorem shape_add_of_shape_eq [Add α] (ha : a.shape = s) (hb : b.shape = s) :
    (a + b).shape = s :=
  shape_add (broadcastShapes_of_shape_eq ha hb)

theorem shape_sub_of_shape_eq [Sub α] (ha : a.shape = s) (hb : b.shape = s) :
    (a - b).shape = s :=
  shape_zipWithSame! _ a b (broadcastShapes_of_shape_eq ha hb)

theorem shape_mul_of_shape_eq [Mul α] (ha : a.shape = s) (hb : b.shape = s) :
    (a * b).shape = s :=
  shape_mul (broadcastShapes_of_shape_eq ha hb)

theorem shape_div_of_shape_eq [Div α] (ha : a.shape = s) (hb : b.shape = s) :
    (a / b).shape = s :=
  shape_zipWithSame! _ a b (broadcastShapes_of_shape_eq ha hb)

theorem getElem_sub_of_shape_eq [Sub α] (hs : a.shape = b.shape) (j : List Nat)
    (hj : InBounds j (a - b).shape) :
    (a - b)[j] =
      a[j]'(by rwa [shape_sub_of_shape_eq hs rfl, ← hs] at hj) -
        b[j]'(by rwa [shape_sub_of_shape_eq hs rfl] at hj) :=
  getElem_zipWithSame!_of_shape_eq _ a b hs j hj

theorem getElem_mul_of_shape_eq [Mul α] (hs : a.shape = b.shape) (j : List Nat)
    (hj : InBounds j (a * b).shape) :
    (a * b)[j] =
      a[j]'(by rwa [shape_mul_of_shape_eq hs rfl, ← hs] at hj) *
        b[j]'(by rwa [shape_mul_of_shape_eq hs rfl] at hj) :=
  getElem_zipWithSame!_of_shape_eq _ a b hs j hj

theorem getElem_div_of_shape_eq [Div α] (hs : a.shape = b.shape) (j : List Nat)
    (hj : InBounds j (a / b).shape) :
    (a / b)[j] =
      a[j]'(by rwa [shape_div_of_shape_eq hs rfl, ← hs] at hj) /
        b[j]'(by rwa [shape_div_of_shape_eq hs rfl] at hj) :=
  getElem_zipWithSame!_of_shape_eq _ a b hs j hj

/-! ### Matrices -/

section Matrix

variable {m n : Nat}

open scoped Matrix

/-- On matrices of the same shape, `+` is the sum of matrices. -/
theorem toMatrix_add [Add α] (ha : a.shape = [m, n]) (hb : b.shape = [m, n]) :
    (a + b).toMatrix (shape_add_of_shape_eq ha hb) = a.toMatrix ha + b.toMatrix hb := by
  ext i j
  simp only [toMatrix_apply, Matrix.add_apply]
  exact getElem_add_of_shape_eq (ha.trans hb.symm) _ _

/-- On matrices of the same shape, `-` is the difference of matrices. -/
theorem toMatrix_sub [Sub α] (ha : a.shape = [m, n]) (hb : b.shape = [m, n]) :
    (a - b).toMatrix (shape_sub_of_shape_eq ha hb) = a.toMatrix ha - b.toMatrix hb := by
  ext i j
  simp only [toMatrix_apply, Matrix.sub_apply]
  exact getElem_sub_of_shape_eq (ha.trans hb.symm) _ _

/-- The negation of an array is the negation of its matrix. -/
theorem toMatrix_neg [Neg α] (ha : a.shape = [m, n]) :
    (-a).toMatrix ((shape_neg a).trans ha) = -a.toMatrix ha := by
  ext i j
  simp only [toMatrix_apply, Matrix.neg_apply]
  exact getElem_neg a _ _

/-- On matrices of the same shape, `*` is the Hadamard product `⊙`. -/
theorem toMatrix_mul [Mul α] (ha : a.shape = [m, n]) (hb : b.shape = [m, n]) :
    (a * b).toMatrix (shape_mul_of_shape_eq ha hb) = a.toMatrix ha ⊙ b.toMatrix hb := by
  ext i j
  simp only [toMatrix_apply, Matrix.hadamard_apply]
  exact getElem_mul_of_shape_eq (ha.trans hb.symm) _ _

/-- On matrices of the same shape, `/` divides entry by entry. -/
theorem toMatrix_div [Div α] (ha : a.shape = [m, n]) (hb : b.shape = [m, n]) :
    (a / b).toMatrix (shape_div_of_shape_eq ha hb) =
      Matrix.of fun i j => a.toMatrix ha i j / b.toMatrix hb i j := by
  ext i j
  simp only [toMatrix_apply, Matrix.of_apply]
  exact getElem_div_of_shape_eq (ha.trans hb.symm) _ _

end Matrix

/-! ### Vectors -/

section Vector

variable {n : Nat}

/-- On vectors of the same length, `+` is the sum of functions. -/
theorem toVec_add [Add α] (ha : a.shape = [n]) (hb : b.shape = [n]) :
    (a + b).toVec (shape_add_of_shape_eq ha hb) = a.toVec ha + b.toVec hb := by
  funext k
  exact getElem_add_of_shape_eq (ha.trans hb.symm) _ _

/-- On vectors of the same length, `-` is the difference of functions. -/
theorem toVec_sub [Sub α] (ha : a.shape = [n]) (hb : b.shape = [n]) :
    (a - b).toVec (shape_sub_of_shape_eq ha hb) = a.toVec ha - b.toVec hb := by
  funext k
  exact getElem_sub_of_shape_eq (ha.trans hb.symm) _ _

/-- The negation of a vector is the negation of its function. -/
theorem toVec_neg [Neg α] (ha : a.shape = [n]) :
    (-a).toVec ((shape_neg a).trans ha) = -a.toVec ha := by
  funext k
  exact getElem_neg a _ _

/-- On vectors of the same length, `*` is the product of functions. -/
theorem toVec_mul [Mul α] (ha : a.shape = [n]) (hb : b.shape = [n]) :
    (a * b).toVec (shape_mul_of_shape_eq ha hb) = a.toVec ha * b.toVec hb := by
  funext k
  exact getElem_mul_of_shape_eq (ha.trans hb.symm) _ _

/-- On vectors of the same length, `/` is the quotient of functions. -/
theorem toVec_div [Div α] (ha : a.shape = [n]) (hb : b.shape = [n]) :
    (a / b).toVec (shape_div_of_shape_eq ha hb) = a.toVec ha / b.toVec hb := by
  funext k
  exact getElem_div_of_shape_eq (ha.trans hb.symm) _ _

end Vector

/-! ### Multiplication by a scalar -/

section Scalar

variable [Mul α]

@[simp] theorem shape_scalar_mul (c : α) (a : NDArray α) : (scalar c * a).shape = a.shape :=
  shape_mul (by rw [shape_scalar, broadcastShapes_nil_left])

@[simp] theorem shape_mul_scalar (a : NDArray α) (c : α) : (a * scalar c).shape = a.shape :=
  shape_mul (by rw [shape_scalar, broadcastShapes_nil_right])

/-- Multiplying by the 0-dimensional array `scalar c` multiplies every entry by `c`. -/
@[simp] theorem getElem_scalar_mul (c : α) (a : NDArray α) (j : List Nat)
    (hj : InBounds j (scalar c * a).shape) :
    (scalar c * a)[j] = c * a[j]'(by rwa [shape_scalar_mul] at hj) := by
  have h : broadcastShapes (scalar c).shape a.shape = some a.shape := by
    rw [shape_scalar, broadcastShapes_nil_left]
  rw [getElem_mul h, getElem_scalar]
  exact congrArg (c * ·) (getElem_congr (broadcastIndex_self (by rwa [shape_scalar_mul] at hj)) _)

/-- Multiplying on the right by the 0-dimensional array `scalar c` multiplies every entry on the
right by `c`. -/
@[simp] theorem getElem_mul_scalar (a : NDArray α) (c : α) (j : List Nat)
    (hj : InBounds j (a * scalar c).shape) :
    (a * scalar c)[j] = a[j]'(by rwa [shape_mul_scalar] at hj) * c := by
  have h : broadcastShapes a.shape (scalar c).shape = some a.shape := by
    rw [shape_scalar, broadcastShapes_nil_right]
  rw [getElem_mul h, getElem_scalar]
  exact congrArg (· * c) (getElem_congr (broadcastIndex_self (by rwa [shape_mul_scalar] at hj)) _)

/-- Multiplying a matrix by the 0-dimensional array `scalar c` is the scalar multiplication by
`c`. -/
theorem toMatrix_scalar_mul (c : α) {m n : Nat} (ha : a.shape = [m, n]) :
    (scalar c * a).toMatrix ((shape_scalar_mul c a).trans ha) = c • a.toMatrix ha := by
  ext i j
  simp

/-- Multiplying a matrix on the right by the 0-dimensional array `scalar c` is the scalar
multiplication by `c` acting on the right. -/
theorem toMatrix_mul_scalar (c : α) {m n : Nat} (ha : a.shape = [m, n]) :
    (a * scalar c).toMatrix ((shape_mul_scalar a c).trans ha) =
      MulOpposite.op c • a.toMatrix ha := by
  ext i j
  simp

/-- Multiplying a vector by the 0-dimensional array `scalar c` is the scalar multiplication by
`c`. -/
theorem toVec_scalar_mul (c : α) {n : Nat} (ha : a.shape = [n]) :
    (scalar c * a).toVec ((shape_scalar_mul c a).trans ha) = c • a.toVec ha := by
  funext k
  simp

/-- Multiplying a vector on the right by the 0-dimensional array `scalar c` is the scalar
multiplication by `c` acting on the right. -/
theorem toVec_mul_scalar (c : α) {n : Nat} (ha : a.shape = [n]) :
    (a * scalar c).toVec ((shape_mul_scalar a c).trans ha) = MulOpposite.op c • a.toVec ha := by
  funext k
  simp

end Scalar

end NDArray

end Numeric
