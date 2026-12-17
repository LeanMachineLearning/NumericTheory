/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Arrays as functions

The valid multi-indices of a shape `s` form a finite type `Index s`, in bijection with `Fin s.size`
through the row-major order (`indexEquiv`). An array of shape `s` is a function on `Index s`
(`NDArray.funEquiv`), a 1-dimensional array of length `n` is a function on `Fin n`
(`NDArray.toVec`), and a 2-dimensional array of shape `[m, n]` is an `m × n` matrix
(`NDArray.matrixEquiv`). These identifications transfer Mathlib's results to Numeric's arrays.

The other files of NumericTheory use arrays through their API only (`shape`, `a[i]`, `toArray`,
`ofFn`, `NDArray.ext` and the operations), which CI checks. This file is the only one that may use
the representation of `NDArray` (its fields and its constructor); a lemma proved that way belongs
in Numeric.

## Main definitions

* `Numeric.Index s`: the valid multi-indices of the shape `s`, a `Fintype`.
* `Numeric.NDArray.toFun`, `Numeric.NDArray.funEquiv`: arrays as functions on their indices.
* `Numeric.NDArray.toVec`, `Numeric.NDArray.ofVec`: 1-dimensional arrays as functions on `Fin n`.
* `Numeric.NDArray.toMatrix`, `Numeric.NDArray.ofMatrix`, `Numeric.NDArray.matrixEquiv`:
  2-dimensional arrays as matrices.
-/

@[expose] public section

namespace Numeric

open Shape

/-- The valid multi-indices of the shape `s`. -/
abbrev Index (s : Shape) := {i : List Nat // InBounds i s}

/-- The valid multi-indices of `s` are in bijection with the positions `Fin s.size`, through the
row-major order. -/
def indexEquiv (s : Shape) : Index s ≃ Fin s.size where
  toFun i := ⟨flatIndex s i.val, flatIndex_lt i.property⟩
  invFun k := ⟨unflattenIndex s k, inBounds_unflattenIndex k.isLt⟩
  left_inv i := Subtype.ext (unflattenIndex_flatIndex i.property)
  right_inv k := Fin.ext (flatIndex_unflattenIndex k.isLt)

instance (s : Shape) : Fintype (Index s) := Fintype.ofEquiv _ (indexEquiv s).symm

theorem card_index (s : Shape) : Fintype.card (Index s) = s.size := by
  simp [Fintype.card_congr (indexEquiv s)]

namespace NDArray

universe u

variable {α : Type u} [Storage α]

/-- The entries of `a`, as a function on the valid multi-indices of its shape. -/
def toFun (a : NDArray α) : Index a.shape → α := fun i => a[i.val]'i.property

@[simp] theorem toFun_apply (a : NDArray α) (i : Index a.shape) : a.toFun i = a[i.val]'i.property :=
  rfl

/-- The array of shape `s` with entries given by a function on the valid multi-indices of `s`. -/
def ofFun (s : Shape) (f : Index s → α) : NDArray α := ofFn s fun i h => f ⟨i, h⟩

@[simp] theorem shape_ofFun (s : Shape) (f : Index s → α) : (ofFun s f).shape = s := rfl

@[simp] theorem getElem_ofFun (s : Shape) (f : Index s → α) (i : List Nat)
    (h : InBounds i (ofFun s f).shape) : (ofFun s f)[i] = f ⟨i, h⟩ :=
  getElem_ofFn s _ i h

@[simp] theorem ofFun_toFun (a : NDArray α) : ofFun a.shape a.toFun = a := ofFn_getElem a

/-- The arrays of shape `s` are the functions on the valid multi-indices of `s`. -/
def funEquiv (s : Shape) : {a : NDArray α // a.shape = s} ≃ (Index s → α) where
  toFun a := fun i => a.val[i.val]'(by rw [a.property]; exact i.property)
  invFun f := ⟨ofFun s f, rfl⟩
  left_inv a := by
    obtain ⟨a, rfl⟩ := a
    exact Subtype.ext (ofFun_toFun a)
  right_inv f := by
    funext i
    simp

/-! ### Vectors -/

theorem inBounds_singleton {k n : Nat} : InBounds [k] [n] ↔ k < n := by
  simp

/-- A 1-dimensional array of length `n`, as a function on `Fin n`. -/
def toVec (a : NDArray α) {n : Nat} (h : a.shape = [n]) : Fin n → α :=
  fun k => a[[k.val]]'(h ▸ inBounds_singleton.2 k.isLt)

@[simp] theorem toVec_apply (a : NDArray α) {n : Nat} (h : a.shape = [n]) (k : Fin n) :
    a.toVec h k = a[[k.val]]'(h ▸ inBounds_singleton.2 k.isLt) := rfl

theorem headD_lt {i : List Nat} {n : Nat} (h : InBounds i [n]) : i.headD 0 < n := by
  match i, h with
  | [_], h => exact inBounds_singleton.1 h

/-- The 1-dimensional array of the values of a function on `Fin n`. -/
def ofVec {n : Nat} (v : Fin n → α) : NDArray α :=
  ofFn [n] fun i h => v ⟨i.headD 0, headD_lt h⟩

@[simp] theorem shape_ofVec {n : Nat} (v : Fin n → α) : (ofVec v).shape = [n] := rfl

@[simp] theorem toVec_ofVec {n : Nat} (v : Fin n → α) : (ofVec v).toVec (shape_ofVec v) = v := by
  funext k
  simp [ofVec]

theorem ofVec_toVec (a : NDArray α) {n : Nat} (h : a.shape = [n]) : ofVec (a.toVec h) = a := by
  refine NDArray.ext (by simp [h]) fun i hi _ => ?_
  match i, hi with
  | [k], hi => simp [ofVec]

/-! ### Matrices -/

theorem inBounds_pair {k l m n : Nat} : InBounds [k, l] [m, n] ↔ k < m ∧ l < n := by
  simp

/-- A 2-dimensional array of shape `[m, n]`, as a matrix. -/
def toMatrix (a : NDArray α) {m n : Nat} (h : a.shape = [m, n]) : Matrix (Fin m) (Fin n) α :=
  Matrix.of fun i j => a[[i.val, j.val]]'(h ▸ inBounds_pair.2 ⟨i.isLt, j.isLt⟩)

@[simp] theorem toMatrix_apply (a : NDArray α) {m n : Nat} (h : a.shape = [m, n]) (i : Fin m)
    (j : Fin n) : a.toMatrix h i j = a[[i.val, j.val]]'(h ▸ inBounds_pair.2 ⟨i.isLt, j.isLt⟩) :=
  rfl

theorem getD_lt {i : List Nat} {m n : Nat} (h : InBounds i [m, n]) :
    i.getD 0 0 < m ∧ i.getD 1 0 < n := by
  match i, h with
  | [_, _], h => simpa using h

/-- The 2-dimensional array of the entries of a matrix. -/
def ofMatrix {m n : Nat} (M : Matrix (Fin m) (Fin n) α) : NDArray α :=
  ofFn [m, n] fun i h => M ⟨i.getD 0 0, (getD_lt h).1⟩ ⟨i.getD 1 0, (getD_lt h).2⟩

@[simp] theorem shape_ofMatrix {m n : Nat} (M : Matrix (Fin m) (Fin n) α) :
    (ofMatrix M).shape = [m, n] := rfl

@[simp] theorem getElem_ofMatrix {m n : Nat} (M : Matrix (Fin m) (Fin n) α) (k l : Nat)
    (h : InBounds [k, l] (ofMatrix M).shape) :
    (ofMatrix M)[[k, l]] = M ⟨k, (inBounds_pair.1 h).1⟩ ⟨l, (inBounds_pair.1 h).2⟩ := by
  simp [ofMatrix]

@[simp] theorem toMatrix_ofMatrix {m n : Nat} (M : Matrix (Fin m) (Fin n) α) :
    (ofMatrix M).toMatrix (shape_ofMatrix M) = M := by
  ext i j
  simp

theorem ofMatrix_toMatrix (a : NDArray α) {m n : Nat} (h : a.shape = [m, n]) :
    ofMatrix (a.toMatrix h) = a := by
  refine NDArray.ext (by simp [h]) fun i hi _ => ?_
  match i, hi with
  | [k, l], hi => simp

/-- Two arrays of shape `[m, n]` are equal when their matrices are. -/
theorem eq_of_toMatrix_eq {a b : NDArray α} {m n : Nat} (ha : a.shape = [m, n])
    (hb : b.shape = [m, n]) (h : a.toMatrix ha = b.toMatrix hb) : a = b := by
  rw [← ofMatrix_toMatrix a ha, ← ofMatrix_toMatrix b hb, h]

/-- The arrays of shape `[m, n]` are the `m × n` matrices. -/
def matrixEquiv (m n : Nat) : {a : NDArray α // a.shape = [m, n]} ≃ Matrix (Fin m) (Fin n) α where
  toFun a := a.val.toMatrix a.property
  invFun M := ⟨ofMatrix M, rfl⟩
  left_inv a := Subtype.ext (ofMatrix_toMatrix a.val a.property)
  right_inv M := toMatrix_ofMatrix M

theorem shape_transpose_matrix (a : NDArray α) {m n : Nat} (h : a.shape = [m, n]) :
    a.transpose.shape = [n, m] := by
  simp [transpose_eq, permuteShape, ndim, h, List.range_succ]

/-- `NDArray.transpose` is `Matrix.transpose`. -/
theorem toMatrix_transpose (a : NDArray α) {m n : Nat} (h : a.shape = [m, n]) :
    a.transpose.toMatrix (shape_transpose_matrix a h) = (a.toMatrix h).transpose := by
  ext i j
  simp only [toMatrix_apply, Matrix.transpose_apply]
  rw [getElem_of_eq (transpose_eq a), getElem_permuteDims]
  exact getElem_congr (by simp [permuteSource, ndim, h, List.range_succ, List.idxOf_cons]) _

end NDArray

end Numeric
