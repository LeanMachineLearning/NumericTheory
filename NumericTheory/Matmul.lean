/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import NumericTheory.Sum

/-!
# Matrix products

Numeric's `matmul` accumulates `a[i, k] * b[k, l]` from `0` in the order of `k`. Over a semiring it
is `Matrix.mul`.

## Main statements

* `Fin.foldl_add_eq_sum`: an accumulation from `0` over `Fin n` is a `Finset.sum`.
* `Numeric.NDArray.toMatrix_matmulCore`: the product of two matrices is `Matrix.mul`.
* `Numeric.NDArray.matmul_eq_ofMatrix`: `matmul` of two arrays of shapes `[p, n]` and `[n, q]` is
  the array of the product of their matrices.
* `Numeric.NDArray.getElem_matmulCore_eq_sum`: the entries of a product of stacks of matrices are
  sums of products.
-/

@[expose] public section

/-- An accumulation from `0` over `Fin n` is a sum. -/
theorem Fin.foldl_add_eq_sum {β : Type*} [AddCommMonoid β] :
    ∀ (n : ℕ) (f : Fin n → β), Fin.foldl n (fun acc k => acc + f k) 0 = ∑ k, f k
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, Fin.foldl_add_eq_sum n]

namespace Numeric

namespace NDArray

universe u

variable {α : Type u} [Storage α]

/-- The entries of a product of stacks of matrices are sums of products. -/
theorem getElem_matmulCore_eq_sum [Semiring α] (a b : NDArray α) (A B batch : Shape)
    (p n q : Nat) (ha : a.shape = A ++ [p, n]) (hb : b.shape = B ++ [n, q])
    (hbatch : broadcastShapes A B = some batch) (J : List Nat)
    (hJ : InBounds J (matmulCore a b A B batch p n q ha hb hbatch).shape) :
    (matmulCore a b A B batch p n q ha hb hbatch)[J] =
      ∑ k : Fin n, a[matmulLeftIndex A batch J k]'(ha ▸ inBounds_matmulLeftIndex hbatch hJ k.isLt) *
        b[matmulRightIndex B batch J k]'(hb ▸ inBounds_matmulRightIndex hbatch hJ k.isLt) := by
  rw [getElem_matmulCore, Fin.foldl_add_eq_sum]

theorem shape_matmulCore_matrix [Add α] [Mul α] [Zero α] (a b : NDArray α) {p n q : Nat}
    (ha : a.shape = [p, n]) (hb : b.shape = [n, q]) :
    (matmulCore a b [] [] [] p n q ha hb (broadcastShapes_self [])).shape = [p, q] := rfl

/-- The product of two matrices is `Matrix.mul`. -/
theorem toMatrix_matmulCore [Semiring α] (a b : NDArray α) {p n q : Nat} (ha : a.shape = [p, n])
    (hb : b.shape = [n, q]) :
    (matmulCore a b [] [] [] p n q ha hb (broadcastShapes_self [])).toMatrix
        (shape_matmulCore_matrix a b ha hb) =
      a.toMatrix ha * b.toMatrix hb := by
  ext i l
  rw [toMatrix_apply, Matrix.mul_apply, getElem_matmulCore_matrix, Fin.foldl_add_eq_sum]
  rfl

/-- `matmul?` of two arrays of shapes `[p, n]` and `[n, q]` is the array of the product of their
matrices. -/
theorem matmul?_eq_ofMatrix [Semiring α] (a b : NDArray α) {p n q : Nat} (ha : a.shape = [p, n])
    (hb : b.shape = [n, q]) : a.matmul? b = some (ofMatrix (a.toMatrix ha * b.toMatrix hb)) := by
  rw [matmul?_matrix ha hb, ← toMatrix_matmulCore, ofMatrix_toMatrix]

/-- `matmul` of two arrays of shapes `[p, n]` and `[n, q]` is the array of the product of their
matrices. -/
theorem matmul_eq_ofMatrix [Semiring α] (a b : NDArray α) {p n q : Nat} (ha : a.shape = [p, n])
    (hb : b.shape = [n, q]) : a.matmul b = ofMatrix (a.toMatrix ha * b.toMatrix hb) := by
  unfold matmul
  rw [matmul?_eq_ofMatrix a b ha hb]

theorem shape_matmul_matrix [Semiring α] (a b : NDArray α) {p n q : Nat} (ha : a.shape = [p, n])
    (hb : b.shape = [n, q]) : (a.matmul b).shape = [p, q] := by
  rw [matmul_eq_ofMatrix a b ha hb, shape_ofMatrix]

/-- The matrix of `matmul` of two matrices is `Matrix.mul`. -/
theorem toMatrix_matmul [Semiring α] (a b : NDArray α) {p n q : Nat} (ha : a.shape = [p, n])
    (hb : b.shape = [n, q]) :
    (a.matmul b).toMatrix (shape_matmul_matrix a b ha hb) = a.toMatrix ha * b.toMatrix hb := by
  have h := matmul_eq_ofMatrix a b ha hb
  ext i l
  rw [toMatrix_apply, getElem_of_eq h, getElem_ofMatrix]

end NDArray

end Numeric
