/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import NumericTheory.Matmul
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Linear algebra

Numeric's vector and matrix operations are Mathlib's. On vectors (arrays of shape `[n]`, `toVec`)
and matrices (arrays of shape `[m, n]`, `toMatrix`), the dot products are `dotProduct`, the products
of matrices and vectors are `Matrix.mulVec`, `Matrix.vecMul` and the matrix product, `trace?`,
`diagonal?`, `diag?` and `identity` are `Matrix.trace`, `Matrix.diag`, `Matrix.diagonal` and `1`,
`outer` is `Matrix.vecMulVec` and `kron` is the Kronecker product. Mathlib's results then transfer
to the arrays.

Numeric accumulates its sums from `0`, from left to right (`Fin.foldl`); over a commutative monoid
they are `Finset.sum` (`Fin.foldl_add_eq_sum`). Before any algebra, `dot?` and `matmul?` agree on
vectors and matrices for any entries, floating-point numbers included: they accumulate the same
products in the same order.

## Main statements

* `Numeric.NDArray.dot?_eq_matmul?_matrix`, `Numeric.NDArray.dot?_eq_matmul?_vector`, …: `dot?` is
  `matmul?` on vectors and matrices, for any entries.
* `Numeric.NDArray.dot?_vector`, `Numeric.NDArray.inner?_vector`, `Numeric.NDArray.matmul?_vector`,
  `Numeric.NDArray.vecdot?_vector`, `Numeric.NDArray.vdot?_vector`: the dot products of two vectors
  are `dotProduct`; `vdot?` and `vecdot?` conjugate the first vector (`Conjugate.conj`), as NumPy's
  `vdot` and the array API's `vecdot`: on real types (`vdot?_vector_of_isReal`) this does nothing,
  and when the conjugation is `star`, `vdot?` is `star u ⬝ᵥ v` (`vdot?_vector_star`).
* `Numeric.NDArray.vdot?_eq_dotProduct_ravel`: `vdot?` is the dot product of the flattened arrays,
  the first conjugated.
* `Numeric.NDArray.matmul?_matrix_vector`, `Numeric.NDArray.dot?_matrix_vector`: `Matrix.mulVec`;
  `Numeric.NDArray.matmul?_vector_matrix`, `Numeric.NDArray.dot?_vector_matrix`: `Matrix.vecMul`.
* `Numeric.NDArray.dot?_matrix`, `Numeric.NDArray.inner?_matrix`: `A * B` and `A * Bᵀ`.
* `Numeric.NDArray.trace?_matrix`, `Numeric.NDArray.diagonal?_matrix`,
  `Numeric.NDArray.diag?_vector`, `Numeric.NDArray.identity_eq_ofMatrix`: `Matrix.trace`,
  `Matrix.diag`, `Matrix.diagonal` and the identity matrix.
* `Numeric.NDArray.outer_vector`, `Numeric.NDArray.outer_eq_ofMatrix_ravel`: `Matrix.vecMulVec`.
* `Numeric.NDArray.kron_matrix`: `kron` of two matrices is their Kronecker product `A ⊗ₖ B`, the
  row `(i, k)` numbered `i * p + k` (`finProdFinEquiv`), as in NumPy.
* `Numeric.NDArray.dot?_comm`, `Numeric.NDArray.trace?_matmul_comm`,
  `Numeric.NDArray.trace?_transpose`, `Numeric.NDArray.trace?_kron`: Mathlib's results on the
  arrays.
-/

@[expose] public section

namespace Numeric

namespace NDArray

open Matrix

universe u

variable {α : Type u} [Storage α]

/-! ### Identifying arrays -/

/-- The only valid multi-index of the shape `[]` is `[]`. -/
theorem eq_nil_of_inBounds_nil {i : List Nat} (h : InBounds i []) : i = [] := by
  match i, h with
  | [], _ => rfl

/-- A valid multi-index of a shape `[n]` has one coordinate. -/
theorem exists_eq_singleton_of_inBounds {i : List Nat} {n : Nat} (h : InBounds i [n]) :
    ∃ k, i = [k] := by
  match i, h with
  | [k], _ => exact ⟨k, rfl⟩

/-- A valid multi-index of a shape `[m, n]` has two coordinates. -/
theorem exists_eq_pair_of_inBounds {i : List Nat} {m n : Nat} (h : InBounds i [m, n]) :
    ∃ k l, i = [k, l] := by
  match i, h with
  | [k, l], _ => exact ⟨k, l, rfl⟩

/-- An array of shape `[]` is the 0-dimensional array of its only entry. -/
theorem eq_scalar {c : NDArray α} (hc : c.shape = []) :
    c = scalar (c[([] : List Nat)]'(by rw [hc]; trivial)) := by
  refine NDArray.ext (by simp [hc]) fun i hi _ => ?_
  obtain rfl := eq_nil_of_inBounds_nil (hc ▸ hi)
  simp

/-- An array of shape `[n]` is `ofVec v` exactly when its vector is `v`. -/
theorem eq_ofVec_iff {c : NDArray α} {n : Nat} (hc : c.shape = [n]) {v : Fin n → α} :
    c = ofVec v ↔ c.toVec hc = v := by
  constructor
  · rintro rfl
    exact toVec_ofVec v
  · rintro rfl
    exact (ofVec_toVec c hc).symm

/-- The entry at position `k` of a vector is its entry `k`. -/
theorem getElem_toArray_eq_toVec {a : NDArray α} {n : Nat} (ha : a.shape = [n]) (k : Nat)
    (hk : k < a.toArray.size) : a.toArray[k] = a.toVec ha ⟨k, by simpa [ha] using hk⟩ := by
  rw [getElem_toArray, toVec_apply]
  exact getElem_congr (by rw [ha, unflattenIndex_singleton]) _

/-- An array of shape `[m, n]` is `ofMatrix M` exactly when its matrix is `M`. -/
theorem eq_ofMatrix_iff {c : NDArray α} {m n : Nat} (hc : c.shape = [m, n])
    {M : Matrix (Fin m) (Fin n) α} : c = ofMatrix M ↔ c.toMatrix hc = M := by
  constructor
  · rintro rfl
    exact toMatrix_ofMatrix M
  · rintro rfl
    exact (ofMatrix_toMatrix c hc).symm

/-! ### `dot?`, `inner?` and `matmul?` agree

On vectors and matrices, `dot?` and `matmul?` accumulate the same products in the same order, so
they agree for any entries, floating-point numbers included. So do `inner?` and `dot?` when the
second factor is a vector. -/

/-- For a vector `b`, `inner?` is `dot?`: both contract the last axis of `a` with the only axis of
`b`. -/
theorem inner?_eq_dot?_of_ndim_eq_one [Add α] [Mul α] [Zero α] (a : NDArray α) {b : NDArray α}
    (hb : b.ndim = 1) : a.inner? b = a.dot? b := by
  rw [inner?_eq, dot?_eq]
  by_cases ha : a.ndim = 0
  · simp [ha]
  · have hx := tdAxes?_singleton (normalizeAxis_neg_one ha)
    have h1 : tdAxes? b.ndim [-1] = some [0] := tdAxes?_singleton (by simp [normalizeAxis, hb])
    have h0 : tdAxes? b.ndim [0] = some [0] := tdAxes?_singleton (by simp [normalizeAxis, hb])
    simp only [ha, hb, one_ne_zero, or_self, ↓reduceIte]
    rw [tensordotAxes?_eq a b hx h1 rfl, tensordotAxes?_eq a b hx h0 rfl]

/-- On two vectors, `dot?` is `matmul?`, for any entries. -/
theorem dot?_eq_matmul?_vector [Add α] [Mul α] [Zero α] (a b : NDArray α) {n : Nat}
    (ha : a.shape = [n]) (hb : b.shape = [n]) : a.dot? b = a.matmul? b := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    ((isSome_dot?_iff a b).2 (Or.inr (Or.inr (by simp [ndim, ha, hb]))))
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 ((isSome_matmul?_vector_iff ha hb).2 rfl)
  have hs : c.shape = [] := by
    rw [shape_dot?_vector_right hc (by simp [ndim, ha]) hb, ha]; rfl
  rw [hc, hd, eq_scalar hs, eq_scalar (shape_matmul?_vector hd ha hb), getElem_dot?_vector hc ha hb,
    getElem_matmul?_vector hd ha hb]

/-- On a matrix and a vector, `dot?` is `matmul?`, for any entries. -/
theorem dot?_eq_matmul?_matrix_vector [Add α] [Mul α] [Zero α] (a b : NDArray α) {p n : Nat}
    (ha : a.shape = [p, n]) (hb : b.shape = [n]) : a.dot? b = a.matmul? b := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    ((isSome_dot?_iff a b).2 (Or.inr (Or.inr (by simp [ndim, ha, hb]))))
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1
    ((isSome_matmul?_vector_right_iff (A := []) ha hb).2 rfl)
  have hs : c.shape = [p] := by
    rw [shape_dot?_vector_right hc (by simp [ndim, ha]) hb, ha]; rfl
  have hs' : d.shape = [p] := shape_matmul?_vector_right (A := []) hd ha hb
  rw [hc, hd, Option.some_inj]
  refine NDArray.ext (hs.trans hs'.symm) fun J h1 h2 => ?_
  obtain ⟨i, rfl⟩ := exists_eq_singleton_of_inBounds (hs ▸ h1)
  rw [getElem_dot?_vector_right hc (by simp [ndim, ha]) hb,
    getElem_congr (List.nil_append [i]).symm h2,
    getElem_matmul?_vector_right (A := []) (I := []) hd ha hb]
  rfl

/-- On a vector and a matrix, `dot?` is `matmul?`, for any entries. -/
theorem dot?_eq_matmul?_vector_matrix [Add α] [Mul α] [Zero α] (a b : NDArray α) {n q : Nat}
    (ha : a.shape = [n]) (hb : b.shape = [n, q]) : a.dot? b = a.matmul? b := by
  have ha0 : a.ndim ≠ 0 := by simp [ndim, ha]
  have hb0 : b.ndim ≠ 0 := by simp [ndim, hb]
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    ((isSome_dot?_iff a b).2 (Or.inr (Or.inr (by simp [ndim, ha, hb]))))
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1
    ((isSome_matmul?_vector_left_iff (B := []) ha hb).2 rfl)
  have hs : c.shape = [q] := by rw [shape_dot? hc ha0 hb0]; simp [ndim, ha, hb]
  have hs' : d.shape = [q] := shape_matmul?_vector_left (B := []) hd ha hb
  rw [hc, hd, Option.some_inj]
  refine NDArray.ext (hs.trans hs'.symm) fun J h1 h2 => ?_
  obtain ⟨l, rfl⟩ := exists_eq_singleton_of_inBounds (hs ▸ h1)
  rw [getElem_congr (List.nil_append [l]).symm h1,
    getElem_dot? hc ha0 hb0 (i := []) (j := [l]) (by simp [ha])
      (by simpa [ndim, hb] using (hs ▸ h1 : InBounds [l] [q])),
    getElem_congr (List.nil_append [l]).symm h2,
    getElem_matmul?_vector_left (B := []) (J := []) hd ha hb,
    Fin.foldl_congr (k := n) (by simp [ndim, ha])]
  congr 1
  funext acc k
  congr 2
  exact getElem_congr (by simp [ndim, hb]; rfl) _

/-- On two matrices, `dot?` is `matmul?`, for any entries. -/
theorem dot?_eq_matmul?_matrix [Add α] [Mul α] [Zero α] (a b : NDArray α) {p n q : Nat}
    (ha : a.shape = [p, n]) (hb : b.shape = [n, q]) : a.dot? b = a.matmul? b := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    ((isSome_dot?_iff a b).2 (Or.inr (Or.inr (by simp [ndim, ha, hb]))))
  have hs := shape_dot?_matrix hc ha hb
  rw [hc, matmul?_matrix ha hb, Option.some_inj]
  refine NDArray.ext (by rw [hs, shape_matmulCore]; rfl) fun J h1 _ => ?_
  obtain ⟨i, l, rfl⟩ := exists_eq_pair_of_inBounds (hs ▸ h1)
  rw [getElem_dot?_matrix hc ha hb, getElem_matmulCore_matrix]

/-! ### Dot products -/

/-- `dot?` of two vectors is the 0-dimensional array of their dot product. -/
theorem dot?_vector [AddCommMonoid α] [Mul α] (a b : NDArray α) {n : Nat} (ha : a.shape = [n])
    (hb : b.shape = [n]) : a.dot? b = some (scalar (a.toVec ha ⬝ᵥ b.toVec hb)) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    ((isSome_dot?_iff a b).2 (Or.inr (Or.inr (by simp [ndim, ha, hb]))))
  have hs : c.shape = [] := by
    rw [shape_dot?_vector_right hc (by simp [ndim, ha]) hb, ha]; rfl
  rw [hc, eq_scalar hs, getElem_dot?_vector hc ha hb, Fin.foldl_add_eq_sum]
  rfl

/-- `inner?` of two vectors is the 0-dimensional array of their dot product. -/
theorem inner?_vector [AddCommMonoid α] [Mul α] (a b : NDArray α) {n : Nat} (ha : a.shape = [n])
    (hb : b.shape = [n]) : a.inner? b = some (scalar (a.toVec ha ⬝ᵥ b.toVec hb)) := by
  rw [inner?_eq_dot?_of_ndim_eq_one a (by simp [ndim, hb]), dot?_vector a b ha hb]

/-- `matmul?` of two vectors is the 0-dimensional array of their dot product. -/
theorem matmul?_vector [AddCommMonoid α] [Mul α] (a b : NDArray α) {n : Nat}
    (ha : a.shape = [n]) (hb : b.shape = [n]) :
    a.matmul? b = some (scalar (a.toVec ha ⬝ᵥ b.toVec hb)) := by
  rw [← dot?_eq_matmul?_vector a b ha hb, dot?_vector a b ha hb]

omit [Storage α] in
/-- On a real type, conjugating the values of a function does nothing. -/
theorem conj_comp_of_isReal [Conjugate α] {β : Type*} (h : Conjugate.isReal α = true)
    (f : β → α) : Conjugate.conj ∘ f = f :=
  funext fun x => Conjugate.conj_of_isReal h (f x)

/-- `vecdot?` of two vectors is the 0-dimensional array of the dot product of the conjugate of the
first with the second, as the array API's `vecdot`. -/
theorem vecdot?_vector [AddCommMonoid α] [Mul α] [Conjugate α] (a b : NDArray α) {n : Nat}
    (ha : a.shape = [n]) (hb : b.shape = [n]) :
    a.vecdot? b = some (scalar ((Conjugate.conj ∘ a.toVec ha) ⬝ᵥ b.toVec hb)) := by
  have hka : normalizeAxis a.ndim (-1) = some 0 := by rw [ndim, ha, List.length_singleton]; decide
  have hkb : normalizeAxis b.ndim (-1) = some 0 := by rw [ndim, hb, List.length_singleton]; decide
  have hr : broadcastShapes (a.shape.eraseIdx 0) (b.shape.eraseIdx 0) = some [] := by
    simp [ha, hb]
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    ((isSome_vecdot?_iff a b (-1)).2 ⟨0, 0, hka, hkb, by simp [ha, hb], by rw [hr]; rfl⟩)
  have hs := shape_vecdot? hc hka hkb hr
  rw [hc, eq_scalar hs, getElem_vecdot? hc hka hkb hr, Fin.foldl_add_eq_sum]
  congr 2
  refine Fintype.sum_equiv (finCongr (by simp [ha])) _ _ fun k => ?_
  rw [Function.comp_apply, toVec_apply, toVec_apply]
  congr 2
  · exact getElem_congr (by simp [ha, broadcastIndex, broadcastIndexAux]) _
  · simp [hb, broadcastIndex, broadcastIndexAux]

/-- On a real type, `vecdot?` of two vectors is the 0-dimensional array of their dot product. -/
theorem vecdot?_vector_of_isReal [AddCommMonoid α] [Mul α] [Conjugate α] (a b : NDArray α)
    {n : Nat} (ha : a.shape = [n]) (hb : b.shape = [n]) (h : Conjugate.isReal α = true) :
    a.vecdot? b = some (scalar (a.toVec ha ⬝ᵥ b.toVec hb)) := by
  rw [vecdot?_vector a b ha hb, conj_comp_of_isReal h]

/-- `vdot?` of two arrays with the same number of entries is the 0-dimensional array of the dot
product of the conjugate of the first flattened array with the second: the sum of the products of
their entries in row-major order, the entries of `a` conjugated, as NumPy's `vdot`. -/
theorem vdot?_eq_dotProduct_ravel [AddCommMonoid α] [Mul α] [Conjugate α] (a b : NDArray α)
    (h : a.shape.size = b.shape.size) :
    a.vdot? b = some (scalar ((Conjugate.conj ∘ a.ravel.toVec (shape_ravel a)) ⬝ᵥ
      b.ravel.toVec (by rw [shape_ravel, h]))) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ((isSome_vdot?_iff a b).2 h)
  rw [hc, eq_scalar (shape_vdot? hc), getElem_vdot? hc, Fin.foldl_add_eq_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.comp_apply, toVec_apply, getElem_ravel, getElem_toArray]
  rfl

/-- `vdot?` of two vectors is the 0-dimensional array of the dot product of the conjugate of the
first with the second, as NumPy's `vdot`. -/
theorem vdot?_vector [AddCommMonoid α] [Mul α] [Conjugate α] (a b : NDArray α) {n : Nat}
    (ha : a.shape = [n]) (hb : b.shape = [n]) :
    a.vdot? b = some (scalar ((Conjugate.conj ∘ a.toVec ha) ⬝ᵥ b.toVec hb)) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ((isSome_vdot?_iff a b).2 (by simp [ha, hb]))
  rw [hc, eq_scalar (shape_vdot? hc), getElem_vdot? hc, Fin.foldl_add_eq_sum]
  congr 2
  refine Fintype.sum_equiv (finCongr (by simp [ha])) _ _ fun k => ?_
  rw [getElem_toArray_eq_toVec ha, getElem_toArray_eq_toVec hb]
  rfl

/-- On a real type, `vdot?` of two vectors is the 0-dimensional array of their dot product. -/
theorem vdot?_vector_of_isReal [AddCommMonoid α] [Mul α] [Conjugate α] (a b : NDArray α)
    {n : Nat} (ha : a.shape = [n]) (hb : b.shape = [n]) (h : Conjugate.isReal α = true) :
    a.vdot? b = some (scalar (a.toVec ha ⬝ᵥ b.toVec hb)) := by
  rw [vdot?_vector a b ha hb, conj_comp_of_isReal h]

/-- When Numeric's conjugation is Mathlib's `star`, `vdot?` of two vectors is the 0-dimensional
array of `star u ⬝ᵥ v`. -/
theorem vdot?_vector_star [AddCommMonoid α] [Mul α] [Conjugate α] [Star α] (a b : NDArray α)
    {n : Nat} (ha : a.shape = [n]) (hb : b.shape = [n])
    (hs : ∀ x : α, Conjugate.conj x = star x) :
    a.vdot? b = some (scalar (star (a.toVec ha) ⬝ᵥ b.toVec hb)) := by
  rw [vdot?_vector a b ha hb]
  congr 3
  funext i
  exact hs _

/-! ### Products of matrices and vectors -/

/-- `dot?` of a matrix and a vector is `Matrix.mulVec`. -/
theorem dot?_matrix_vector [NonUnitalNonAssocSemiring α] (a b : NDArray α) {p n : Nat}
    (ha : a.shape = [p, n]) (hb : b.shape = [n]) :
    a.dot? b = some (ofVec (a.toMatrix ha *ᵥ b.toVec hb)) := by
  have ha0 : a.ndim ≠ 0 := by simp [ndim, ha]
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    ((isSome_dot?_iff a b).2 (Or.inr (Or.inr (by simp [ndim, ha, hb]))))
  have hs : c.shape = [p] := by rw [shape_dot?_vector_right hc ha0 hb, ha]; rfl
  rw [hc, Option.some_inj, eq_ofVec_iff hs]
  funext i
  rw [toVec_apply, getElem_dot?_vector_right hc ha0 hb, Fin.foldl_add_eq_sum]
  rfl

/-- `dot?` of a vector and a matrix is `Matrix.vecMul`. -/
theorem dot?_vector_matrix [NonUnitalNonAssocSemiring α] (a b : NDArray α) {n q : Nat}
    (ha : a.shape = [n]) (hb : b.shape = [n, q]) :
    a.dot? b = some (ofVec (a.toVec ha ᵥ* b.toMatrix hb)) := by
  have ha0 : a.ndim ≠ 0 := by simp [ndim, ha]
  have hb0 : b.ndim ≠ 0 := by simp [ndim, hb]
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    ((isSome_dot?_iff a b).2 (Or.inr (Or.inr (by simp [ndim, ha, hb]))))
  have hs : c.shape = [q] := by rw [shape_dot? hc ha0 hb0]; simp [ndim, ha, hb]
  rw [hc, Option.some_inj, eq_ofVec_iff hs]
  funext l
  rw [toVec_apply, getElem_congr (List.nil_append [l.val]).symm,
    getElem_dot? hc ha0 hb0 (i := []) (j := [l.val]) (by simp [ha]) (by simp [ndim, hb]),
    Fin.foldl_add_eq_sum, vecMul, dotProduct]
  refine Fintype.sum_equiv (finCongr (by simp [ndim, ha])) _ _ fun k => ?_
  rw [toVec_apply, toMatrix_apply]
  congr 1
  exact getElem_congr (by simp [ndim, hb]; rfl) _

/-- `matmul?` of a matrix and a vector is `Matrix.mulVec`. -/
theorem matmul?_matrix_vector [NonUnitalNonAssocSemiring α] (a b : NDArray α) {p n : Nat}
    (ha : a.shape = [p, n]) (hb : b.shape = [n]) :
    a.matmul? b = some (ofVec (a.toMatrix ha *ᵥ b.toVec hb)) := by
  rw [← dot?_eq_matmul?_matrix_vector a b ha hb, dot?_matrix_vector a b ha hb]

/-- `matmul?` of a vector and a matrix is `Matrix.vecMul`. -/
theorem matmul?_vector_matrix [NonUnitalNonAssocSemiring α] (a b : NDArray α) {n q : Nat}
    (ha : a.shape = [n]) (hb : b.shape = [n, q]) :
    a.matmul? b = some (ofVec (a.toVec ha ᵥ* b.toMatrix hb)) := by
  rw [← dot?_eq_matmul?_vector_matrix a b ha hb, dot?_vector_matrix a b ha hb]

/-- `dot?` of two matrices is their product. -/
theorem dot?_matrix [AddCommMonoid α] [Mul α] (a b : NDArray α) {p n q : Nat}
    (ha : a.shape = [p, n]) (hb : b.shape = [n, q]) :
    a.dot? b = some (ofMatrix (a.toMatrix ha * b.toMatrix hb)) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    ((isSome_dot?_iff a b).2 (Or.inr (Or.inr (by simp [ndim, ha, hb]))))
  rw [hc, Option.some_inj, eq_ofMatrix_iff (shape_dot?_matrix hc ha hb)]
  ext i l
  rw [toMatrix_apply, getElem_dot?_matrix hc ha hb, Fin.foldl_add_eq_sum]
  rfl

/-- `inner?` of two matrices of shapes `[p, n]` and `[q, n]` is the product of the first by the
transpose of the second. -/
theorem inner?_matrix [AddCommMonoid α] [Mul α] (a b : NDArray α) {p n q : Nat}
    (ha : a.shape = [p, n]) (hb : b.shape = [q, n]) :
    a.inner? b = some (ofMatrix (a.toMatrix ha * (b.toMatrix hb)ᵀ)) := by
  have ha0 : a.ndim ≠ 0 := by simp [ndim, ha]
  have hb0 : b.ndim ≠ 0 := by simp [ndim, hb]
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    ((isSome_inner?_iff a b).2 (Or.inr (Or.inr (by simp [ndim, ha, hb]))))
  have hs : c.shape = [p, q] := by rw [shape_inner? hc ha0 hb0, ha, hb]; rfl
  rw [hc, Option.some_inj, eq_ofMatrix_iff hs]
  ext i l
  rw [toMatrix_apply, getElem_congr (show [i.val, l.val] = [i.val] ++ [l.val] from rfl),
    getElem_inner? hc ha0 hb0 (i := [i.val]) (j := [l.val]) (by simp [ha]) (by simp [hb]),
    Fin.foldl_add_eq_sum]
  exact Fintype.sum_equiv (finCongr (by simp [ndim, ha])) _
    (fun k => a.toMatrix ha i k * (b.toMatrix hb)ᵀ k l) fun _ => rfl

/-! ### Square matrices -/

/-- The diagonal at offset `0` starts at row `0` and column `0`. -/
theorem diagStart_zero_eq : diagStart 0 = (0, 0) := by
  simp [diagStart]

/-- The diagonal at offset `0` of an `n × n` matrix has `n` entries. -/
theorem diagLength_self_zero (n : Nat) : diagLength n n 0 = n := by
  simp [diagLength, diagStart_zero_eq]

/-- `trace?` of a square matrix (offset `0`, axes `0` and `1`) is the 0-dimensional array of its
trace, over a commutative monoid when NumPy's pairwise sum starts from `0`. -/
theorem trace?_matrix [AddCommMonoid α] [PairwiseSumOps α]
    (hstart : (PairwiseSumOps.start : α) = 0) (a : NDArray α) {n : Nat} (ha : a.shape = [n, n]) :
    a.trace? = some (scalar (a.toMatrix ha).trace) := by
  have h2 : a.ndim = 2 := by simp [ndim, ha]
  have h0 : normalizeAxis a.ndim 0 = some 0 := by simp [normalizeAxis, h2]
  have h1 : normalizeAxis a.ndim 1 = some 1 := by simp [normalizeAxis, h2]
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1
    ((isSome_trace?_iff a 0 0 1).2 ⟨0, 1, h0, h1, zero_ne_one⟩)
  have hs : t.shape = [] := by
    rw [shape_trace? ht h0 h1, ha]
    rfl
  rw [ht, eq_scalar hs, getElem_trace?_matrix ht ha,
    sumRuns_eq_foldl add_assoc add_comm zero_add hstart, ← List.sum_eq_foldl, List.sum_ofFn]
  congr 2
  refine Fintype.sum_equiv (finCongr (diagLength_self_zero n)) _ _ fun y => ?_
  exact getElem_congr (by simp [diagStart_zero_eq]) _

/-- `diagonal?` of a square matrix (offset `0`, axes `0` and `1`) is `Matrix.diag`. -/
theorem diagonal?_matrix (a : NDArray α) {n : Nat} (ha : a.shape = [n, n]) :
    a.diagonal? = some (ofVec (a.toMatrix ha).diag) := by
  have h2 : a.ndim = 2 := by simp [ndim, ha]
  have h0 : normalizeAxis a.ndim 0 = some 0 := by simp [normalizeAxis, h2]
  have h1 : normalizeAxis a.ndim 1 = some 1 := by simp [normalizeAxis, h2]
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1
    ((isSome_diagonal?_iff a 0 0 1).2 ⟨0, 1, h0, h1, zero_ne_one⟩)
  have hs : d.shape = [n] := by
    rw [shape_diagonal? hd h0 h1, ha, List.getD_cons_zero, List.getD_cons_succ,
      List.getD_cons_zero, diagLength_self_zero]
    rfl
  rw [hd, Option.some_inj, eq_ofVec_iff hs]
  funext k
  rw [toVec_apply, getElem_congr (List.nil_append [k.val]).symm, getElem_diagonal? hd h0 h1]
  apply getElem_congr
  rw [diagSource, ha, List.length_cons, List.length_singleton, List.nil_append,
    show diagPerm 2 0 1 = List.range 2 from diagPerm_last 0, permuteSource_range (by simp)]
  simp [diagStart_zero_eq]

/-- `diag?` of a square matrix is `Matrix.diag`. -/
theorem diag?_matrix [Zero α] (a : NDArray α) {n : Nat} (ha : a.shape = [n, n]) :
    a.diag? = some (ofVec (a.toMatrix ha).diag) := by
  rw [diag?_of_ndim_two a (by simp [ndim, ha]), diagonal?_matrix a ha]

/-- `diag?` of a vector is `Matrix.diagonal`. -/
theorem diag?_vector [Zero α] (v : NDArray α) {n : Nat} (hv : v.shape = [n]) :
    v.diag? = some (ofMatrix (Matrix.diagonal (v.toVec hv))) := by
  have h1 : v.ndim = 1 := by simp [ndim, hv]
  have hs : (v.diagMatrix h1 0).shape = [n, n] := by simp [hv, diagStart_zero_eq]
  rw [diag?_of_ndim_one v h1, Option.some_inj, eq_ofMatrix_iff hs]
  ext i j
  rw [toMatrix_apply, getElem_diagMatrix, Matrix.diagonal_apply]
  simp only [diagStart_zero_eq, zero_le, Nat.sub_zero, true_and, Fin.ext_iff]
  split_ifs with h
  · exact getElem_congr (by rw [h]) _
  · rfl

/-- `identity n` is the identity matrix. -/
theorem identity_eq_ofMatrix [Zero α] [One α] (n : Nat) :
    (identity n : NDArray α) = ofMatrix (1 : Matrix (Fin n) (Fin n) α) := by
  rw [eq_ofMatrix_iff (shape_identity n)]
  ext i j
  simp [Matrix.one_apply, Fin.ext_iff, eq_comm]

/-- The matrix of `identity n` is the identity matrix. -/
theorem toMatrix_identity [Zero α] [One α] (n : Nat) :
    (identity n : NDArray α).toMatrix (shape_identity n) = 1 :=
  (eq_ofMatrix_iff (shape_identity n)).1 (identity_eq_ofMatrix n)

/-- `eye n n 0` is the identity matrix. -/
theorem eye_eq_ofMatrix [Zero α] [One α] (n : Nat) :
    (eye n n 0 : NDArray α) = ofMatrix (1 : Matrix (Fin n) (Fin n) α) := by
  rw [← identity_eq, identity_eq_ofMatrix]

/-! ### Outer and Kronecker products -/

/-- `outer` of two arrays is `Matrix.vecMulVec` of the flattened arrays: as NumPy's `outer`, it
flattens its arguments. -/
theorem outer_eq_ofMatrix_ravel [Mul α] (a b : NDArray α) :
    outer a b =
      ofMatrix (vecMulVec (a.ravel.toVec (shape_ravel a)) (b.ravel.toVec (shape_ravel b))) := by
  rw [eq_ofMatrix_iff (shape_outer a b)]
  ext i j
  rw [toMatrix_apply, getElem_outer, vecMulVec_apply, toVec_apply, toVec_apply, getElem_ravel,
    getElem_ravel, getElem_toArray, getElem_toArray]
  rfl

/-- `outer` of two vectors is `Matrix.vecMulVec`. -/
theorem outer_vector [Mul α] (a b : NDArray α) {m n : Nat} (ha : a.shape = [m])
    (hb : b.shape = [n]) : outer a b = ofMatrix (vecMulVec (a.toVec ha) (b.toVec hb)) := by
  rw [eq_ofMatrix_iff (by simp [ha, hb] : (outer a b).shape = [m, n])]
  ext i j
  rw [toMatrix_apply, getElem_outer, vecMulVec_apply, getElem_toArray_eq_toVec ha,
    getElem_toArray_eq_toVec hb]

/-- The shape of `kron` of two matrices of shapes `[m, n]` and `[p, q]`: `[m * p, n * q]`. -/
theorem shape_kron_matrix [Mul α] (a b : NDArray α) {m n p q : Nat} (ha : a.shape = [m, n])
    (hb : b.shape = [p, q]) : (a.kron b).shape = [m * p, n * q] := by
  simp [ha, hb, padLeft, ndim]

open Kronecker in
/-- `kron` of two matrices of shapes `[m, n]` and `[p, q]` is their Kronecker product, with the row
`(i, k)` numbered `i * p + k` and the column `(j, l)` numbered `j * q + l` (`finProdFinEquiv`), as
in NumPy. -/
theorem kron_matrix [Mul α] (a b : NDArray α) {m n p q : Nat} (ha : a.shape = [m, n])
    (hb : b.shape = [p, q]) :
    a.kron b = ofMatrix
      (reindex finProdFinEquiv finProdFinEquiv (a.toMatrix ha ⊗ₖ b.toMatrix hb)) := by
  rw [eq_ofMatrix_iff (shape_kron_matrix a b ha hb)]
  ext i j
  rw [toMatrix_apply, getElem_kron, reindex_apply, submatrix_apply, kroneckerMap_apply]
  congr 1
  · exact getElem_congr (by simp [ha, hb, ndim, padLeft]) _
  · exact getElem_congr (by simp [ha, hb, ndim, padLeft]) _

open Kronecker in
/-- The matrix of `kron` of two matrices is their Kronecker product, reindexed by
`finProdFinEquiv` (`kron_matrix`). -/
theorem toMatrix_kron [Mul α] (a b : NDArray α) {m n p q : Nat} (ha : a.shape = [m, n])
    (hb : b.shape = [p, q]) :
    (a.kron b).toMatrix (shape_kron_matrix a b ha hb) =
      reindex finProdFinEquiv finProdFinEquiv (a.toMatrix ha ⊗ₖ b.toMatrix hb) :=
  (eq_ofMatrix_iff _).1 (kron_matrix a b ha hb)

/-! ### Mathlib's results on Numeric's arrays -/

/-- `dot?` of two vectors is symmetric. -/
theorem dot?_comm [AddCommMonoid α] [CommMagma α] (a b : NDArray α) {n : Nat}
    (ha : a.shape = [n]) (hb : b.shape = [n]) : a.dot? b = b.dot? a := by
  rw [dot?_vector a b ha hb, dot?_vector b a hb ha, dotProduct_comm]

/-- The trace of `matmul a b` is the trace of `matmul b a`, when the multiplication of the entries
is commutative. -/
theorem trace?_matmul_comm [AddCommMonoid α] [CommMagma α] [PairwiseSumOps α]
    (hstart : (PairwiseSumOps.start : α) = 0) (a b : NDArray α) {m n : Nat}
    (ha : a.shape = [m, n]) (hb : b.shape = [n, m]) :
    (a.matmul b).trace? = (b.matmul a).trace? := by
  -- `matmul_eq_ofMatrix` asks for a semiring; `dot?` gives the product without it.
  have hab := (dot?_eq_matmul?_matrix a b ha hb).symm.trans (dot?_matrix a b ha hb)
  have hba := (dot?_eq_matmul?_matrix b a hb ha).symm.trans (dot?_matrix b a hb ha)
  rw [matmul_eq_of_matmul? hab, matmul_eq_of_matmul? hba, trace?_matrix hstart _ (shape_ofMatrix _),
    trace?_matrix hstart _ (shape_ofMatrix _), toMatrix_ofMatrix, toMatrix_ofMatrix, trace_mul_comm]

/-- The trace of the transpose of a square matrix is its trace. -/
theorem trace?_transpose [AddCommMonoid α] [PairwiseSumOps α]
    (hstart : (PairwiseSumOps.start : α) = 0) (a : NDArray α) {n : Nat} (ha : a.shape = [n, n]) :
    a.transpose.trace? = a.trace? := by
  rw [trace?_matrix hstart a ha, trace?_matrix hstart _ (shape_transpose_matrix a ha),
    toMatrix_transpose,
    trace_transpose]

/-- The trace of the Kronecker product of two square matrices is the product of their traces. -/
theorem trace?_kron [NonUnitalNonAssocSemiring α] [PairwiseSumOps α]
    (hstart : (PairwiseSumOps.start : α) = 0) (a b : NDArray α) {m n : Nat}
    (ha : a.shape = [m, m]) (hb : b.shape = [n, n]) :
    (a.kron b).trace? = some (scalar ((a.toMatrix ha).trace * (b.toMatrix hb).trace)) := by
  rw [kron_matrix a b ha hb, trace?_matrix hstart _ (shape_ofMatrix _), toMatrix_ofMatrix, trace,
    trace,
    trace, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  congr 2
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl

end NDArray

end Numeric
