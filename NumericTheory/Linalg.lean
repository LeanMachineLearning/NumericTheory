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

Numeric's vector and matrix operations are Mathlib's.
-/

@[expose] public section

namespace Numeric

namespace NDArray

open Matrix

universe u

variable {α : Type u} [Storage α]

/-! ### Identifying arrays -/

theorem eq_nil_of_inBounds_nil {i : List Nat} (h : InBounds i []) : i = [] := by
  match i, h with
  | [], _ => rfl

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

/-- An array of shape `[m, n]` is `ofMatrix M` exactly when its matrix is `M`. -/
theorem eq_ofMatrix_iff {c : NDArray α} {m n : Nat} (hc : c.shape = [m, n])
    {M : Matrix (Fin m) (Fin n) α} : c = ofMatrix M ↔ c.toMatrix hc = M := by
  constructor
  · rintro rfl
    exact toMatrix_ofMatrix M
  · rintro rfl
    exact (ofMatrix_toMatrix c hc).symm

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

/-- `inner?` of two vectors is the 0-dimensional array of their dot product. -/
theorem inner?_vector [AddCommMonoid α] [Mul α] (a b : NDArray α) {n : Nat} (ha : a.shape = [n])
    (hb : b.shape = [n]) : a.inner? b = some (scalar (a.toVec ha ⬝ᵥ b.toVec hb)) := by
  rw [inner?_eq_dot?_of_ndim_eq_one a (by simp [ndim, hb]), dot?_vector a b ha hb]

/-- `matmul?` of two vectors is the 0-dimensional array of their dot product. -/
theorem matmul?_vector [AddCommMonoid α] [Mul α] (a b : NDArray α) {n : Nat}
    (ha : a.shape = [n]) (hb : b.shape = [n]) :
    a.matmul? b = some (scalar (a.toVec ha ⬝ᵥ b.toVec hb)) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ((isSome_matmul?_vector_iff ha hb).2 rfl)
  rw [hc, eq_scalar (shape_matmul?_vector hc ha hb), getElem_matmul?_vector hc ha hb,
    Fin.foldl_add_eq_sum]
  rfl

/-- `vecdot?` of two vectors is the 0-dimensional array of their dot product. As the array API's
`vecdot` for real entries, it does not conjugate the entries of `a`. -/
theorem vecdot?_vector [AddCommMonoid α] [Mul α] (a b : NDArray α) {n : Nat} (ha : a.shape = [n])
    (hb : b.shape = [n]) : a.vecdot? b = some (scalar (a.toVec ha ⬝ᵥ b.toVec hb)) := by
  obtain ⟨sa, ba, hsa⟩ := a
  obtain ⟨sb, bb, hsb⟩ := b
  dsimp only at ha hb
  subst ha hb
  have hk : normalizeAxis 1 (-1) = some 0 := by decide
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    ((isSome_vecdot?_iff ⟨[n], ba, hsa⟩ ⟨[n], bb, hsb⟩ (-1)).2 ⟨0, 0, hk, hk, rfl, rfl⟩)
  have hs := shape_vecdot? hc hk hk (r := []) rfl
  rw [hc, eq_scalar hs, getElem_vecdot? hc hk hk rfl, Fin.foldl_add_eq_sum]
  rfl

/-- `vdot?` of two arrays with the same number of entries is the 0-dimensional array of the dot
product of the flattened arrays: the sum of the products of their entries in row-major order. -/
theorem vdot?_eq_dotProduct_ravel [AddCommMonoid α] [Mul α] (a b : NDArray α)
    (h : a.shape.size = b.shape.size) :
    a.vdot? b = some (scalar (a.ravel.toVec (shape_ravel a) ⬝ᵥ
      b.ravel.toVec (by rw [shape_ravel, h]))) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ((isSome_vdot?_iff a b).2 h)
  rw [hc, eq_scalar (shape_vdot? hc), getElem_vdot? hc, Fin.foldl_add_eq_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [toVec_apply, getElem_ravel, getElem_toArray]
  rfl

/-- `vdot?` of two vectors is the 0-dimensional array of their dot product. -/
theorem vdot?_vector [AddCommMonoid α] [Mul α] (a b : NDArray α) {n : Nat} (ha : a.shape = [n])
    (hb : b.shape = [n]) : a.vdot? b = some (scalar (a.toVec ha ⬝ᵥ b.toVec hb)) := by
  obtain ⟨sa, ba, hsa⟩ := a
  obtain ⟨sb, bb, hsb⟩ := b
  dsimp only at ha hb
  subst ha hb
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    ((isSome_vdot?_iff ⟨[n], ba, hsa⟩ ⟨[n], bb, hsb⟩).2 rfl)
  rw [hc, eq_scalar (shape_vdot? hc), getElem_vdot? hc, Fin.foldl_add_eq_sum]
  congr 2
  refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun k => ?_
  simp only [toVec_apply, getElem_toArray]
  congr 1 <;> exact getElem_congr (unflattenIndex_singleton _ _) _

/-! ### Products of matrices and vectors -/

/-- `matmul?` of a matrix and a vector is `Matrix.mulVec`. -/
theorem matmul?_matrix_vector [NonUnitalNonAssocSemiring α] (a b : NDArray α) {p n : Nat}
    (ha : a.shape = [p, n]) (hb : b.shape = [n]) :
    a.matmul? b = some (ofVec (a.toMatrix ha *ᵥ b.toVec hb)) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    ((isSome_matmul?_vector_right_iff (A := []) ha hb).2 rfl)
  have hs : c.shape = [p] := shape_matmul?_vector_right (A := []) hc ha hb
  rw [hc, Option.some_inj, eq_ofVec_iff hs]
  funext i
  rw [toVec_apply, getElem_congr (List.nil_append [i.val]).symm,
    getElem_matmul?_vector_right (A := []) (I := []) hc ha hb, Fin.foldl_add_eq_sum]
  rfl

/-- `matmul?` of a vector and a matrix is `Matrix.vecMul`. -/
theorem matmul?_vector_matrix [NonUnitalNonAssocSemiring α] (a b : NDArray α) {n q : Nat}
    (ha : a.shape = [n]) (hb : b.shape = [n, q]) :
    a.matmul? b = some (ofVec (a.toVec ha ᵥ* b.toMatrix hb)) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    ((isSome_matmul?_vector_left_iff (B := []) ha hb).2 rfl)
  have hs : c.shape = [q] := shape_matmul?_vector_left (B := []) hc ha hb
  rw [hc, Option.some_inj, eq_ofVec_iff hs]
  funext l
  rw [toVec_apply, getElem_congr (List.nil_append [l.val]).symm,
    getElem_matmul?_vector_left (B := []) (J := []) hc ha hb, Fin.foldl_add_eq_sum]
  rfl

/-- `dot?` of a matrix and a vector is `Matrix.mulVec`. -/
theorem dot?_matrix_vector [NonUnitalNonAssocSemiring α] (a b : NDArray α) {p n : Nat}
    (ha : a.shape = [p, n]) (hb : b.shape = [n]) :
    a.dot? b = some (ofVec (a.toMatrix ha *ᵥ b.toVec hb)) := by
  obtain ⟨sa, ba, hsa⟩ := a
  obtain ⟨sb, bb, hsb⟩ := b
  dsimp only at ha hb
  subst ha hb
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    ((isSome_dot?_iff ⟨[p, n], ba, hsa⟩ ⟨[n], bb, hsb⟩).2 (Or.inr (Or.inr rfl)))
  have hs : c.shape = [p] := shape_dot?_vector_right hc (by simp [ndim]) rfl
  rw [hc, Option.some_inj, eq_ofVec_iff hs]
  funext i
  rw [toVec_apply, getElem_dot?_vector_right hc (by simp [ndim]) rfl, Fin.foldl_add_eq_sum]
  rfl

/-- `dot?` of a vector and a matrix is `Matrix.vecMul`. -/
theorem dot?_vector_matrix [NonUnitalNonAssocSemiring α] (a b : NDArray α) {n q : Nat}
    (ha : a.shape = [n]) (hb : b.shape = [n, q]) :
    a.dot? b = some (ofVec (a.toVec ha ᵥ* b.toMatrix hb)) := by
  obtain ⟨sa, ba, hsa⟩ := a
  obtain ⟨sb, bb, hsb⟩ := b
  dsimp only at ha hb
  subst ha hb
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    ((isSome_dot?_iff ⟨[n], ba, hsa⟩ ⟨[n, q], bb, hsb⟩).2 (Or.inr (Or.inr rfl)))
  have hs : c.shape = [q] := shape_dot? hc (by simp [ndim]) (by simp [ndim])
  rw [hc, Option.some_inj, eq_ofVec_iff hs]
  funext l
  rw [toVec_apply, getElem_congr (List.nil_append [l.val]).symm,
    getElem_dot? hc (by simp [ndim]) (by simp [ndim]) (i := []) (j := [l.val]) trivial
      ⟨l.isLt, trivial⟩, Fin.foldl_add_eq_sum]
  rfl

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

end NDArray

end Numeric
