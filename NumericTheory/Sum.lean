/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import NumericTheory.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Sums and products

Numeric's `sum` and `prod` fold the entries in row-major order from `0` and `1`. Over a commutative
monoid the order does not matter, and they are `Finset.sum` and `Finset.prod` over the valid
multi-indices.

## Main statements

* `Numeric.NDArray.foldl_add_eq_sum`: folding `+` from `0` sums the entries.
* `Numeric.NDArray.sum_eq`, `Numeric.NDArray.prod_eq`: `sum` and `prod` over all axes.
* `Numeric.NDArray.getElem_reduce_foldl_add`: the entries of a sum along some axes are the sums of
  the fibers.
-/

@[expose] public section

namespace Numeric

namespace NDArray

universe u

variable {α : Type u} [Storage α]

/-- The sum of the entries of an array, in row-major order, as a `Finset.sum` over its positions. -/
theorem sum_toList_eq [AddCommMonoid α] (a : NDArray α) :
    a.toList.sum = ∑ k : Fin a.toArray.size, a.toArray[k] := by
  rw [← List.sum_ofFn, toList]
  congr 1
  apply List.ext_getElem <;> simp

theorem prod_toList_eq [CommMonoid α] (a : NDArray α) :
    a.toList.prod = ∏ k : Fin a.toArray.size, a.toArray[k] := by
  rw [← List.prod_ofFn, toList]
  congr 1
  apply List.ext_getElem <;> simp

/-- The bijection between the valid multi-indices of the shape of `a` and the positions of its
entries. -/
def positionEquiv (a : NDArray α) : Index a.shape ≃ Fin a.toArray.size :=
  (indexEquiv a.shape).trans (finCongr (size_toArray a).symm)

theorem toFun_eq_toArray (a : NDArray α) (i : Index a.shape) :
    a.toFun i = a.toArray[(positionEquiv a i : Nat)] :=
  getElem_eq_toArray a i.val i.property

/-- Folding `+` from `0` over the entries, in any order fixed by the array, is their sum. -/
theorem foldl_add_eq_sum [AddCommMonoid α] (a : NDArray α) :
    a.foldl (· + ·) 0 = ∑ i, a.toFun i := by
  rw [foldl_eq, ← Array.foldl_toList, ← List.sum_eq_foldl, ← toList, sum_toList_eq]
  exact (Fintype.sum_equiv (positionEquiv a) _ _ fun i => (toFun_eq_toArray a i)).symm

/-- Folding `*` from `1` over the entries is their product. -/
theorem foldl_mul_eq_prod [CommMonoid α] (a : NDArray α) :
    a.foldl (· * ·) 1 = ∏ i, a.toFun i := by
  rw [foldl_eq, ← Array.foldl_toList, ← List.prod_eq_foldl, ← toList, prod_toList_eq]
  exact (Fintype.prod_equiv (positionEquiv a) _ _ fun i => (toFun_eq_toArray a i)).symm

/-- The sum of all entries. -/
theorem sum_eq [AddCommMonoid α] (a : NDArray α) : a.sum = scalar (∑ i, a.toFun i) := by
  rw [sum_eq_reduceAxes, reduceAxes_none, foldl_add_eq_sum]

/-- The product of all entries. -/
theorem prod_eq [CommMonoid α] (a : NDArray α) : a.prod = scalar (∏ i, a.toFun i) := by
  rw [prod_eq_reduceAxes, reduceAxes_none, foldl_mul_eq_prod]

/-- A sum over the valid multi-indices of the shape of `x`, reindexed by a shape equal to it. -/
theorem sum_toFun_eq [AddCommMonoid α] (x : NDArray α) {s : Shape} (hs : x.shape = s) :
    ∑ i, x.toFun i = ∑ i : Index s, x[i.val]'(hs ▸ i.property) := by
  obtain ⟨xs, xb, hx⟩ := x
  simp only at hs
  subst hs
  rfl

/-- The entry of a sum along some axes is the sum of the entries of its fiber: the entries of `a`
whose kept coordinates are those of `j`. -/
theorem getElem_reduce_foldl_add [AddCommMonoid α] (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.reduce (·.foldl (· + ·) 0) m hm keepdims).shape) :
    (a.reduce (·.foldl (· + ·) 0) m hm keepdims)[j] =
      ∑ k : Index (reducedShape m a.shape),
        a[interleave m (reduceKept m keepdims j) k.val]'(inBounds_interleave hm
          (inBounds_reduceKept (by rwa [shape_reduce] at hj)) k.property) := by
  rw [getElem_reduce, foldl_add_eq_sum, sum_toFun_eq _ (shape_fiber ..)]
  congr 1
  funext k
  rw [getElem_fiber]

/-- The entries of `a.sum axis keepdims` are the sums (`Finset.sum`) of the entries of the fibers,
over a commutative monoid: the order of the left fold of `getElem_sum` does not matter. -/
theorem getElem_sum_eq_sum [AddCommMonoid α] (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.sum axis keepdims).shape) :
    (a.sum axis keepdims)[j] =
      ∑ k : Index (reducedShape m a.shape),
        a[interleave m (reduceKept m keepdims j) k.val]'(inBounds_interleave (length_axisMask h)
          (inBounds_reduceKept (by
            rwa [sum_eq_reduceAxes, reduceAxes_eq _ a h, shape_reduce] at hj))
          k.property) := by
  rw [getElem_of_eq (by rw [sum_eq_reduceAxes, reduceAxes_eq _ a h]), getElem_reduce_foldl_add]

end NDArray

end Numeric
