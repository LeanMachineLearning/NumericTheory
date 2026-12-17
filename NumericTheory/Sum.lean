/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import NumericTheory.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Take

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
* `Numeric.NDArray.getElem_sum_eq_sum`, `Numeric.NDArray.getElem_prod_eq_prod`: the entries of `sum`
  and `prod` along some axes are the sums and products of the fibers.
* `Numeric.NDArray.getElem_cumulativeSum_eq_sum`, `Numeric.NDArray.getElem_cumulativeProd_eq_prod`:
  the entries of `cumulativeSum` and `cumulativeProd` are partial sums and products along the axis.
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

/-- Over a commutative monoid, when NumPy's pairwise sum starts from `0`, `sum` folds `+` from `0`
over each fiber: the order of NumPy's pairwise summation does not matter. -/
theorem sum_eq_reduceAxes_add [AddCommMonoid α] [PairwiseSumOps α]
    (hstart : (PairwiseSumOps.start : α) = 0) (a : NDArray α) (axis : Option (List Int))
    (keepdims : Bool) : a.sum axis keepdims = a.reduceAxes (·.foldl (· + ·) 0) axis keepdims :=
  sum_eq_reduceAxes_foldl add_assoc add_comm zero_add hstart a axis keepdims

/-- The sum of all entries, when NumPy's pairwise sum starts from `0` (`PairwiseSumOps.ofZero`). -/
theorem sum_eq [AddCommMonoid α] [PairwiseSumOps α] (hstart : (PairwiseSumOps.start : α) = 0)
    (a : NDArray α) : a.sum = scalar (∑ i, a.toFun i) := by
  rw [sum_eq_reduceAxes_add hstart, reduceAxes_none, foldl_add_eq_sum]

/-- The product of all entries. -/
theorem prod_eq [CommMonoid α] (a : NDArray α) : a.prod = scalar (∏ i, a.toFun i) := by
  rw [prod_eq_reduceAxes, reduceAxes_none, foldl_mul_eq_prod]

/-- A sum over the valid multi-indices of the shape of `x`, reindexed by a shape equal to it. -/
theorem sum_toFun_eq [AddCommMonoid α] (x : NDArray α) {s : Shape} (hs : x.shape = s) :
    ∑ i, x.toFun i = ∑ i : Index s, x[i.val]'(hs ▸ i.property) :=
  Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => by rw [hs]) _ _ fun _ => rfl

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
over a commutative monoid when NumPy's pairwise sum starts from `0`: the order of the summation
does not matter. -/
theorem getElem_sum_eq_sum [AddCommMonoid α] [PairwiseSumOps α]
    (hstart : (PairwiseSumOps.start : α) = 0) (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.sum axis keepdims).shape) :
    (a.sum axis keepdims)[j] =
      ∑ k : Index (reducedShape m a.shape),
        a[interleave m (reduceKept m keepdims j) k.val]'(inBounds_interleave (length_axisMask h)
          (inBounds_reduceKept (by
            rwa [sum_eq_reduceAxes_add hstart, reduceAxes_eq _ a h, shape_reduce] at hj))
          k.property) := by
  rw [getElem_of_eq (by rw [sum_eq_reduceAxes_add hstart, reduceAxes_eq _ a h]),
    getElem_reduce_foldl_add]

/-- A product over the valid multi-indices of the shape of `x`, reindexed by a shape equal to
it. -/
theorem prod_toFun_eq [CommMonoid α] (x : NDArray α) {s : Shape} (hs : x.shape = s) :
    ∏ i, x.toFun i = ∏ i : Index s, x[i.val]'(hs ▸ i.property) :=
  Fintype.prod_equiv (Equiv.subtypeEquivRight fun _ => by rw [hs]) _ _ fun _ => rfl

/-- The entry of a product along some axes is the product of the entries of its fiber: the entries
of `a` whose kept coordinates are those of `j`. -/
theorem getElem_reduce_foldl_mul [CommMonoid α] (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.reduce (·.foldl (· * ·) 1) m hm keepdims).shape) :
    (a.reduce (·.foldl (· * ·) 1) m hm keepdims)[j] =
      ∏ k : Index (reducedShape m a.shape),
        a[interleave m (reduceKept m keepdims j) k.val]'(inBounds_interleave hm
          (inBounds_reduceKept (by rwa [shape_reduce] at hj)) k.property) := by
  rw [getElem_reduce, foldl_mul_eq_prod, prod_toFun_eq _ (shape_fiber ..)]
  congr 1
  funext k
  rw [getElem_fiber]

/-- The entries of `a.prod axis keepdims` are the products (`Finset.prod`) of the entries of the
fibers, over a commutative monoid: the order of the left fold does not matter. -/
theorem getElem_prod_eq_prod [CommMonoid α] (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.prod axis keepdims).shape) :
    (a.prod axis keepdims)[j] =
      ∏ k : Index (reducedShape m a.shape),
        a[interleave m (reduceKept m keepdims j) k.val]'(inBounds_interleave (length_axisMask h)
          (inBounds_reduceKept (by
            rwa [prod_eq_reduceAxes, reduceAxes_eq _ a h, shape_reduce] at hj))
          k.property) := by
  rw [getElem_of_eq (by rw [prod_eq_reduceAxes, reduceAxes_eq _ a h]), getElem_reduce_foldl_mul]

end NDArray

/-! ### Cumulative sums and products -/

/-- A left fold of `*` from `x` is `x` times the product. -/
@[to_additive /-- A left fold of `+` from `x` is `x` plus the sum. -/]
theorem _root_.List.foldl_mul_eq_mul_prod {M : Type*} [Monoid M] (x : M) :
    ∀ l : List M, l.foldl (· * ·) x = x * l.prod
  | [] => by simp
  | y :: l => by rw [List.foldl_cons, List.foldl_mul_eq_mul_prod, List.prod_cons, mul_assoc]

/-- Folding `*` over a list from its first element is its product. -/
@[to_additive /-- Folding `+` over a list from its first element is its sum. -/]
theorem foldFirstList_mul_eq_prod {M : Type*} [Monoid M] :
    ∀ l : List M, foldFirstList (· * ·) 1 l = l.prod
  | [] => rfl
  | x :: l => by rw [foldFirstList, List.prod_cons, List.foldl_mul_eq_mul_prod]

namespace NDArray

variable {α : Type*} [Storage α]

/-- The multi-indices of the line along `k` through an entry of a cumulative fold, up to that entry,
are valid. -/
theorem inBounds_set_of_cumulativeShape {s : Shape} {k : Nat} {hk : k < s.length}
    {includeInitial : Bool} {j : List Nat}
    (hj : InBounds j (cumulativeShape s k hk includeInitial)) {t : Nat}
    (ht : t < j[k]'(lt_length_of_inBounds_set hk hj) + if includeInitial then 0 else 1) :
    InBounds (j.set k t) s :=
  inBounds_set_of_lt hk hj (by have := getElem_lt_of_cumulativeShape hj; lia)

/-- The entries of a cumulative product along the axis `k` are partial products along the axis: the
entry at `j` is the product of the entries `a[j.set k t]` for `t ≤ j[k]` (`t < j[k]` with
`includeInitial`), over a commutative monoid. -/
theorem getElem_cumulativeProd_eq_prod [CommMonoid α] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool) (j : List Nat)
    (hj : InBounds j (a.cumulativeProd k hk includeInitial).shape) :
    (a.cumulativeProd k hk includeInitial)[j] =
      ∏ t : Fin (j[k]'(lt_length_of_inBounds_set hk (show InBounds j
          (cumulativeShape a.shape k hk includeInitial) by simpa using hj)) +
          if includeInitial then 0 else 1),
        a[j.set k t]'(inBounds_set_of_cumulativeShape (show InBounds j
          (cumulativeShape a.shape k hk includeInitial) by simpa using hj) t.isLt) := by
  have hc : InBounds j (cumulativeShape a.shape k hk includeInitial) := by simpa using hj
  have hle := getElem_lt_of_cumulativeShape hc
  rw [getElem_cumulativeProd, foldFirstList_mul_eq_prod, line,
    ← Fin.ofFn_take_eq_take_ofFn (by lia), List.prod_ofFn]
  refine Fintype.prod_congr _ _ fun t => ?_
  simp only [Fin.take_apply, Fin.val_castLE]
  exact getElem_congr (by rw [List.set_set]) _

/-- The entries of a cumulative sum along the axis `k` are partial sums along the axis: the entry
at `j` is the sum of the entries `a[j.set k t]` for `t ≤ j[k]` (`t < j[k]` with `includeInitial`),
over a commutative monoid. -/
theorem getElem_cumulativeSum_eq_sum [AddCommMonoid α] (a : NDArray α) (k : Nat)
    (hk : k < a.ndim) (includeInitial : Bool) (j : List Nat)
    (hj : InBounds j (a.cumulativeSum k hk includeInitial).shape) :
    (a.cumulativeSum k hk includeInitial)[j] =
      ∑ t : Fin (j[k]'(lt_length_of_inBounds_set hk (show InBounds j
          (cumulativeShape a.shape k hk includeInitial) by simpa using hj)) +
          if includeInitial then 0 else 1),
        a[j.set k t]'(inBounds_set_of_cumulativeShape (show InBounds j
          (cumulativeShape a.shape k hk includeInitial) by simpa using hj) t.isLt) := by
  have hc : InBounds j (cumulativeShape a.shape k hk includeInitial) := by simpa using hj
  have hle := getElem_lt_of_cumulativeShape hc
  rw [getElem_cumulativeSum, foldFirstList_add_eq_sum, line,
    ← Fin.ofFn_take_eq_take_ofFn (by lia), List.sum_ofFn]
  refine Fintype.sum_congr _ _ fun t => ?_
  simp only [Fin.take_apply, Fin.val_castLE]
  exact getElem_congr (by rw [List.set_set]) _

end NDArray

end Numeric
