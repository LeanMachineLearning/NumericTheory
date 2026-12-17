# NumericTheory

The theory companion of [Numeric](https://github.com/LeanMachineLearning/Numeric), Lean's NumPy.
NumericTheory identifies Numeric's arrays with Mathlib's objects, so that Mathlib's results
transfer to the executable arrays: arrays of a fixed shape as functions on their indices, 2-D
arrays as `Matrix`, reductions as `Finset.sum`, `matmul` as `Matrix.mul`.

This library depends on Mathlib and on Numeric. Numeric itself stays Mathlib-free.

As Hex's standards ask (see Numeric's `AGENTS.md`), NumericTheory builds and reads arrays through
their API only (`shape`, `a[i]`, `toArray`, `ofFn`, `NDArray.ext` and the operations), never through
the fields or the constructor of `NDArray`, so that Numeric can change its storage: CI checks every
file but `NumericTheory/Basic.lean`.

## Contents

* `Basic`: the valid multi-indices `Index s` of a shape; arrays as functions on them
  (`funEquiv`), 1-dimensional arrays as `Fin n → α` (`toVec`), 2-dimensional arrays as matrices
  (`toMatrix`, `matrixEquiv`); `transpose` as `Matrix.transpose`.
* `Sum`: `sum` and `prod`, over all axes or along some, as `Finset.sum` and `Finset.prod`;
  cumulative sums and products as partial sums and products.
* `Matmul`: `matmul` as `Matrix.mul`; the entries of stacked products and of `tensordot` as finite
  sums.
* `Linalg`: `dot`, `inner`, `vdot`, `vecdot` as `dotProduct` (`vdot` and `vecdot` conjugate their
  first argument, as NumPy); products of matrices and vectors as
  `mulVec` and `vecMul`; `trace`, `diagonal`, `diag`, `identity`, `eye`, `outer` and `kron` as
  `Matrix.trace`, `Matrix.diag`, `Matrix.diagonal`, `1`, `vecMulVec` and the Kronecker product.
  Mathlib's results then apply, e.g. `trace?_matmul_comm` and `trace?_kron`.
* `Algebra`: the elementwise operations of arrays of the same shape as pointwise operations, and
  multiplication by a 0-dimensional array as scaling. `NDArray.OfShape s α`, the arrays of shape
  `s`, is an `AddCommGroup` and a `Module` whose operations are Numeric's own, linearly equivalent
  to functions and to matrices; on square shapes it is a `Ring` with `matmul` and `identity`, and
  `matrixRingEquiv` identifies it with `Matrix`. Hence the laws of `matmul`: associativity,
  distributivity, transpose of a product, identity.

The theorems hold over the weakest algebraic class that works, for every element type: over floats,
whose operations are not associative, only the statements that need no algebraic law apply.

Lean and Mathlib v4.37.0; Numeric is pinned to its `main`. See
[PLAN.md](https://github.com/LeanMachineLearning/Numeric/blob/main/PLAN.md) in Numeric for the design.

## License

Apache 2.0, see [LICENSE](LICENSE).
