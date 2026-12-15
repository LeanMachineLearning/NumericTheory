# NumericTheory

The theory companion of [Numeric](https://github.com/LeanMachineLearning/Numeric), Lean's NumPy.
NumericTheory identifies Numeric's arrays with Mathlib's objects, so that Mathlib's results
transfer to the executable arrays: arrays of a fixed shape as functions on their indices, 2-D
arrays as `Matrix`, reductions as `Finset.sum`, `matmul` as `Matrix.mul`.

This library depends on Mathlib and on Numeric. Numeric itself stays Mathlib-free.

## Status

Planning. See [PLAN.md](https://github.com/LeanMachineLearning/Numeric/blob/main/PLAN.md) in
Numeric for the design and the milestones.

## License

Apache 2.0, see [LICENSE](LICENSE).
