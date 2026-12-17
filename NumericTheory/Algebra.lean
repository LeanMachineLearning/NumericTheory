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

The arrays of shape `s` form the type `NDArray.OfShape s α`. With Numeric's operations it is an
additive group and a module, and `funEquiv s` is a linear equivalence with the functions on the
valid multi-indices of `s`. The instances are pulled back along `funEquiv s`
(`Function.Injective.addCommGroup`, …), so that their operations are Numeric's: the sum of two
arrays of shape `s` is their sum `+` as arrays, and so on. For a square shape `[n, n]`, `matmul`
and `identity n` make it a ring, and `matrixEquiv n n` is a ring isomorphism with the `n × n`
matrices. Over a semiring, Mathlib's matrix laws then hold for `matmul` of arrays.

## Main definitions

* `Numeric.NDArray.OfShape s α`: the arrays of shape `s`, an `AddCommGroup`, a `Module`, and a
  `Ring` for `s = [n, n]`.
* `Numeric.NDArray.funAddEquiv`, `Numeric.NDArray.funLinearEquiv`: `funEquiv` as an additive and a
  linear equivalence.
* `Numeric.NDArray.matrixLinearEquiv`, `Numeric.NDArray.matrixRingEquiv`: `matrixEquiv` as a
  linear equivalence and a ring isomorphism.

## Main statements

* `Numeric.NDArray.shape_add_of_shape_eq`, …: the operations keep a common shape.
* `Numeric.NDArray.toMatrix_add`, `toMatrix_sub`, `toMatrix_neg`: on matrices, the operations are
  the pointwise ones; `Numeric.NDArray.toMatrix_mul`: `*` is the Hadamard product.
* `Numeric.NDArray.toVec_add`, …: the same on vectors.
* `Numeric.NDArray.getElem_scalar_mul`, `Numeric.NDArray.toMatrix_scalar_mul`,
  `Numeric.NDArray.toVec_scalar_mul`: multiplying by `scalar c` is `c • ·`.
* `Numeric.NDArray.funEquiv_add`, …, `Numeric.NDArray.matrixEquiv_mul`, …: the identifications
  map Numeric's operations to Mathlib's.
* `Numeric.NDArray.matmul_assoc`, `matmul_add`, `add_matmul`, `transpose_matmul`,
  `identity_matmul`, `matmul_identity`, `scalar_mul_matmul`, `matmul_scalar_mul`: the matrix laws
  for `matmul`.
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

/-! ### Arrays of a fixed shape -/

/-- The arrays of shape `s`. With Numeric's operations (`+`, `-`, negation, `zeros s`, and
`mapSame (c • ·)` for the scalar multiplication), they form an additive group and a module,
identified with the functions on the valid multi-indices of `s` by `funEquiv s`. For `s = [n, n]`,
with `matmul` and `identity n`, they form a ring, identified with the `n × n` matrices by
`matrixEquiv n n`.

The zero is `zeros s`, not the numeral `0 : NDArray α`, which is the 0-dimensional `scalar 0`;
and the product of `OfShape [n, n] α` is `matmul`, not the entrywise `*` of `NDArray α`. -/
abbrev OfShape (s : Shape) (α : Type u) [Storage α] : Type u := {a : NDArray α // a.shape = s}

namespace OfShape

variable {s : Shape}

instance [Zero α] : Zero (OfShape s α) := ⟨⟨zeros s, shape_zeros s⟩⟩

instance [Add α] : Add (OfShape s α) :=
  ⟨fun a b => ⟨a.val + b.val, shape_add_of_shape_eq a.property b.property⟩⟩

instance [Neg α] : Neg (OfShape s α) := ⟨fun a => ⟨-a.val, (shape_neg a.val).trans a.property⟩⟩

instance [Sub α] : Sub (OfShape s α) :=
  ⟨fun a b => ⟨a.val - b.val, shape_sub_of_shape_eq a.property b.property⟩⟩

/-- The scalar multiplication of arrays of shape `s`, entry by entry. For `R = α`, it is the
multiplication by the 0-dimensional array `scalar c` (`val_smul_eq_scalar_mul`). -/
instance {R : Type*} [SMul R α] : SMul R (OfShape s α) :=
  ⟨fun c a => ⟨mapSame (c • ·) a.val, (shape_mapSame _ a.val).trans a.property⟩⟩

@[simp] theorem val_zero [Zero α] : (0 : OfShape s α).val = zeros s := rfl

@[simp] theorem val_add [Add α] (a b : OfShape s α) : (a + b).val = a.val + b.val := rfl

@[simp] theorem val_neg [Neg α] (a : OfShape s α) : (-a).val = -a.val := rfl

@[simp] theorem val_sub [Sub α] (a b : OfShape s α) : (a - b).val = a.val - b.val := rfl

@[simp] theorem val_smul {R : Type*} [SMul R α] (c : R) (a : OfShape s α) :
    (c • a).val = mapSame (c • ·) a.val := rfl

/-- The scalar multiplication by `c : α` is the multiplication by the 0-dimensional array
`scalar c`. -/
theorem val_smul_eq_scalar_mul [Mul α] (c : α) (a : OfShape s α) :
    (c • a).val = scalar c * a.val := by
  refine NDArray.ext (by simp) fun j h₁ h₂ => ?_
  simp only [val_smul, getElem_mapSame, getElem_scalar_mul, smul_eq_mul]
  rfl

end OfShape

open OfShape

section FunEquiv

variable {s : Shape}

theorem funEquiv_apply' (a : OfShape s α) (i : Index s) :
    funEquiv s a i = a.val[i.val]'(by rw [a.property]; exact i.property) := rfl

@[simp] theorem funEquiv_zero [Zero α] : funEquiv s (0 : OfShape s α) = 0 := by
  funext i
  simp [funEquiv_apply']

@[simp] theorem funEquiv_add [Add α] (a b : OfShape s α) :
    funEquiv s (a + b) = funEquiv s a + funEquiv s b := by
  funext i
  simp only [funEquiv_apply', Pi.add_apply, val_add]
  exact getElem_add_of_shape_eq (a.property.trans b.property.symm) _ _

@[simp] theorem funEquiv_neg [Neg α] (a : OfShape s α) : funEquiv s (-a) = -funEquiv s a := by
  funext i
  simp only [funEquiv_apply', Pi.neg_apply, val_neg]
  exact getElem_neg a.val _ _

@[simp] theorem funEquiv_sub [Sub α] (a b : OfShape s α) :
    funEquiv s (a - b) = funEquiv s a - funEquiv s b := by
  funext i
  simp only [funEquiv_apply', Pi.sub_apply, val_sub]
  exact getElem_sub_of_shape_eq (a.property.trans b.property.symm) _ _

@[simp] theorem funEquiv_smul {R : Type*} [SMul R α] (c : R) (a : OfShape s α) :
    funEquiv s (c • a) = c • funEquiv s a := by
  funext i
  simp only [funEquiv_apply', Pi.smul_apply, val_smul]
  exact getElem_mapSame _ a.val _ _

instance [AddMonoid α] : AddMonoid (OfShape s α) :=
  Function.Injective.addMonoid (M₁ := OfShape s α) (funEquiv s) (funEquiv s).injective
    funEquiv_zero funEquiv_add fun _ _ => funEquiv_smul _ _

instance [AddCommMonoid α] : AddCommMonoid (OfShape s α) :=
  Function.Injective.addCommMonoid (M₁ := OfShape s α) (funEquiv s) (funEquiv s).injective
    funEquiv_zero funEquiv_add fun _ _ => funEquiv_smul _ _

instance [AddGroup α] : AddGroup (OfShape s α) :=
  Function.Injective.addGroup (M₁ := OfShape s α) (funEquiv s) (funEquiv s).injective
    funEquiv_zero funEquiv_add funEquiv_neg funEquiv_sub (fun _ _ => funEquiv_smul _ _)
    fun _ _ => funEquiv_smul _ _

instance [AddCommGroup α] : AddCommGroup (OfShape s α) :=
  Function.Injective.addCommGroup (M₁ := OfShape s α) (funEquiv s) (funEquiv s).injective
    funEquiv_zero funEquiv_add funEquiv_neg funEquiv_sub (fun _ _ => funEquiv_smul _ _)
    fun _ _ => funEquiv_smul _ _

variable (s) in
/-- The arrays of shape `s` are the functions on the valid multi-indices of `s`, as additive
groups. -/
def funAddEquiv [Add α] : OfShape s α ≃+ (Index s → α) :=
  { funEquiv s with map_add' := funEquiv_add }

@[simp] theorem coe_funAddEquiv [Add α] : ⇑(funAddEquiv s : OfShape s α ≃+ _) = funEquiv s := rfl

instance {R : Type*} [Monoid R] [AddMonoid α] [DistribMulAction R α] :
    DistribMulAction R (OfShape s α) :=
  Function.Injective.distribMulAction (funAddEquiv s : OfShape s α ≃+ _).toAddMonoidHom
    (funEquiv s).injective funEquiv_smul

instance {R : Type*} [Semiring R] [AddCommMonoid α] [Module R α] : Module R (OfShape s α) :=
  Function.Injective.module R (funAddEquiv s : OfShape s α ≃+ _).toAddMonoidHom
    (funEquiv s).injective funEquiv_smul

/-- The arrays of shape `s` are the functions on the valid multi-indices of `s`, as modules. -/
def funLinearEquiv (R : Type*) (s : Shape) [Semiring R] [AddCommMonoid α] [Module R α] :
    OfShape s α ≃ₗ[R] (Index s → α) :=
  { funAddEquiv s with map_smul' := funEquiv_smul }

@[simp] theorem coe_funLinearEquiv {R : Type*} [Semiring R] [AddCommMonoid α] [Module R α] :
    ⇑(funLinearEquiv R s : OfShape s α ≃ₗ[R] _) = funEquiv s := rfl

end FunEquiv

/-! ### Matrices of a fixed shape -/

section MatrixEquiv

variable {m n : Nat}

theorem matrixEquiv_apply' (a : OfShape [m, n] α) :
    matrixEquiv m n a = a.val.toMatrix a.property := rfl

@[simp] theorem matrixEquiv_mk (a : NDArray α) (h : a.shape = [m, n]) :
    matrixEquiv m n ⟨a, h⟩ = a.toMatrix h := rfl

@[simp] theorem matrixEquiv_zero [Zero α] : matrixEquiv m n (0 : OfShape [m, n] α) = 0 := by
  ext i j
  simp [matrixEquiv_apply']

@[simp] theorem matrixEquiv_add [Add α] (a b : OfShape [m, n] α) :
    matrixEquiv m n (a + b) = matrixEquiv m n a + matrixEquiv m n b :=
  toMatrix_add a.property b.property

@[simp] theorem matrixEquiv_neg [Neg α] (a : OfShape [m, n] α) :
    matrixEquiv m n (-a) = -matrixEquiv m n a :=
  toMatrix_neg a.property

@[simp] theorem matrixEquiv_sub [Sub α] (a b : OfShape [m, n] α) :
    matrixEquiv m n (a - b) = matrixEquiv m n a - matrixEquiv m n b :=
  toMatrix_sub a.property b.property

@[simp] theorem matrixEquiv_smul {R : Type*} [SMul R α] (c : R) (a : OfShape [m, n] α) :
    matrixEquiv m n (c • a) = c • matrixEquiv m n a := by
  ext i j
  simp only [matrixEquiv_apply', toMatrix_apply, Matrix.smul_apply, val_smul]
  exact getElem_mapSame _ a.val _ _

/-- The arrays of shape `[m, n]` are the `m × n` matrices, as modules. -/
def matrixLinearEquiv (R : Type*) (m n : Nat) [Semiring R] [AddCommMonoid α] [Module R α] :
    OfShape [m, n] α ≃ₗ[R] Matrix (Fin m) (Fin n) α :=
  { matrixEquiv m n with
    map_add' := matrixEquiv_add
    map_smul' := matrixEquiv_smul }

@[simp] theorem coe_matrixLinearEquiv {R : Type*} [Semiring R] [AddCommMonoid α] [Module R α] :
    ⇑(matrixLinearEquiv R m n : OfShape [m, n] α ≃ₗ[R] _) = matrixEquiv m n := rfl

end MatrixEquiv

/-! ### Square matrices -/

/-- The product of arrays of shapes `[p, n]` and `[n, q]` has shape `[p, q]`: `shape_matmul_matrix`
without the semiring. -/
theorem shape_matmul_of_shape_eq [Add α] [Mul α] [Zero α] {p n q : Nat} (ha : a.shape = [p, n])
    (hb : b.shape = [n, q]) : (a.matmul b).shape = [p, q] := by
  rw [matmul_eq_of_matmul? (matmul?_matrix ha hb), shape_matmulCore, List.nil_append]

/-- `identity n` is the identity matrix. -/
theorem toMatrix_identity [Zero α] [One α] (n : Nat) :
    (identity n : NDArray α).toMatrix (shape_identity n) = 1 := by
  ext i j
  simp [Matrix.one_apply, Fin.ext_iff, eq_comm]

namespace OfShape

variable {n : Nat}

/-- The product of square matrices is `matmul`. -/
instance [Add α] [Mul α] [Zero α] : Mul (OfShape [n, n] α) :=
  ⟨fun a b => ⟨a.val.matmul b.val, shape_matmul_of_shape_eq a.property b.property⟩⟩

/-- The unit of square matrices is `identity n`. -/
instance [Zero α] [One α] : One (OfShape [n, n] α) := ⟨⟨identity n, shape_identity n⟩⟩

instance [AddMonoidWithOne α] : NatCast (OfShape [n, n] α) := ⟨fun k => k • 1⟩

instance [AddGroupWithOne α] : IntCast (OfShape [n, n] α) := ⟨fun k => k • 1⟩

instance [Add α] [Mul α] [Zero α] [One α] : Pow (OfShape [n, n] α) ℕ := ⟨fun a k => npowRec k a⟩

@[simp] theorem val_mul [Add α] [Mul α] [Zero α] (a b : OfShape [n, n] α) :
    (a * b).val = a.val.matmul b.val := rfl

@[simp] theorem val_one [Zero α] [One α] : (1 : OfShape [n, n] α).val = identity n := rfl

end OfShape

section Square

variable {n : Nat}

@[simp] theorem matrixEquiv_one [Zero α] [One α] : matrixEquiv n n (1 : OfShape [n, n] α) = 1 :=
  toMatrix_identity n

@[simp] theorem matrixEquiv_mul [Semiring α] (a b : OfShape [n, n] α) :
    matrixEquiv n n (a * b) = matrixEquiv n n a * matrixEquiv n n b :=
  toMatrix_matmul a.val b.val a.property b.property

@[simp] theorem matrixEquiv_natCast [AddMonoidWithOne α] (k : ℕ) :
    matrixEquiv n n (k : OfShape [n, n] α) = k := by
  rw [show (k : OfShape [n, n] α) = k • 1 from rfl, matrixEquiv_smul, matrixEquiv_one, nsmul_one]

@[simp] theorem matrixEquiv_intCast [AddGroupWithOne α] (k : ℤ) :
    matrixEquiv n n (k : OfShape [n, n] α) = k := by
  rw [show (k : OfShape [n, n] α) = k • 1 from rfl, matrixEquiv_smul, matrixEquiv_one, zsmul_one]

@[simp] theorem matrixEquiv_pow [Semiring α] (a : OfShape [n, n] α) (k : ℕ) :
    matrixEquiv n n (a ^ k) = matrixEquiv n n a ^ k := by
  induction k with
  | zero => exact matrixEquiv_one
  | succ k ih =>
    rw [pow_succ, ← ih]
    exact matrixEquiv_mul (a ^ k) a

instance [Semiring α] : Semiring (OfShape [n, n] α) :=
  Function.Injective.semiring (S := OfShape [n, n] α) (matrixEquiv n n) (matrixEquiv n n).injective
    matrixEquiv_zero matrixEquiv_one matrixEquiv_add matrixEquiv_mul matrixEquiv_smul
    matrixEquiv_pow matrixEquiv_natCast

instance [Ring α] : Ring (OfShape [n, n] α) :=
  Function.Injective.ring (S := OfShape [n, n] α) (matrixEquiv n n) (matrixEquiv n n).injective
    matrixEquiv_zero matrixEquiv_one matrixEquiv_add matrixEquiv_mul matrixEquiv_neg
    matrixEquiv_sub matrixEquiv_smul matrixEquiv_smul matrixEquiv_pow matrixEquiv_natCast
    matrixEquiv_intCast

/-- The arrays of shape `[n, n]` are the `n × n` matrices, as rings: `matmul` is `Matrix.mul`. -/
def matrixRingEquiv [Semiring α] (n : Nat) : OfShape [n, n] α ≃+* Matrix (Fin n) (Fin n) α :=
  { matrixEquiv n n with
    map_mul' := matrixEquiv_mul
    map_add' := matrixEquiv_add }

@[simp] theorem coe_matrixRingEquiv [Semiring α] :
    ⇑(matrixRingEquiv n : OfShape [n, n] α ≃+* _) = matrixEquiv n n := rfl

end Square

/-! ### Matrix laws for `matmul` -/

section MatmulLaws

variable {c : NDArray α} {m n p q : Nat}

/-- `matmul` of matrices is associative. -/
theorem matmul_assoc [Semiring α] (ha : a.shape = [m, n]) (hb : b.shape = [n, p])
    (hc : c.shape = [p, q]) : (a.matmul b).matmul c = a.matmul (b.matmul c) := by
  have hab := shape_matmul_matrix a b ha hb
  have hbc := shape_matmul_matrix b c hb hc
  refine eq_of_toMatrix_eq (shape_matmul_matrix _ c hab hc) (shape_matmul_matrix a _ ha hbc) ?_
  rw [toMatrix_matmul _ _ hab hc, toMatrix_matmul _ _ ha hb, toMatrix_matmul _ _ ha hbc,
    toMatrix_matmul _ _ hb hc, Matrix.mul_assoc]

/-- `matmul` of matrices distributes over `+` on the left. -/
theorem matmul_add [Semiring α] (ha : a.shape = [m, n]) (hb : b.shape = [n, p])
    (hc : c.shape = [n, p]) : a.matmul (b + c) = a.matmul b + a.matmul c := by
  have hbc := shape_add_of_shape_eq hb hc
  have hab := shape_matmul_matrix a b ha hb
  have hac := shape_matmul_matrix a c ha hc
  refine eq_of_toMatrix_eq (shape_matmul_matrix a _ ha hbc) (shape_add_of_shape_eq hab hac) ?_
  rw [toMatrix_matmul _ _ ha hbc, toMatrix_add hb hc, toMatrix_add hab hac,
    toMatrix_matmul _ _ ha hb, toMatrix_matmul _ _ ha hc, Matrix.mul_add]

/-- `matmul` of matrices distributes over `+` on the right. -/
theorem add_matmul [Semiring α] (ha : a.shape = [m, n]) (hb : b.shape = [m, n])
    (hc : c.shape = [n, p]) : (a + b).matmul c = a.matmul c + b.matmul c := by
  have hab := shape_add_of_shape_eq ha hb
  have hac := shape_matmul_matrix a c ha hc
  have hbc := shape_matmul_matrix b c hb hc
  refine eq_of_toMatrix_eq (shape_matmul_matrix _ c hab hc) (shape_add_of_shape_eq hac hbc) ?_
  rw [toMatrix_matmul _ _ hab hc, toMatrix_add ha hb, toMatrix_add hac hbc,
    toMatrix_matmul _ _ ha hc, toMatrix_matmul _ _ hb hc, Matrix.add_mul]

/-- The transpose of a product of matrices is the product of the transposes, in the reverse
order. -/
theorem transpose_matmul [CommSemiring α] (ha : a.shape = [m, n]) (hb : b.shape = [n, p]) :
    (a.matmul b).transpose = b.transpose.matmul a.transpose := by
  have hab := shape_matmul_matrix a b ha hb
  have hta := shape_transpose_matrix a ha
  have htb := shape_transpose_matrix b hb
  refine eq_of_toMatrix_eq (shape_transpose_matrix _ hab) (shape_matmul_matrix _ _ htb hta) ?_
  rw [toMatrix_transpose _ hab, toMatrix_matmul _ _ ha hb, toMatrix_matmul _ _ htb hta,
    toMatrix_transpose _ ha, toMatrix_transpose _ hb, Matrix.transpose_mul]

/-- `identity m` is a unit on the left for `matmul`. -/
theorem identity_matmul [Semiring α] (ha : a.shape = [m, n]) : (identity m).matmul a = a := by
  refine eq_of_toMatrix_eq (shape_matmul_matrix _ a (shape_identity m) ha) ha ?_
  rw [toMatrix_matmul _ _ (shape_identity m) ha, toMatrix_identity, Matrix.one_mul]

/-- `identity n` is a unit on the right for `matmul`. -/
theorem matmul_identity [Semiring α] (ha : a.shape = [m, n]) : a.matmul (identity n) = a := by
  refine eq_of_toMatrix_eq (shape_matmul_matrix a _ ha (shape_identity n)) ha ?_
  rw [toMatrix_matmul _ _ ha (shape_identity n), toMatrix_identity, Matrix.mul_one]

/-- A scalar factor on the left comes out of `matmul`. -/
theorem scalar_mul_matmul [Semiring α] (x : α) (ha : a.shape = [m, n]) (hb : b.shape = [n, p]) :
    (scalar x * a).matmul b = scalar x * a.matmul b := by
  have hxa := (shape_scalar_mul x a).trans ha
  have hab := shape_matmul_matrix a b ha hb
  refine eq_of_toMatrix_eq (shape_matmul_matrix _ b hxa hb) ((shape_scalar_mul x _).trans hab) ?_
  rw [toMatrix_matmul _ _ hxa hb, toMatrix_scalar_mul x ha, toMatrix_scalar_mul x hab,
    toMatrix_matmul _ _ ha hb, Matrix.smul_mul]

/-- A scalar factor on the right comes out of `matmul`, over a commutative semiring. -/
theorem matmul_scalar_mul [CommSemiring α] (x : α) (ha : a.shape = [m, n])
    (hb : b.shape = [n, p]) : a.matmul (scalar x * b) = scalar x * a.matmul b := by
  have hxb := (shape_scalar_mul x b).trans hb
  have hab := shape_matmul_matrix a b ha hb
  refine eq_of_toMatrix_eq (shape_matmul_matrix a _ ha hxb) ((shape_scalar_mul x _).trans hab) ?_
  rw [toMatrix_matmul _ _ ha hxb, toMatrix_scalar_mul x hb, toMatrix_scalar_mul x hab,
    toMatrix_matmul _ _ ha hb, Matrix.mul_smul]

end MatmulLaws

end NDArray

end Numeric
