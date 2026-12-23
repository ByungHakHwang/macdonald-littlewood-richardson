import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Analysis.Complex.Basic

/-!
# Rectangular Cauchy–Binet and Plücker norm

The exterior dual pairing expands the determinant of a rectangular product
in the exterior basis of coordinate subsets.
-/

noncomputable section

open Matrix Module
open scoped Matrix

namespace QtSelection.LR.Horn

private theorem exteriorPairing_eq_sum {R V m : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Fintype m] [LinearOrder m] {r : ℕ} (b : Basis m R V)
    (x : ⋀[R]^r (Module.Dual R V)) (y : ⋀[R]^r V) :
    exteriorPower.pairingDual R V r x y =
      ∑ s : Set.powersetCard m r, (b.dualBasis.exteriorPower r).repr x s *
        (b.exteriorPower r).repr y s := by
  classical
  conv_lhs =>
    arg 1
    rw [← (b.dualBasis.exteriorPower r).sum_repr x]
  simp only [map_sum, map_smul, exteriorPower.pairingDual_apply_dualBasis_exteriorPower,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Basis.dualBasis_apply]

/-- The determinant of a product through a finite index set is the sum over
its subsets of matching row and column minors. -/
theorem det_rectangular_mul_eq_sum_minors {R m : Type*} [CommRing R] [Fintype m] [LinearOrder m]
    {r : ℕ} (A : Matrix (Fin r) m R) (B : Matrix m (Fin r) R) :
    (A * B).det = ∑ s : Set.powersetCard m r,
      (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det *
        (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det := by
  classical
  let b := Pi.basisFun R m
  let x (i : Fin r) : Module.Dual R (m → R) := ∑ j, A i j • LinearMap.proj j
  let y (j : Fin r) : m → R := fun i ↦ B i j
  let X := exteriorPower.ιMulti R r x
  let Y := exteriorPower.ιMulti R r y
  have hx (i : Fin r) (v : m → R) : x i v = ∑ j, A i j * v j := by
    simp only [x, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  have hA (s : Set.powersetCard m r) :
      (b.dualBasis.exteriorPower r).repr X s =
        (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det := by
    rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
    apply congrArg Matrix.det
    ext i j
    simp [Basis.coord_apply, b, hx, Pi.basisFun_apply, Pi.single_apply, mul_ite]
  have hB (s : Set.powersetCard m r) :
      (b.exteriorPower r).repr Y s =
        (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det := by
    rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
    apply congrArg Matrix.det
    ext i j
    simp [Basis.coord_apply, b, y]
  have hAB : exteriorPower.pairingDual R (m → R) r X Y = (A * B).det := by
    rw [exteriorPower.pairingDual_ιMulti_ιMulti, ← Matrix.det_transpose]
    apply congrArg Matrix.det
    ext i j
    simp [hx, y, Matrix.mul_apply]
  rw [← hAB, exteriorPairing_eq_sum b]
  exact Finset.sum_congr rfl fun s _ ↦ congrArg₂ (· * ·) (hA s) (hB s)

/-- The Gram determinant of a complex frame is the sum of the squared
norms of its maximal minors. -/
theorem re_det_gram_eq_sum_sq_plucker {m : Type*} [Fintype m] [LinearOrder m]
    {r : ℕ} (B : Matrix m (Fin r) ℂ) :
    (Bᴴ * B).det.re = ∑ s : Set.powersetCard m r,
      ‖(B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det‖ ^ 2 := by
  rw [det_rectangular_mul_eq_sum_minors, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Matrix.conjTranspose_submatrix, Matrix.det_conjTranspose, Complex.star_def, mul_comm,
    Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

end QtSelection.LR.Horn
