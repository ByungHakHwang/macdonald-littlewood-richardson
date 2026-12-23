import QtSelection.Geometry.MonomialChart.Representable.Transition

/-!
# The tensor product presentation of a monomial-chart overlap

On the overlap, the two change-of-basis determinants multiply to one. The
overlap ring is therefore a quotient of the tensor product of the two chart rings.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Representable

open scoped Matrix TensorProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace MatrixPoint

variable {R : Type*} [CommRing R] {w v : ι → ℕ × ℕ}

/-- Two bases of the same quotient give reciprocal change-of-basis determinants. -/
theorem det_transition_mul_det_transition_of_ideal_eq
    (P : MatrixPoint R w) (Q : MatrixPoint R v)
    (hI : P.toOperators.ideal = Q.toOperators.ideal) :
    (P.transitionMatrix v).det * (Q.transitionMatrix w).det = 1 := by
  let B := Pi.basisFun R ι
  let cast := Ideal.quotientEquivAlgOfEq R hI
  let e := P.toOperators.quotientEquiv.symm.trans
    (cast.toLinearEquiv.trans Q.toOperators.quotientEquiv)
  have hP (i : ι) : P.toOperators.quotientEquiv.symm (B i) =
      Ideal.Quotient.mk P.toOperators.ideal (word (w i)) := by
    apply P.toOperators.quotientEquiv.injective
    rw [LinearEquiv.apply_symm_apply, Operators.quotientEquiv_mk, Operators.orbit_word]
  have hQ (i : ι) : Q.toOperators.quotientEquiv.symm (B i) =
      Ideal.Quotient.mk Q.toOperators.ideal (word (v i)) := by
    apply Q.toOperators.quotientEquiv.injective
    rw [LinearEquiv.apply_symm_apply, Operators.quotientEquiv_mk, Operators.orbit_word]
  have he : LinearMap.toMatrix B B e.toLinearMap = Q.transitionMatrix w := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change B.repr (Q.toOperators.quotientEquiv (cast (P.toOperators.quotientEquiv.symm (B j)))) i = _
    rw [hP, Ideal.quotientEquivAlgOfEq_mk, Q.quotientEquiv_mk_word, Pi.basisFun_repr]
    rfl
  have heSymm : LinearMap.toMatrix B B e.symm.toLinearMap = P.transitionMatrix v := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change B.repr
      (P.toOperators.quotientEquiv (cast.symm (Q.toOperators.quotientEquiv.symm (B j)))) i = _
    rw [hQ, Ideal.quotientEquivAlgOfEq_symm, Ideal.quotientEquivAlgOfEq_mk,
      P.quotientEquiv_mk_word, Pi.basisFun_repr]
    rfl
  rw [← he, ← heSymm, ← Matrix.det_mul, ← LinearMap.toMatrix_comp, LinearEquiv.symm_comp,
    LinearMap.toMatrix_id, Matrix.det_one]

end MatrixPoint

variable (S : Type*) [CommRing S] (w v : ι → ℕ × ℕ)

/-- The second chart supplies a multiplicative inverse to the determinant inverted in the first. -/
theorem overlapInclusion_det_mul_otherChartOnOverlap_det :
    overlapInclusion S w v (overlapDeterminant S w v) *
      otherChartOnOverlap S w v (overlapDeterminant S v w) = 1 := by
  rw [eval_overlapDeterminant, eval_overlapDeterminant]
  exact MatrixPoint.det_transition_mul_det_transition_of_ideal_eq _ _
    (otherChartOnOverlap_ideal S w v).symm

/-- The ring map obtained by taking both chart coordinates on their overlap. -/
def overlapTensorMap : (CoordinateRing S w ⊗[S] CoordinateRing S v) →ₐ[S] OverlapRing S w v :=
  Algebra.TensorProduct.productMap (overlapInclusion S w v) (otherChartOnOverlap S w v)

/-- Every localized fraction is the image of a simple tensor from the two chart rings. -/
theorem overlapTensorMap_surjective : Function.Surjective (overlapTensorMap S w v) := by
  intro z
  let d := overlapDeterminant S w v
  let e := overlapDeterminant S v w
  let a := overlapInclusion S w v
  let b := otherChartOnOverlap S w v
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj d z
  change z * a d ^ n = a r at hr
  refine ⟨r ⊗ₜ[S] (e ^ n), ?_⟩
  rw [overlapTensorMap, Algebra.TensorProduct.productMap_apply_tmul]
  change a r * b (e ^ n) = z
  have hUnit : IsUnit (a d ^ n) :=
    IsLocalization.Away.algebraMap_pow_isUnit (S := OverlapRing S w v) d n
  apply hUnit.mul_right_cancel
  have hInv : b e * a d = 1 := by
    rw [mul_comm]
    exact overlapInclusion_det_mul_otherChartOnOverlap_det S w v
  rw [map_pow, mul_assoc, ← mul_pow, hInv, one_pow, mul_one, hr]

end QtSelection.Geometry.MonomialChart.Representable
