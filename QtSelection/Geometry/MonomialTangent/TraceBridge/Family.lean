import QtSelection.Geometry.IdealTangent.AffineFamily
import QtSelection.Geometry.MonomialTangent.TraceBridge

/-!
# Multiplication matrices of first-order affine families

A monomial basis of the special fibre lifts to every first-order affine
deformation. The linear coefficients of the lifted multiplication matrices
represent the same ideal tangent as the affine-family correspondence.
-/

noncomputable section

namespace QtSelection.Geometry.TraceBridge

open MvPolynomial Matrix TrivSqZeroExt DualPolynomial
open scoped Matrix QtSelection.Geometry
open QuadraticChart (Plane PlaneVar)
open MonomialChart.Representable (MatrixPoint)

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable {E : ι → ℕ × ℕ} (Q : MatrixPoint (DualNumber K) E)

local notation "A" => Plane (R := K)
local notation "Aε" => Plane (R := DualNumber K)
local notation "M" => Matrix ι ι K
local notation "Mε" => Matrix ι ι (DualNumber K)
local notation "red" => AlgHom.toRingHom (fstHom K K K)
local notation "split" => polynomialDualAlgEquiv (σ := PlaneVar) (R := K)

/-- The reduced chart, obtained by setting epsilon to zero. -/
def constantChartPoint : MatrixPoint K E := Q.map red

/-- The linear coefficients of the two coordinate matrices of a chart. -/
def chartMatrixDirection : M × M := (Q.x.map TrivSqZeroExt.snd, Q.y.map TrivSqZeroExt.snd)

theorem chartMatrixDirection_closed : closedPair (constantChartPoint Q) (chartMatrixDirection Q) := by
  have h := congrArg TrivSqZeroExt.snd
    (Q.commute.map (Matrix.dualNumberEquiv (R := K) (n := ι))).eq
  change (constantChartPoint Q).x * (chartMatrixDirection Q).2 +
      (chartMatrixDirection Q).1 * (constantChartPoint Q).y =
      (constantChartPoint Q).y * (chartMatrixDirection Q).1 +
        (chartMatrixDirection Q).2 * (constantChartPoint Q).x
  rw [DualNumber.snd_mul, DualNumber.snd_mul] at h
  exact h

private def evalChartMatrices : Aε →ₐ[DualNumber K] Mε :=
  Matrix.toLinAlgEquiv'.symm.toAlgHom.comp Q.toOperators.evaluate

@[simp] private theorem evalChartMatrices_C (c : DualNumber K) :
    evalChartMatrices Q (C c) = algebraMap (DualNumber K) Mε c := by
  exact (evalChartMatrices Q).commutes c

@[simp] private theorem evalChartMatrices_x :
    evalChartMatrices Q (X .x) = Q.x := by
  simp [evalChartMatrices, MatrixPoint.toOperators]

@[simp] private theorem evalChartMatrices_y :
    evalChartMatrices Q (X .y) = Q.y := by
  simp [evalChartMatrices, MatrixPoint.toOperators]

private theorem dualNumberEquiv_algebraMap (c : DualNumber K) :
    Matrix.dualNumberEquiv (algebraMap (DualNumber K) Mε c) =
      (⟨algebraMap K M c.fst, algebraMap K M c.snd⟩ : DualNumber M) := by
  apply TrivSqZeroExt.ext
  · ext i j
    change ((algebraMap (DualNumber K) Mε c) i j).fst = (algebraMap K M c.fst) i j
    by_cases hij : i = j <;> simp [Matrix.algebraMap_matrix_apply, hij]
  · ext i j
    change ((algebraMap (DualNumber K) Mε c) i j).snd = (algebraMap K M c.snd) i j
    by_cases hij : i = j <;> simp [Matrix.algebraMap_matrix_apply, hij]

/-- Splitting polynomial coefficients and applying the first-order matrices
equals ordinary evaluation in the lifted commuting matrices. -/
theorem evalDualPlane_comp_polynomialDualAlgEquiv :
    (evalDualPlane (constantChartPoint Q) (chartMatrixDirection Q)
      (chartMatrixDirection_closed Q)).toRingHom.comp (split).toRingHom =
      Matrix.dualNumberEquiv.toRingHom.comp (evalChartMatrices Q).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change evalDualPlane _ _ _ (splitDualCoefficients (C c : Aε)) =
      Matrix.dualNumberEquiv (evalChartMatrices Q (C c))
    rw [splitDualCoefficients_C, evalChartMatrices_C, dualNumberEquiv_algebraMap]
    apply TrivSqZeroExt.ext
    · simp only [evalDualPlane_fst, components_fst, fst_mk]
      exact (baseEval (constantChartPoint Q)).commutes _
    · simp only [evalDualPlane_snd, components_fst, matrixDerivative_C, components_snd,
        zero_add, snd_mk]
      exact (baseEval (constantChartPoint Q)).commutes _
  · intro i
    cases i
    · change evalDualPlane _ _ _ (splitDualCoefficients (X .x : Aε)) =
        Matrix.dualNumberEquiv (evalChartMatrices Q (X .x))
      rw [splitDualCoefficients_X, evalChartMatrices_x]
      apply TrivSqZeroExt.ext
      · rw [evalDualPlane_fst, fst_inl, baseEval_X_x]
        rfl
      · rw [evalDualPlane_snd, fst_inl, snd_inl, map_zero, add_zero, matrixDerivative_X_x]
        rfl
    · change evalDualPlane _ _ _ (splitDualCoefficients (X .y : Aε)) =
        Matrix.dualNumberEquiv (evalChartMatrices Q (X .y))
      rw [splitDualCoefficients_X, evalChartMatrices_y]
      apply TrivSqZeroExt.ext
      · rw [evalDualPlane_fst, fst_inl, baseEval_X_y]
        rfl
      · rw [evalDualPlane_snd, fst_inl, snd_inl, map_zero, add_zero, matrixDerivative_X_y]
        rfl

/-- The tangent obtained from the lifted coordinate matrices defines the
same embedded first-order ideal as that chart's quotient. -/
theorem idealOfHom_chartMatrixDirection :
    idealOfHom (constantChartPoint Q).toOperators.ideal
      (idealTangent (constantChartPoint Q) (chartMatrixDirection Q)
        (chartMatrixDirection_closed Q)) = Q.toOperators.ideal.map (split).toRingHom := by
  rw [idealOfHom_idealTangent_eq_kernel]
  ext z
  obtain ⟨p, rfl⟩ := (split).surjective z
  have hEval := RingHom.congr_fun (evalDualPlane_comp_polynomialDualAlgEquiv Q) p
  change evalDualPlane _ _ _ (split p) = Matrix.dualNumberEquiv (evalChartMatrices Q p) at hEval
  change evalDualPlane _ _ _ (split p) = 0 ↔ _
  rw [hEval, _root_.map_eq_zero_iff _ (Matrix.dualNumberEquiv (R := K) (n := ι)).injective,
    Ideal.mem_map_iff_of_surjective (split).toRingHom (split).surjective]
  have hEval₀ : evalChartMatrices Q p = 0 ↔ p ∈ Q.toOperators.ideal := by
    change Matrix.toLinAlgEquiv'.symm (Q.toOperators.evaluate p) = 0 ↔
      Q.toOperators.evaluate p = 0
    exact map_eq_zero_iff _ (Matrix.toLinAlgEquiv'.symm.injective)
  rw [hEval₀]
  exact ⟨fun h => ⟨p, h, rfl⟩, fun ⟨q, h, e⟩ => (split).injective e ▸ h⟩

end QtSelection.Geometry.TraceBridge

namespace QtSelection.Geometry.AffineFamily

open MvPolynomial TrivSqZeroExt DualPolynomial
open scoped QtSelection.Geometry
open QuadraticChart (Plane PlaneVar)
open MonomialChart

variable {K ι : Type*} [Field K] [Fintype ι]
variable {n : ℕ} (F : AffineFamily PlaneVar K n) {E : ι → ℕ × ℕ}
variable (hF : HasMonomialBasis E F.ideal) (G : F.TangentFibre)

local notation "A" => Plane (R := K)
local notation "Aε" => Plane (R := DualNumber K)
local notation "split" => polynomialDualAlgEquiv (σ := PlaneVar) (R := K)

include hF in
theorem tangentFibre_hasMonomialBasis : HasMonomialBasis E G.val.ideal := by
  obtain ⟨b, hb⟩ := hF
  let J := G.val.ideal.map (split).toRingHom
  have hLift : IsTangentLift F.ideal J := by
    change IsTangentLift F.ideal (G.val.ideal.map (split).toRingHom)
    rw [← F.idealOfHom_tangentEquiv G]
    exact IsTangentLift.idealOfHom F.ideal _
  let e := Ideal.quotientEquivAlg G.val.ideal J (split) rfl
  let b' := liftQuotientBasis J b (fun i ↦ word (E i)) (fun i ↦ (hb i).symm) hLift
  refine ⟨b'.map e.symm.toLinearEquiv, ?_⟩
  intro i
  apply e.injective
  change e (e.symm (b' i)) = e (Ideal.Quotient.mk G.val.ideal (word (E i)))
  rw [AlgEquiv.apply_symm_apply]
  change (liftQuotientBasis J b (fun i ↦ word (E i)) (fun i ↦ (hb i).symm) hLift) i = _
  rw [liftQuotientBasis_apply]
  change Ideal.Quotient.mk J (inl (word (E i))) =
    Ideal.Quotient.mk J (split (word (E i)))
  congr 1
  change (inlHom A A) (word (R := K) (E i)) =
    (splitDualCoefficients (word (R := DualNumber K) (E i)))
  simp [word]

end QtSelection.Geometry.AffineFamily

namespace QtSelection.Geometry.TraceBridge

open MvPolynomial TrivSqZeroExt DualPolynomial
open scoped QtSelection.Geometry
open QuadraticChart (Plane PlaneVar)
open MonomialChart Representable

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → ℕ × ℕ}

private def chartIdealMatrixPoint {R : Type*} [CommRing R] (I : ChartIdeal R E) :
    MatrixPoint R E :=
  MatrixPoint.equivOperators.symm (I.toOperators (Pi.basisFun R ι))

private theorem chartIdealMatrixPoint_ideal {R : Type*} [CommRing R] (I : ChartIdeal R E) :
    (chartIdealMatrixPoint I).toOperators.ideal = I.val := by
  change (MatrixPoint.equivOperators
    (MatrixPoint.equivOperators.symm (I.toOperators (Pi.basisFun R ι)))).ideal = I.val
  rw [Equiv.apply_symm_apply, ChartIdeal.ideal_toOperators]

variable {K : Type*} [Field K] {n : ℕ}
variable (F : AffineFamily PlaneVar K n) (hF : HasMonomialBasis E F.ideal) (G : F.TangentFibre)

local notation "A" => Plane (R := K)

/-- The actual first-order family with the lifted monomial basis, expressed as
commuting matrices over the dual numbers. -/
def liftedTangentMatrixPoint : MatrixPoint (DualNumber K) E :=
  chartIdealMatrixPoint ⟨G.val.ideal, F.tangentFibre_hasMonomialBasis hF G⟩

theorem liftedTangentMatrixPoint_ideal :
    (liftedTangentMatrixPoint F hF G).toOperators.ideal = G.val.ideal :=
  chartIdealMatrixPoint_ideal _

theorem idealOfHom_liftedTangentMatrixPoint :
    let Q := liftedTangentMatrixPoint F hF G
    idealOfHom (constantChartPoint Q).toOperators.ideal
      (idealTangent (constantChartPoint Q) (chartMatrixDirection Q) (chartMatrixDirection_closed Q)) =
      idealOfHom F.ideal (F.tangentEquiv G) := by
  dsimp only
  rw [idealOfHom_chartMatrixDirection, liftedTangentMatrixPoint_ideal, F.idealOfHom_tangentEquiv]

private theorem idealOfHom_map_fst (I : Ideal A) (φ : I →ₗ[A] A ⧸ I) :
    (idealOfHom I φ).map (fstHom A A A).toRingHom = I := by
  ext p
  rw [Ideal.mem_map_iff_of_surjective (fstHom A A A).toRingHom fst_surjective]
  have h := IsTangentLift.idealOfHom I φ
  constructor
  · rintro ⟨⟨a, b⟩, hb, rfl⟩
    exact (h.exists_mem_iff a).mp ⟨b, hb⟩
  · intro hp
    obtain ⟨b, hb⟩ := (h.exists_mem_iff p).mpr hp
    exact ⟨⟨p, b⟩, hb, rfl⟩

theorem liftedTangentMatrixPoint_reduced_ideal :
    (constantChartPoint (liftedTangentMatrixPoint F hF G)).toOperators.ideal = F.ideal := by
  have h := congrArg (fun J : Ideal (DualNumber A) ↦ J.map (fstHom A A A).toRingHom)
    (idealOfHom_liftedTangentMatrixPoint F hF G)
  simpa only [idealOfHom_map_fst] using h

theorem constant_liftedTangentMatrixPoint :
    constantChartPoint (liftedTangentMatrixPoint F hF G) = chartIdealMatrixPoint ⟨F.ideal, hF⟩ := by
  apply (MatrixPoint.equivOperators (R := K) (exponents := E)).injective
  apply (Operators.equivChartIdeal (Pi.basisFun K ι) E).injective
  apply Subtype.ext
  change (constantChartPoint (liftedTangentMatrixPoint F hF G)).toOperators.ideal =
    (chartIdealMatrixPoint (⟨F.ideal, hF⟩ : ChartIdeal K E)).toOperators.ideal
  rw [chartIdealMatrixPoint_ideal, liftedTangentMatrixPoint_reduced_ideal]

private theorem eq_castTangent_of_idealOfHom_eq {I J : Ideal A}
    (hI : I = J) (φ : I →ₗ[A] A ⧸ I) (ψ : J →ₗ[A] A ⧸ J)
    (h : idealOfHom I φ = idealOfHom J ψ) :
    cast (congrArg (fun L : Ideal A => L →ₗ[A] A ⧸ L) hI) φ = ψ := by
  subst J
  change φ = ψ
  exact (tangentLiftEquiv I).symm.injective (Subtype.ext h)

/-- The lifted multiplication matrices and the embedded-family construction
produce the same tangent after identifying the reduced ideal. -/
theorem tangentEquiv_liftedTangentMatrixPoint :
    let Q := liftedTangentMatrixPoint F hF G
    cast (congrArg (fun L : Ideal A => L →ₗ[A] A ⧸ L)
        (liftedTangentMatrixPoint_reduced_ideal F hF G))
      (idealTangent (constantChartPoint Q) (chartMatrixDirection Q) (chartMatrixDirection_closed Q)) =
    F.tangentEquiv G := by
  dsimp only
  exact eq_castTangent_of_idealOfHom_eq (liftedTangentMatrixPoint_reduced_ideal F hF G)
    _ _ (idealOfHom_liftedTangentMatrixPoint F hF G)

end QtSelection.Geometry.TraceBridge
