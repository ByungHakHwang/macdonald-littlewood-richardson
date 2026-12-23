import QtSelection.Geometry.MonomialTangent.TraceBridge.RegularEvaluation

/-!
# Derivations and ideal tangents of monomial charts

A derivation at a chart point is a lift of its coordinate algebra to the dual
numbers. Reading the first-order matrix directions gives a linear equivalence
with the ideal-to-quotient tangent space.
-/

noncomputable section

namespace QtSelection.Geometry.TraceBridge

open MonomialChart MonomialChart.Representable SymplecticReduction TrivSqZeroExt DualPolynomial
open QuadraticChart (Plane PlaneVar)
open scoped QtSelection.Geometry

section AlgebraPoint

variable {S R K : Type*} [CommRing S] [CommRing R] [CommRing K] [Algebra S R] [Algebra S K]

/-- Derivations into the residue algebra using the scalar action of a point. -/
abbrev PointDerivation (e : R →ₐ[S] K) :=
  letI : Algebra R K := e.toRingHom.toAlgebra
  Derivation S R K

/-- A derivation at a point gives its algebra lift to the dual numbers. -/
def dualPointOfDerivation (e : R →ₐ[S] K) (D : PointDerivation e) : R →ₐ[S] DualNumber K := by
  letI : Algebra R K := e.toRingHom.toAlgebra
  refine
    { toFun := fun a ↦ ⟨e a, D a⟩
      map_one' := TrivSqZeroExt.ext (map_one e) D.map_one_eq_zero
      map_zero' := TrivSqZeroExt.ext (map_zero e) (map_zero D)
      map_add' := fun a b ↦ TrivSqZeroExt.ext (map_add e a b) (map_add D a b)
      map_mul' := ?_
      commutes' := ?_ }
  · intro a b
    apply TrivSqZeroExt.ext
    · exact map_mul e a b
    · change D (a * b) = e a * D b + D a * e b
      rw [mul_comm (D a), D.leibniz]
      rfl
  · intro s
    apply TrivSqZeroExt.ext
    · exact e.commutes s
    · exact D.map_algebraMap s

@[simp] theorem dualPointOfDerivation_snd (e : R →ₐ[S] K) (D : PointDerivation e) (a : R) :
    (dualPointOfDerivation e D a).snd = D a := rfl

@[simp] theorem dualPointOfDerivation_reduces (e : R →ₐ[S] K) (D : PointDerivation e) :
    (fstHom S K K).comp (dualPointOfDerivation e D) = e :=
  AlgHom.ext fun _ ↦ rfl

/-- Taking the first-order coefficient and forming a dual-number lift are
inverse operations. -/
def pointDerivationEquivDualLifts (e : R →ₐ[S] K) :
    PointDerivation e ≃ {p : R →ₐ[S] DualNumber K // (fstHom S K K).comp p = e} where
  toFun D := ⟨dualPointOfDerivation e D, dualPointOfDerivation_reduces e D⟩
  invFun p := dualPointDerivation e p.val p.prop
  left_inv D := by
    let _ : Algebra R K := e.toRingHom.toAlgebra
    apply Derivation.ext
    intro a
    rfl
  right_inv p := by
    apply Subtype.ext
    apply AlgHom.ext
    intro a
    apply TrivSqZeroExt.ext
    · exact (AlgHom.congr_fun p.prop a).symm
    · rfl

@[simp] theorem dualPointOfDerivation_dualPointDerivation (e : R →ₐ[S] K)
    (p : R →ₐ[S] DualNumber K) (hp : (fstHom S K K).comp p = e) :
    dualPointOfDerivation e (dualPointDerivation e p hp) = p :=
  congrArg Subtype.val ((pointDerivationEquivDualLifts e).apply_symm_apply ⟨p, hp⟩)

end AlgebraPoint

section ChartTangent

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable {E : ι → ℕ × ℕ} (e : CoordinateRing K E →ₐ[K] K)

local notation "C" => CoordinateRing K E
local notation "P" => pointOfHom e
local notation "A" => Plane (R := K)
local notation "I" => Operators.ideal (MatrixPoint.toOperators (pointOfHom e))
local notation "T" => (I →ₗ[A] A ⧸ I)
local notation "split" => polynomialDualAlgEquiv (σ := PlaneVar) (R := K)

/-- The two entrywise derivatives of the universal commuting matrices. -/
def chartDerivationDirection :
    letI : Algebra C K := e.toRingHom.toAlgebra
    Derivation K C K →ₗ[K] commutingDeformations (MatrixPoint.x P) (MatrixPoint.y P) := by
  letI : Algebra C K := e.toRingHom.toAlgebra
  refine
    { toFun := fun D ↦ chartLiftDirection e (dualPointOfDerivation e D) (dualPointOfDerivation_reduces e D)
      map_add' := ?_
      map_smul' := ?_ }
  · intro D F
    apply Subtype.ext
    exact Prod.ext (Matrix.ext fun _ _ ↦ rfl) (Matrix.ext fun _ _ ↦ rfl)
  · intro c D
    apply Subtype.ext
    exact Prod.ext (Matrix.ext fun _ _ ↦ rfl) (Matrix.ext fun _ _ ↦ rfl)

/-- The linear map from derivations of the chart to tangents of the embedded ideal. -/
def chartDerivationToIdealTangent :
    letI : Algebra C K := e.toRingHom.toAlgebra
    Derivation K C K →ₗ[K] T :=
  (commutingDeformationToIdealTangent P).comp (chartDerivationDirection e)

private theorem idealOfHom_of_chartDirection {P' : MatrixPoint K E}
    (p : CoordinateRing K E →ₐ[K] DualNumber K) (hP : constantChartPoint (pointOfHom p) = P')
    (d : commutingDeformations P'.x P'.y) (hd : d.val = chartMatrixDirection (pointOfHom p)) :
    idealOfHom P'.toOperators.ideal (commutingDeformationToIdealTangent P' d) =
      (pointOfHom p).toOperators.ideal.map (split).toRingHom := by
  subst P'
  obtain ⟨d, h⟩ := d
  change d = chartMatrixDirection (pointOfHom p) at hd
  subst d
  rw [commutingDeformationToIdealTangent, tangentLinearMap_apply]
  exact idealOfHom_chartMatrixDirection (pointOfHom p)

/-- The derivation's tangent determines exactly the ideal of the chart lift
under polynomial dual-number splitting. -/
theorem idealOfHom_chartDerivationToIdealTangent (D : PointDerivation e) :
    idealOfHom I (chartDerivationToIdealTangent e D) =
      (pointOfHom (dualPointOfDerivation e D)).toOperators.ideal.map (split).toRingHom := by
  let p := dualPointOfDerivation e D
  have hp : (fstHom K K K).comp p = e := dualPointOfDerivation_reduces e D
  have hP : constantChartPoint (pointOfHom p) = P :=
    (pointOfHom_comp (fstHom K K K) p).symm.trans (congrArg pointOfHom hp)
  exact idealOfHom_of_chartDirection p hP (chartLiftDirection e p hp) rfl

private theorem chartDerivationToIdealTangent_injective :
    Function.Injective (chartDerivationToIdealTangent e) := by
  intro D D' h
  have hI := congrArg (idealOfHom I) h
  rw [idealOfHom_chartDerivationToIdealTangent, idealOfHom_chartDerivationToIdealTangent] at hI
  have hI' := congrArg (Ideal.map (split).symm.toRingHom) hI
  have hMap (J : Ideal (Plane (R := DualNumber K))) :
      (J.map (split).toRingHom).map (split).symm.toRingHom = J :=
    Ideal.map_of_equiv (split).toRingEquiv
  rw [hMap, hMap] at hI'
  apply (pointDerivationEquivDualLifts e).injective
  apply Subtype.ext
  apply (homEquivChartIdeal (S := K) (R := DualNumber K) (exponents := E)).injective
  exact Subtype.ext hI'

private theorem chartDerivationToIdealTangent_surjective :
    Function.Surjective (chartDerivationToIdealTangent e) := by
  intro φ
  let F := (pointOfHom e).toOperators.toChartIdeal.toAffineFamily (n := Fintype.card ι) rfl
  let hF : HasMonomialBasis E F.ideal := (pointOfHom e).toOperators.toChartIdeal.property
  let G := F.tangentEquiv.symm φ
  let Q := liftedTangentMatrixPoint F hF G
  have hP : constantChartPoint Q = P := by
    apply (MatrixPoint.equivOperators (R := K) (exponents := E)).injective
    apply (Operators.equivChartIdeal (Pi.basisFun K ι) E).injective
    exact Subtype.ext (liftedTangentMatrixPoint_reduced_ideal F hF G)
  let p := homOfPoint (S := K) Q
  have hQ : pointOfHom p = Q := pointOfHom_homOfPoint Q
  have hp : (fstHom K K K).comp p = e := by
    apply (homEquivMatrixPoint (S := K) (R := K) (exponents := E)).injective
    change pointOfHom ((fstHom K K K).comp p) = P
    rw [pointOfHom_comp, hQ]
    exact hP
  let D := dualPointDerivation e p hp
  refine ⟨D, (tangentLiftEquiv I).symm.injective (Subtype.ext ?_)⟩
  change idealOfHom I (chartDerivationToIdealTangent e D) = idealOfHom I φ
  rw [idealOfHom_chartDerivationToIdealTangent]
  change (pointOfHom (dualPointOfDerivation e (dualPointDerivation e p hp))).toOperators.ideal.map
    (split).toRingHom = idealOfHom I φ
  rw [dualPointOfDerivation_dualPointDerivation, hQ]
  change (liftedTangentMatrixPoint F hF G).toOperators.ideal.map (split).toRingHom = _
  rw [liftedTangentMatrixPoint_ideal, ← F.idealOfHom_tangentEquiv G]
  exact congrArg (idealOfHom I) (F.tangentEquiv.apply_symm_apply φ)

/-- The derivation tangent of any monomial chart point is linearly equivalent
to the ideal-to-quotient tangent at that point. -/
def chartDerivationIdealTangentEquiv :
    letI : Algebra C K := e.toRingHom.toAlgebra
    Derivation K C K ≃ₗ[K] T :=
  LinearEquiv.ofBijective (chartDerivationToIdealTangent e)
    ⟨chartDerivationToIdealTangent_injective e, chartDerivationToIdealTangent_surjective e⟩

theorem finiteDimensional_chartDerivation :
    letI : Algebra C K := e.toRingHom.toAlgebra
    FiniteDimensional K (Derivation K C K) := by
  let _ : Algebra C K := e.toRingHom.toAlgebra
  let _ := finiteDimensional_chartIdealTangent P
  exact FiniteDimensional.of_injective (chartDerivationToIdealTangent e)
    (chartDerivationToIdealTangent_injective e)

/-- The derivation tangent has dimension twice the size of its monomial basis. -/
theorem finrank_chartDerivation :
    letI : Algebra C K := e.toRingHom.toAlgebra
    Module.finrank K (Derivation K C K) = 2 * Fintype.card ι :=
  (chartDerivationIdealTangentEquiv e).finrank_eq.trans (finrank_chartIdealTangent P)

end ChartTangent

end QtSelection.Geometry.TraceBridge
