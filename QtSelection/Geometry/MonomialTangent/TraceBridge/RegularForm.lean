import QtSelection.Geometry.MonomialTangent.TraceBridge.Dimension
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Kaehler.Basic

/-!
# The regular trace two-form on a monomial chart

The chart has a regular form given by the trace of `dX ∧ dY` on the universal
multiplication matrices. Its evaluation on two lifts to the dual numbers is
the trace form of their matrix directions.
-/

noncomputable section

namespace QtSelection.Geometry.TraceBridge

open MvPolynomial MonomialChart.Representable SymplecticReduction TrivSqZeroExt
open scoped Matrix

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [CommRing S] {E : ι → ℕ × ℕ}

local notation "C" => CoordinateRing S E
local notation "Ω" => KaehlerDifferential S C

/-- The universal entry `Xᵢⱼ` of the multiplication matrix of the first coordinate. -/
def coordinateX (E : ι → ℕ × ℕ) (i j : ι) : CoordinateRing S E :=
  Ideal.Quotient.mk _ (genericX S ι i j)

/-- The universal entry `Yᵢⱼ` of the multiplication matrix of the second coordinate. -/
def coordinateY (E : ι → ℕ × ℕ) (i j : ι) : CoordinateRing S E :=
  Ideal.Quotient.mk _ (genericY S ι i j)

/-- The regular two-form `∑ i,j, dXᵢⱼ ∧ dYⱼᵢ` on the chart. -/
def regularChartTraceForm (E : ι → ℕ × ℕ) :
    ⋀[CoordinateRing S E]^2 (KaehlerDifferential S (CoordinateRing S E)) :=
  ∑ i, ∑ j, exteriorPower.ιMulti (CoordinateRing S E) 2 ![
    KaehlerDifferential.D S _ (coordinateX (S := S) E i j),
    KaehlerDifferential.D S _ (coordinateY (S := S) E j i)]

section Evaluate

variable {R : Type*} [CommRing R] [Algebra (CoordinateRing S E) R]

private def determinantOverChart : (Fin 2 → R) [⋀^Fin 2]→ₗ[C] R where
  toMultilinearMap := (Matrix.detRowAlternating (R := R) (n := Fin 2)).toMultilinearMap.restrictScalars C
  map_eq_zero_of_eq' v i j he hij := by
    change (Matrix.detRowAlternating (R := R) (n := Fin 2)) v = 0
    exact Matrix.detRowAlternating.map_eq_zero_of_eq v he hij

/-- Evaluate an exterior two-form on two fixed linear functionals. -/
def evaluateChartTwoForm (φ ψ : Ω →ₗ[C] R) : (⋀[C]^2 Ω) →ₗ[C] R :=
  exteriorPower.alternatingMapLinearEquiv
    ((determinantOverChart (S := S) (E := E)).compLinearMap (LinearMap.pi ![φ, ψ]))

theorem evaluateChartTwoForm_wedge (φ ψ : Ω →ₗ[C] R) (u v : Ω) :
    evaluateChartTwoForm φ ψ (exteriorPower.ιMulti C 2 ![u, v]) = φ u * ψ v - ψ u * φ v := by
  rw [evaluateChartTwoForm, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change Matrix.det (Matrix.of (fun i j : Fin 2 ↦ (![φ, ψ] : Fin 2 → Ω →ₗ[C] R) j (![u, v] i))) = _
  rw [Matrix.det_fin_two]
  rfl

variable [Algebra S R] [IsScalarTower S (CoordinateRing S E) R]

/-- Evaluation of the regular two-form on two derivations at an algebra point. -/
theorem evaluate_regularChartTraceForm (D D' : Derivation S C R) :
    evaluateChartTwoForm D.liftKaehlerDifferential D'.liftKaehlerDifferential
        (regularChartTraceForm (S := S) E) =
      ∑ i, ∑ j, (D (coordinateX (S := S) E i j) * D' (coordinateY (S := S) E j i) -
        D' (coordinateX (S := S) E i j) * D (coordinateY (S := S) E j i)) := by
  rw [regularChartTraceForm, map_sum]
  simp only [map_sum, evaluateChartTwoForm_wedge, Derivation.liftKaehlerDifferential_comp_D]

end Evaluate

section DualLift

variable {R : Type*} [CommRing R] [Algebra S R]

/-- A lift of an algebra point to the dual numbers determines a derivation
by taking its first-order coefficient. -/
def dualChartPointDerivation (f : C →ₐ[S] R) (q : C →ₐ[S] DualNumber R)
    (hq : (fstHom S R R).comp q = f) :
    letI : Algebra C R := f.toRingHom.toAlgebra
    Derivation S C R := by
  letI : Algebra C R := f.toRingHom.toAlgebra
  refine Derivation.mk' {
    toFun := fun a ↦ (q a).snd
    map_add' := fun a b ↦ by rw [map_add, snd_add]
    map_smul' := ?_ } ?_
  · intro c a
    rw [map_smul, snd_smul, RingHom.id_apply]
  · intro a b
    have hfst (a : C) : (q a).fst = f a := AlgHom.congr_fun hq a
    change (q (a * b)).snd = f a * (q b).snd + f b * (q a).snd
    simp only [map_mul, DualNumber.snd_mul, hfst, mul_comm (q a).snd]

@[simp] theorem dualChartPointDerivation_apply (f : C →ₐ[S] R) (q : C →ₐ[S] DualNumber R)
    (hq : (fstHom S R R).comp q = f) (a : C) :
    letI : Algebra C R := f.toRingHom.toAlgebra
    dualChartPointDerivation f q hq a = (q a).snd := rfl

/-- Evaluate the regular chart form on a pair of first-order lifts of one point. -/
def evaluateRegularChartTraceFormOnLifts (f : C →ₐ[S] R) (q r : C →ₐ[S] DualNumber R)
    (hq : (fstHom S R R).comp q = f) (hr : (fstHom S R R).comp r = f) : R :=
  letI : Algebra C R := f.toRingHom.toAlgebra
  evaluateChartTwoForm (dualChartPointDerivation f q hq).liftKaehlerDifferential
    (dualChartPointDerivation f r hr).liftKaehlerDifferential (regularChartTraceForm (S := S) E)

end DualLift

section FieldEvaluation

variable {K : Type*} [Field K] [Algebra S K]

/-- The regular form specializes to the trace of the two matrix directions. -/
theorem evaluateRegularChartTraceFormOnLifts_eq_traceForm
    (f : C →ₐ[S] K) (q r : C →ₐ[S] DualNumber K)
    (hq : (fstHom S K K).comp q = f) (hr : (fstHom S K K).comp r = f) :
    evaluateRegularChartTraceFormOnLifts f q r hq hr =
      traceForm (chartMatrixDirection (pointOfHom q)) (chartMatrixDirection (pointOfHom r)) := by
  let A := CoordinateRing S E
  let f' : A →ₐ[S] K := f
  let _ : Algebra A K := f'.toRingHom.toAlgebra
  let _ : IsScalarTower S A K := IsScalarTower.of_algebraMap_eq (R := S) (S := A) (A := K)
    (fun s ↦ (f'.commutes s).symm)
  change evaluateChartTwoForm (dualChartPointDerivation f q hq).liftKaehlerDifferential
    (dualChartPointDerivation f r hr).liftKaehlerDifferential (regularChartTraceForm (S := S) E) = _
  rw [evaluate_regularChartTraceForm]
  simp only [dualChartPointDerivation_apply, traceForm_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.sub_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  rfl

/-- The matrix coefficients of a lift form a commuting direction at its
specified special point. -/
def chartLiftDirection (f : C →ₐ[S] K) (q : C →ₐ[S] DualNumber K)
    (hq : (fstHom S K K).comp q = f) :
    commutingDeformations (pointOfHom f).x (pointOfHom f).y := by
  let d := chartMatrixDirection (pointOfHom q)
  refine ⟨d, LinearMap.mem_ker.mpr ((closedPair_iff (pointOfHom f) d).mp ?_)⟩
  have hp : constantChartPoint (pointOfHom q) = pointOfHom f :=
    (pointOfHom_comp (fstHom S K K) q).symm.trans (congrArg pointOfHom hq)
  exact hp ▸ chartMatrixDirection_closed (pointOfHom q)

end FieldEvaluation

end QtSelection.Geometry.TraceBridge
