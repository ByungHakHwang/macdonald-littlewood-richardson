import QtSelection.Geometry.MonomialTangent.TraceBridge.RegularOverlap

/-!
# Evaluation of regular two-forms on point lifts

A pair of derivations evaluates a Kähler two-form by the alternating
determinant of the two induced linear functionals. On the trace form, this
evaluation commutes with restriction of the two dual-number lifts.
-/

noncomputable section

namespace QtSelection.Geometry.TraceBridge

open MonomialChart.Representable TrivSqZeroExt
open scoped Matrix

set_option quotPrecheck false
set_option hygiene false
local notation "Ω" => KaehlerDifferential S R
set_option hygiene true

variable {S R K : Type*} [CommRing S] [CommRing R] [CommRing K]
  [Algebra S R] [Algebra S K]

section Derivations

variable [Algebra R K]

private def scalarDeterminant : (Fin 2 → K) [⋀^Fin 2]→ₗ[R] K where
  toMultilinearMap := (Matrix.detRowAlternating (R := K) (n := Fin 2)).toMultilinearMap.restrictScalars R
  map_eq_zero_of_eq' v i j he hij := by
    change (Matrix.detRowAlternating (R := K) (n := Fin 2)) v = 0
    exact Matrix.detRowAlternating.map_eq_zero_of_eq v he hij

variable [IsScalarTower S R K]

/-- Evaluate a Kähler two-form on two derivations into the same algebra point. -/
def evaluateKaehlerTwoForm (D D' : Derivation S R K) : (⋀[R]^2 Ω) →ₗ[R] K :=
  exteriorPower.alternatingMapLinearEquiv
    (scalarDeterminant.compLinearMap
      (LinearMap.pi ![D.liftKaehlerDifferential, D'.liftKaehlerDifferential]))

/-- A wedge of exact one-forms is evaluated by a two-by-two determinant. -/
theorem evaluateKaehlerTwoForm_D_wedge (D D' : Derivation S R K) (a b : R) :
    evaluateKaehlerTwoForm D D' (exteriorPower.ιMulti R 2
      ![KaehlerDifferential.D S R a, KaehlerDifferential.D S R b]) =
      D a * D' b - D' a * D b := by
  rw [evaluateKaehlerTwoForm, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change Matrix.det (Matrix.of (fun i j : Fin 2 ↦
    (![D.liftKaehlerDifferential, D'.liftKaehlerDifferential] : Fin 2 → Ω →ₗ[R] K) j
      (![KaehlerDifferential.D S R a, KaehlerDifferential.D S R b] i))) = _
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Derivation.liftKaehlerDifferential_comp_D]

end Derivations

/-- Interpret two derivations using the scalar action of the indicated point.
The evaluator is presented as linear over the original coefficient ring. -/
def evaluateKaehlerTwoFormAtPoint (e : R →ₐ[S] K)
    (D D' : letI : Algebra R K := e.toRingHom.toAlgebra; Derivation S R K) :
    (⋀[R]^2 Ω) →ₗ[S] K := by
  letI : Algebra R K := e.toRingHom.toAlgebra
  letI : IsScalarTower S R K := IsScalarTower.of_algebraMap_eq (fun s ↦ (e.commutes s).symm)
  exact (evaluateKaehlerTwoForm D D').restrictScalars S

/-- A lift to the dual numbers determines the derivation of its first-order coefficients. -/
def dualPointDerivation (e : R →ₐ[S] K) (p : R →ₐ[S] DualNumber K)
    (hp : (fstHom S K K).comp p = e) :
    letI : Algebra R K := e.toRingHom.toAlgebra
    Derivation S R K := by
  letI : Algebra R K := e.toRingHom.toAlgebra
  refine Derivation.mk' {
    toFun := fun a ↦ (p a).snd
    map_add' := fun a b ↦ by rw [map_add, snd_add]
    map_smul' := ?_ } ?_
  · intro s a
    rw [map_smul, snd_smul, RingHom.id_apply]
  · intro a b
    have hfst (x : R) : (p x).fst = e x := AlgHom.congr_fun hp x
    change (p (a * b)).snd = e a * (p b).snd + e b * (p a).snd
    simp only [map_mul, DualNumber.snd_mul, hfst, mul_comm (p a).snd]

@[simp] theorem dualPointDerivation_apply (e : R →ₐ[S] K) (p : R →ₐ[S] DualNumber K)
    (hp : (fstHom S K K).comp p = e) (a : R) :
    letI : Algebra R K := e.toRingHom.toAlgebra
    dualPointDerivation e p hp a = (p a).snd := rfl

/-- Evaluate a Kähler two-form on two dual-number lifts of the same point. -/
def evaluateKaehlerTwoFormOnLifts (e : R →ₐ[S] K) (p q : R →ₐ[S] DualNumber K)
    (hp : (fstHom S K K).comp p = e) (hq : (fstHom S K K).comp q = e) :
    (⋀[R]^2 Ω) →ₗ[S] K :=
  evaluateKaehlerTwoFormAtPoint e (dualPointDerivation e p hp) (dualPointDerivation e q hq)

theorem evaluateKaehlerTwoFormOnLifts_D_wedge (e : R →ₐ[S] K) (p q : R →ₐ[S] DualNumber K)
    (hp : (fstHom S K K).comp p = e) (hq : (fstHom S K K).comp q = e) (a b : R) :
    evaluateKaehlerTwoFormOnLifts e p q hp hq (exteriorPower.ιMulti R 2
      ![KaehlerDifferential.D S R a, KaehlerDifferential.D S R b]) =
      (p a).snd * (q b).snd - (q a).snd * (p b).snd := by
  let _ : Algebra R K := e.toRingHom.toAlgebra
  let _ : IsScalarTower S R K := IsScalarTower.of_algebraMap_eq (fun s ↦ (e.commutes s).symm)
  change evaluateKaehlerTwoForm (dualPointDerivation e p hp) (dualPointDerivation e q hq) _ = _
  rw [evaluateKaehlerTwoForm_D_wedge]
  rfl

section Trace

variable {ι : Type*} [Fintype ι]

/-- The trace of two Kähler differentials is the sum of the wedges of
the transposed pairs of matrix entries. -/
theorem kaehlerTwoForm_eq_sum_wedge (x y : Matrix ι ι R) :
    kaehlerTwoForm S x y =
      ∑ i, ∑ j, exteriorPower.ιMulti R 2
        ![KaehlerDifferential.D S R (x i j), KaehlerDifferential.D S R (y j i)] := by
  apply Subtype.ext
  simp only [Submodule.coe_sum, exteriorPower.ιMulti_apply_coe, kaehlerTwoForm,
    kaehlerTraceForm, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    matrixExteriorDerivative, Matrix.map_apply, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  rfl

variable [DecidableEq ι] {E : ι → ℕ × ℕ}

local notation "C" => CoordinateRing S E

private theorem evaluateRegularChartTraceFormOnLifts_eq_sum
    (e : C →ₐ[S] K) (p q : C →ₐ[S] DualNumber K)
    (hp : (fstHom S K K).comp p = e) (hq : (fstHom S K K).comp q = e) :
    evaluateRegularChartTraceFormOnLifts e p q hp hq =
      ∑ i, ∑ j, ((p (coordinateX (S := S) E i j)).snd *
        (q (coordinateY (S := S) E j i)).snd -
        (q (coordinateX (S := S) E i j)).snd *
        (p (coordinateY (S := S) E j i)).snd) := by
  let A := CoordinateRing S E
  let e' : A →ₐ[S] K := e
  let _ : Algebra A K := e'.toRingHom.toAlgebra
  let _ : IsScalarTower S A K := IsScalarTower.of_algebraMap_eq (R := S) (S := A) (A := K)
    (fun s ↦ (e'.commutes s).symm)
  change evaluateChartTwoForm (dualChartPointDerivation e p hp).liftKaehlerDifferential
    (dualChartPointDerivation e q hq).liftKaehlerDifferential (regularChartTraceForm (S := S) E) = _
  rw [evaluate_regularChartTraceForm]
  rfl

/-- Evaluating the pullback of the trace two-form is the same as evaluating
the chart trace form on the two restricted lifts. -/
theorem evaluate_pullbackRegularChartTraceFormOnLifts
    (f : C →ₐ[S] R) (e : R →ₐ[S] K) (p q : R →ₐ[S] DualNumber K)
    (hp : (fstHom S K K).comp p = e) (hq : (fstHom S K K).comp q = e) :
    evaluateKaehlerTwoFormOnLifts e p q hp hq (pullbackRegularChartTraceForm f) =
      evaluateRegularChartTraceFormOnLifts (e.comp f) (p.comp f) (q.comp f)
        (congrArg (fun g : R →ₐ[S] K ↦ g.comp f) hp)
        (congrArg (fun g : R →ₐ[S] K ↦ g.comp f) hq) := by
  rw [pullbackRegularChartTraceForm_eq, kaehlerTwoForm_eq_sum_wedge]
  simp only [map_sum, evaluateKaehlerTwoFormOnLifts_D_wedge]
  exact (evaluateRegularChartTraceFormOnLifts_eq_sum (e.comp f) (p.comp f) (q.comp f)
    (congrArg (fun g : R →ₐ[S] K ↦ g.comp f) hp)
    (congrArg (fun g : R →ₐ[S] K ↦ g.comp f) hq)).symm

end Trace

end QtSelection.Geometry.TraceBridge
