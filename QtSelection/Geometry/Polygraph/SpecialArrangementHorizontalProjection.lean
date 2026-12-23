import QtSelection.Geometry.Polygraph.HorizontalDegreeModule
import QtSelection.Geometry.Polygraph.SpecialArrangementNestedBasis
import Mathlib.Algebra.Polynomial.Basis

/-!
# Horizontal projections on special arrangements

The distinguished variable is vertical, so the horizontal projection
acts coefficientwise on its relative polynomial presentation.
-/

noncomputable section


open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*) [DecidableEq ι]

local notation "A" => CoordinateRing K ι κ
local notation "V" => VerticalRing K ι
local notation "F" => FractionRing V

omit [DecidableEq ι] in
private def specialPolynomialCoeffs : Polynomial A ≃ₗ[V] ℕ →₀ A :=
  ((Polynomial.toFinsuppIsoLinear A).restrictScalars V).trans (AddMonoidAlgebra.coeffLinearEquiv V)

omit [DecidableEq ι] in
private theorem specialPolynomialCoeffs_monomial (n : ℕ) (a : A) :
    specialPolynomialCoeffs K ι κ (Polynomial.monomial n a) = Finsupp.single n a := by
  apply Finsupp.ext
  intro i
  change (Polynomial.monomial n a).coeff i = Finsupp.single n a i
  rw [Polynomial.coeff_monomial, Finsupp.single_apply]

omit [DecidableEq ι] in
private def specialPolynomialHorizontalProjection (d : ℕ) : Polynomial A →ₗ[V] Polynomial A :=
  let c := specialPolynomialCoeffs K ι κ
  c.symm.toLinearMap.comp
    ((Finsupp.mapRange.linearMap (horizontalDegreeProjection K ι κ d)).comp c.toLinearMap)

omit [DecidableEq ι] in
private theorem specialPolynomialHorizontalProjection_monomial (d n : ℕ) (a : A) :
    specialPolynomialHorizontalProjection K ι κ d (Polynomial.monomial n a) =
      Polynomial.monomial n (horizontalDegreeProjection K ι κ d a) := by
  apply (specialPolynomialCoeffs K ι κ).injective
  change (specialPolynomialCoeffs K ι κ)
      ((specialPolynomialCoeffs K ι κ).symm
        (Finsupp.mapRange (horizontalDegreeProjection K ι κ d)
          (map_zero _) (specialPolynomialCoeffs K ι κ (Polynomial.monomial n a)))) = _
  rw [LinearEquiv.apply_symm_apply, specialPolynomialCoeffs_monomial, Finsupp.mapRange_single,
    specialPolynomialCoeffs_monomial]

omit [DecidableEq ι] in
private theorem specialPolynomialHorizontalProjection_coeff (d n : ℕ) (p : Polynomial A) :
    (specialPolynomialHorizontalProjection K ι κ d p).coeff n =
      horizontalDegreeProjection K ι κ d (p.coeff n) := by
  let c := specialPolynomialCoeffs K ι κ
  change c (c.symm (Finsupp.mapRange (horizontalDegreeProjection K ι κ d)
      (map_zero _) (c p))) n = horizontalDegreeProjection K ι κ d (c p n)
  rw [LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply]

omit [DecidableEq ι] in
private theorem orderedAxes_horizontalProjection (d : ℕ) (g : κ → ι) (a : A) :
    orderedCoordinateAxesEquiv K ι (restrict K ι κ g (horizontalDegreeProjection K ι κ d a)) =
      homogeneousComponent d (orderedCoordinateAxesEquiv K ι (restrict K ι κ g a)) := by
  let m : MvPolynomial ι V →+* MvPolynomial ι F := MvPolynomial.map (algebraMap V F)
  apply MvPolynomial.map_injective (algebraMap V F) (IsFractionRing.injective V F)
  change evalHorizontalSections K ι κ (horizontalDegreeProjection K ι κ d a) g =
    m (homogeneousComponent d (orderedCoordinateAxesEquiv K ι (restrict K ι κ g a)))
  rw [horizontalDegreeProjection_apply, evalHorizontalSections_component]
  apply MvPolynomial.ext
  intro e
  change (homogeneousComponent d
    (m (orderedCoordinateAxesEquiv K ι (restrict K ι κ g a)))).coeff e =
    (m (homogeneousComponent d (orderedCoordinateAxesEquiv K ι (restrict K ι κ g a)))).coeff e
  by_cases he : e.degree = d <;>
    simp only [m, coeff_map, coeff_homogeneousComponent, he, ite_true, ite_false, map_zero]

private theorem eraseVariables_horizontalProjection (T : Finset ι) (d : ℕ) (p : MvPolynomial ι V) :
    eraseVariables V T (homogeneousComponent d p) =
      homogeneousComponent d (eraseVariables V T p) := by
  apply MvPolynomial.ext
  intro e
  rw [eraseVariables_coeff, coeff_homogeneousComponent, coeff_homogeneousComponent, eraseVariables_coeff]
  split_ifs <;> rfl

private theorem specialArrangementEval_horizontalProjection (d : ℕ) (g : κ → ι) (j : ι)
    (p : Polynomial A) :
    orderedCoordinateAxesEquiv K ι
        (specialArrangementEval K ι κ g j (specialPolynomialHorizontalProjection K ι κ d p)) =
      homogeneousComponent d (orderedCoordinateAxesEquiv K ι (specialArrangementEval K ι κ g j p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [specialPolynomialHorizontalProjection_monomial]
    change orderedCoordinateAxesEquiv K ι ((Polynomial.monomial n
        (horizontalDegreeProjection K ι κ d a)).eval₂ _ (X (j, true))) =
      homogeneousComponent d (orderedCoordinateAxesEquiv K ι
        ((Polynomial.monomial n a).eval₂ _ (X (j, true))))
    rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial]
    change orderedCoordinateAxesEquiv K ι
        (eraseHorizontal K ι {j} (restrict K ι κ g (horizontalDegreeProjection K ι κ d a)) *
          X (j, true) ^ n) =
      homogeneousComponent d (orderedCoordinateAxesEquiv K ι
        (eraseHorizontal K ι {j} (restrict K ι κ g a) * X (j, true) ^ n))
    simp only [map_mul, map_pow, orderedCoordinateAxesEquiv_vertical,
      orderedCoordinateAxesEquiv_eraseHorizontal, orderedAxes_horizontalProjection]
    change eraseVariables V {j} (homogeneousComponent d
        (orderedCoordinateAxesEquiv K ι (restrict K ι κ g a))) * (C (X j)) ^ n =
      homogeneousComponent d (eraseVariables V {j}
        (orderedCoordinateAxesEquiv K ι (restrict K ι κ g a)) * (C (X j)) ^ n)
    let c := eraseVariables V {j} (orderedCoordinateAxesEquiv K ι (restrict K ι κ g a))
    have hPow : (C (X j) : MvPolynomial ι V) ^ n = C ((X j : V) ^ n) :=
      (map_pow C _ _).symm
    rw [eraseVariables_horizontalProjection]
    change homogeneousComponent d c * (C (X j)) ^ n =
      homogeneousComponent d (c * (C (X j)) ^ n)
    simpa only [hPow, mul_comm] using (homogeneousComponent_C_mul c d ((X j : V) ^ n)).symm

private theorem specialPolynomialHorizontalProjection_mem (original : Finset ι) (added : Finset κ)
    (d : ℕ) {p : Polynomial A} (hp : p ∈ specialArrangementIdeal K ι κ original added) :
    specialPolynomialHorizontalProjection K ι κ d p ∈ specialArrangementIdeal K ι κ original added := by
  apply (mem_specialArrangementIdeal_iff K ι κ original added _).mpr
  intro s
  apply (orderedCoordinateAxesEquiv K ι).injective
  rw [specialArrangementEval_horizontalProjection,
    (mem_specialArrangementIdeal_iff K ι κ original added p).mp hp s, map_zero, map_zero]

variable (original : Finset ι) (added : Finset κ)

local notation "J" => specialArrangementIdeal K ι κ original added
local notation "S" => SpecialArrangementRing K ι κ original added

/-- Horizontal degree projection on the actual special-arrangement ring. -/
def specialArrangementHorizontalProjection (d : ℕ) : S →ₗ[V] S := by
  let q := (Ideal.Quotient.mkₐ V J).toLinearMap
  let g := q.comp (specialPolynomialHorizontalProjection K ι κ d)
  refine LinearMap.liftOfSurjective (f := q) (M₃ := S) Ideal.Quotient.mk_surjective ⟨g, ?_⟩
  intro p hp
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (specialPolynomialHorizontalProjection_mem K ι κ original added d
      (Ideal.Quotient.eq_zero_iff_mem.mp hp))

private theorem specialArrangementHorizontalProjection_mk (d : ℕ) (p : Polynomial A) :
    specialArrangementHorizontalProjection K ι κ original added d (Ideal.Quotient.mk J p) =
      Ideal.Quotient.mk J (specialPolynomialHorizontalProjection K ι κ d p) :=
  LinearMap.equivOfSurjective_apply (f := (Ideal.Quotient.mkₐ V J).toLinearMap)
    Ideal.Quotient.mk_surjective _

@[simp]
theorem specialArrangementHorizontalProjection_monomial (d n : ℕ) (a : A) :
    specialArrangementHorizontalProjection K ι κ original added d
        (Ideal.Quotient.mk J (Polynomial.monomial n a)) =
      Ideal.Quotient.mk J (Polynomial.monomial n (horizontalDegreeProjection K ι κ d a)) := by
  rw [specialArrangementHorizontalProjection_mk, specialPolynomialHorizontalProjection_monomial]

/-- A homogeneous class lifts to a polynomial with homogeneous coefficients
of the same horizontal degree. -/
theorem exists_specialArrangement_homogeneousCoefficients (d : ℕ) (x : S)
    (hx : specialArrangementHorizontalProjection K ι κ original added d x = x) :
    ∃ p : Polynomial A, (∀ n : ℕ, p.coeff n ∈ horizontalDegreeModule K ι κ d) ∧
      Ideal.Quotient.mk J p = x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨specialPolynomialHorizontalProjection K ι κ d p, ?_, ?_⟩
  · intro n
    rw [specialPolynomialHorizontalProjection_coeff]
    exact horizontalDegreeProjection_mem K ι κ d (p.coeff n)
  · simpa only [specialArrangementHorizontalProjection_mk] using hx

/-- Restriction to a smaller eligible set preserves horizontal projections. -/
theorem specialArrangementRestriction_horizontalProjection {small large : Finset ι}
    (h : small ⊆ large) (d : ℕ) (x : SpecialArrangementRing K ι κ large added) :
    specialArrangementRestriction K ι κ h added (specialArrangementHorizontalProjection K ι κ large added d x) =
      specialArrangementHorizontalProjection K ι κ small added d
        (specialArrangementRestriction K ι κ h added x) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [specialArrangementHorizontalProjection_mk, specialArrangementRestriction_mk]

end QtSelection.Geometry.Polygraph
