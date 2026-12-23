import QtSelection.Geometry.MonomialChart.Distraction.OrderedFamily
import QtSelection.Geometry.MonomialChart.Atlas.PlaneOpenSpecialization
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.DistinctImage

/-!
# Monomial Hilbert points specialize from distinct configurations
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open Distraction Replication MvPolynomial
open QuadraticChart (PlaneVar)

universe u

variable (K : Type u) [Field K] [Algebra ℚ K] (μ : YoungDiagram)

local instance : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective

local instance : Infinite K := Infinite.of_injective (fun t : ℕ ↦ (t : K)) (Nat.cast_injective (R := K))

/-- The polynomial Newton grid family classified by the actual Hilbert scheme. -/
def namedStandardSmoothingToFerrers (h : 0 < μ.card) :
    Spec (CommRingCat.of (Polynomial K)) ⟶ ferrersScheme K h :=
  familyToFerrers (S := K) h (namedStandardSmoothingFamily K μ)

/-- The origin of the polynomial smoothing is the monomial Hilbert point. -/
theorem namedStandardSmoothingToFerrers_zero (h : 0 < μ.card) :
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) ≫
        namedStandardSmoothingToFerrers K μ h = familyToFerrers (S := K) h (namedDiagramAffineFamily K μ) := by
  have hn := familyToFerrers_natural (S := K) h (namedStandardSmoothingFamily K μ) (Polynomial.aeval (0 : K))
  change familyToFerrers (S := K) h ((namedStandardSmoothingFamily K μ).baseChange
    (Polynomial.evalRingHom (0 : K))) = _ at hn
  rw [namedStandardSmoothingFamily_zero] at hn
  exact hn.symm

/-- Every nonzero parameter on the polynomial smoothing yields a point in the
image of distinct ordered configurations. -/
theorem namedStandardSmoothingToFerrers_mem_distinctHilbertImage (h : 0 < μ.card) {t : K} (ht : t ≠ 0) :
    namedStandardSmoothingToFerrers K μ h (polynomialEvalPrime t) ∈ distinctHilbertImage K h := by
  change familyToFerrers (S := K) h (namedStandardSmoothingFamily K μ) (polynomialEvalPrime t) ∈ _
  rw [← familyToFerrers_at_polynomialEvalPrime]
  exact familyToFerrers_mem_distinctHilbertImage_of_orderedForm K h _ (standardSmoothingGridPoints K μ t)
    (standardSmoothingGridPoints_injective K μ ht) (planeFamilyForm_namedStandardSmoothingFamily_fiber K μ ht)

/-- The monomial point associated with any positive diagram lies in the
closure of the image of the actual distinct locus. -/
theorem namedDiagramAffineFamily_mem_closure_distinctHilbertImage (h : 0 < μ.card) :
    familyToFerrers (S := K) h (namedDiagramAffineFamily K μ) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K) ∈
      closure (distinctHilbertImage K h) := by
  have hZero := congrArg (fun f : Spec (CommRingCat.of K) ⟶ ferrersScheme K h ↦
    f (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)) (namedStandardSmoothingToFerrers_zero K μ h)
  change namedStandardSmoothingToFerrers K μ h (polynomialEvalPrime (0 : K)) = _ at hZero
  rw [← hZero]
  apply mem_closure_iff.mpr
  intro U hU hu
  let f := namedStandardSmoothingToFerrers K μ h
  obtain ⟨a, ha⟩ := exists_unit_polynomialEvalPrime_mem_open (hU.preimage f.continuous)
    ⟨polynomialEvalPrime (0 : K), hu⟩
  exact ⟨f (polynomialEvalPrime (a : K)), ha,
    namedStandardSmoothingToFerrers_mem_distinctHilbertImage K μ h (Units.ne_zero a)⟩

omit [Algebra ℚ K] in
theorem namedDiagramAffineFamily_ideal_eq_renamedDiagramIdeal :
    (namedDiagramAffineFamily K μ).ideal = TraceBridge.renamedDiagramIdeal K μ := by
  have hE : (RowPolynomials.namedPlaneEquiv K).toAlgHom = (TraceBridge.diagramPlaneEquiv K).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change RowPolynomials.namedPlaneEquiv K (X 0) = TraceBridge.diagramPlaneEquiv K (X 0)
      rw [RowPolynomials.namedPlaneEquiv_X_zero, TraceBridge.diagramPlaneEquiv_X_zero]
    · change RowPolynomials.namedPlaneEquiv K (X 1) = TraceBridge.diagramPlaneEquiv K (X 1)
      rw [RowPolynomials.namedPlaneEquiv_X_one, TraceBridge.diagramPlaneEquiv_X_one]
  rw [namedDiagramAffineFamily_ideal]
  change (MonomialTangent.diagramIdeal K μ).map (RowPolynomials.namedPlaneEquiv K).toAlgHom.toRingHom =
    (MonomialTangent.diagramIdeal K μ).map (TraceBridge.diagramPlaneEquiv K).toAlgHom.toRingHom
  rw [hE]

/-- A Hilbert point with the indicated monomial ideal is in the closure of
the distinct image, with the length index determined separately. -/
theorem familyToFerrers_mem_closure_distinctHilbertImage_of_diagramIdeal {n : ℕ} (hn : 0 < n)
    (hμ : μ.card = n) (F : AffineFamily PlaneVar K n) (hF : F.ideal = TraceBridge.renamedDiagramIdeal K μ) :
    familyToFerrers (S := K) hn F (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K) ∈ closure (distinctHilbertImage K hn) := by
  subst n
  rw [show F = namedDiagramAffineFamily K μ from
    AffineFamily.ext (hF.trans (namedDiagramAffineFamily_ideal_eq_renamedDiagramIdeal K μ).symm)]
  exact namedDiagramAffineFamily_mem_closure_distinctHilbertImage K μ hn

end QtSelection.Geometry.MonomialChart.Atlas
