import QtSelection.Geometry.MonomialChart.Atlas.MonomialDistinctClosure
import QtSelection.Geometry.MonomialChart.Atlas.PlaneIrreducibleCriterion
import QtSelection.Geometry.MonomialChart.Atlas.Smooth

/-!
# Integral plane Hilbert schemes from the monomial stalks
-/

open AlgebraicGeometry

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable
open QuadraticChart (PlaneVar)

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ}

/-- If the monomial stalks are domains, smoothness and the two polynomial
specializations imply integrality of the actual Hilbert scheme. -/
theorem ferrers_isIntegral_of_monomial_stalks (hn : 0 < n)
    (hDomain : ∀ (D : YoungDiagram) (_ : D.card = n) (F : AffineFamily PlaneVar K n),
      F.ideal = TraceBridge.renamedDiagramIdeal K D →
      IsDomain ((ferrersScheme K hn).presheaf.stalk
        (familyToFerrers (S := K) hn F (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)))) :
    IsIntegral (ferrersScheme K hn) := by
  refine (isIntegral_iff_irreducibleSpace_and_isReduced (ferrersScheme K hn)).mpr ⟨?_, inferInstance⟩
  refine isIrreducibleSpace_ferrers_of_monomials_mem_closure hn
    (distinctHilbertImage_isIrreducible K hn) ?_
  intro D hD F hI
  exact ⟨_, rfl, familyToFerrers_mem_closure_distinctHilbertImage_of_diagramIdeal K D hn hD F hI,
    hDomain D hD F hI⟩

end QtSelection.Geometry.MonomialChart.Atlas
