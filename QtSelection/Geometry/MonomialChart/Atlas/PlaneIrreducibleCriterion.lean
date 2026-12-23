import QtSelection.Geometry.GraphOpenClosure.StalkComponents
import QtSelection.Geometry.MonomialChart.Atlas.PlaneComponents

/-!
# Irreducibility from the monomial specializations
-/

open AlgebraicGeometry Set

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable GraphOpenClosure
open QuadraticChart (PlaneVar)

variable {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ}

/-- An irreducible family whose closure meets all the monomial points forces
the entire Hilbert scheme to be irreducible if those points have domain stalks. -/
theorem isIrreducibleSpace_ferrers_of_monomials_mem_closure (hn : 0 < n)
    {U : Set (ferrersScheme K hn)} (hU : IsIrreducible U)
    (hMonomial : ∀ (D : YoungDiagram) (_ : D.card = n) (F : AffineFamily PlaneVar K n),
      F.ideal = TraceBridge.renamedDiagramIdeal K D →
      ∃ x : ferrersScheme K hn,
        familyToFerrers (S := K) hn F (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K) = x ∧
        x ∈ closure U ∧ IsDomain ((ferrersScheme K hn).presheaf.stalk x)) :
    IrreducibleSpace (ferrersScheme K hn) := by
  obtain ⟨C₀, hC₀, hUC₀⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (closure U) hU.closure
  refine isIrreducibleSpace_ferrers_of_monomialComponents hn C₀ hC₀ ?_
  intro D hD F hI C hC hxC
  obtain ⟨x, hx, hxU, hDomain⟩ := hMonomial D hD F hI
  exact component_eq_of_mem_of_stalk_domain x hC hC₀ (hx ▸ hxC) (hUC₀ hxU)

end QtSelection.Geometry.MonomialChart.Atlas
