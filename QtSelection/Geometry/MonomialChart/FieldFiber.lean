import QtSelection.Geometry.AffineFamily
import QtSelection.Geometry.MonomialChart.FerrersCover

/-!
# Ferrers charts on field fibers of affine families

An affine family of constant rank has a Ferrers monomial basis on each
residue-field fiber, with exactly as many cells as the length of the family.
-/

namespace QtSelection.Geometry.AffineFamily

open MonomialChart (HasMonomialBasis)
open QuadraticChart (PlaneVar)

variable {K R : Type*} [Field K] [CommRing R] {n : ℕ}

/-- A field-valued family of length `n` has a Ferrers basis with `n` cells. -/
theorem exists_field_ferrers_basis (F : AffineFamily PlaneVar K n) :
    ∃ D : YoungDiagram, D.card = n ∧
      HasMonomialBasis (fun c : ↥D.cells => c.val.swap) F.ideal := by
  obtain ⟨D, hc, hb⟩ := MonomialChart.exists_ferrers_basis F.ideal
  let p : PrimeSpectrum K := ⟨⊥, Ideal.isPrime_bot⟩
  have hp := F.rankAtStalk_eq p
  rw [Module.rankAtStalk_eq_finrank_of_free] at hp
  exact ⟨D, hc.trans hp, hb⟩

/-- Each residue-field fiber of an affine family has a Ferrers basis of the prescribed size. -/
theorem exists_residue_ferrers_basis (F : AffineFamily PlaneVar R n) (p : PrimeSpectrum R) :
    ∃ D : YoungDiagram, D.card = n ∧
      HasMonomialBasis (fun c : ↥D.cells => c.val.swap)
        (F.baseChange (algebraMap R p.asIdeal.ResidueField)).ideal :=
  (F.baseChange (algebraMap R p.asIdeal.ResidueField)).exists_field_ferrers_basis

end QtSelection.Geometry.AffineFamily
