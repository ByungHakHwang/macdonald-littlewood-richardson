import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalActual
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedComplexBaseChange
import QtSelection.Geometry.AffineFamily.ResidualKernelCongruence

/-!
# Coefficient extension of the adapted identification with the embedded residual line
-/

noncomputable section

namespace QtSelection.Geometry.NestedCommutator

open MonomialChart MonomialChart.Representable QuadraticChart

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype ι] [DecidableEq ι]
  {e : Option ι → ℕ × ℕ} (P : AdaptedNestedPoint R e)
  {n m : ℕ} {F : AffineFamily PlaneVar R n} {G : AffineFamily PlaneVar R m}
  {F' : AffineFamily PlaneVar A n} {G' : AffineFamily PlaneVar A m}
  (h : G.ideal ≤ F.ideal) (h' : G'.ideal ≤ F'.ideal)
  (hF : F.baseChange (algebraMap R A) = F') (hG : G.baseChange (algebraMap R A) = G')

local notation "P'" => P.map (algebraMap R A)

/-- The identification of the adapted residual line with the actual quotient
kernel commutes with extending coefficients in both embedded families. -/
theorem adaptedResidualLineEquivFamily_coefficient
    (hBig : P.largerPoint.toOperators.ideal = G.ideal)
    (hSmall : P.smallerPoint.toOperators.ideal = F.ideal)
    (hBig' : (P').largerPoint.toOperators.ideal = G'.ideal)
    (hSmall' : (P').smallerPoint.toOperators.ideal = F'.ideal)
    (y : AdaptedResidualLine P) :
    adaptedResidualLineEquivFamily (P') F' G' h' hBig' hSmall'
        (adaptedResidualLineCoefficientMap P y) =
      AffineFamily.containmentKernelCoefficientMapOfEq h h' hF hG
        (adaptedResidualLineEquivFamily P F G h hBig hSmall y) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective y.val
  have hSrc : (adaptedResidualLineEquivFamily P F G h hBig hSmall y).val =
      Ideal.Quotient.mk G.ideal p := by
    change Ideal.quotientEquivAlgOfEq R hBig y.val = _
    rw [← hp, Ideal.quotientEquivAlgOfEq_mk]
  apply Subtype.ext
  change Ideal.quotientEquivAlgOfEq A hBig' (adaptedLargeQuotientCoefficientMap P y.val) = _
  rw [← hp, adaptedLargeQuotientCoefficientMap, matrixPointQuotientCoefficientMap_mk,
    Ideal.quotientEquivAlgOfEq_mk]
  exact (AffineFamily.containmentKernelCoefficientMapOfEq_val_mk h h' hF hG _ _ hSrc).symm

end QtSelection.Geometry.NestedCommutator
