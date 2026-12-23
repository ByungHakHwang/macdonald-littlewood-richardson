import QtSelection.Geometry.Cohomology.BicomplexRowTruncation
import Mathlib.Algebra.Homology.TotalComplexSymmetry

/-!
# Horizontal cohomology and bounded bicomplex totals

Transposing the bicomplex gives the corresponding total-cohomology calculation
when the horizontal cohomology is concentrated in one column.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

namespace QtSelection.Geometry.Cohomology

universe u

variable {R : Type u} [CommRing R]

local notation "c" => ComplexShape.up ℤ

/-- The vertical complex of the horizontal cohomology groups in degree `p`. -/
abbrev bicomplexRowCohomology (K : HomologicalComplex₂ (ModuleCat.{u} R) c c) (p : ℤ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  bicomplexColumnCohomology K.flip p

/-- For a vertically bounded bicomplex with horizontal cohomology concentrated in degree `p`,
total cohomology is the cohomology of the horizontal-cohomology column, shifted by `p`. -/
def boundedBicomplexTotalSingleHorizontalCohomologyIso (K : HomologicalComplex₂ (ModuleCat.{u} R) c c) (a b p n : ℤ)
    (hK : ∀ q, q ∉ Finset.Icc a b → ∀ r, IsZero ((K.X r).X q))
    (hRow : ∀ q r, r ≠ p → IsZero ((bicomplexRow K q).homology r)) :
    (K.total c).homology n ≅ (bicomplexRowCohomology K p).homology (n - p) :=
  HomologicalComplex.homologyMapIso (K.totalFlipIso c).symm n ≪≫
    boundedBicomplexTotalSingleCohomologyRowIso K.flip a b p n hK hRow

end QtSelection.Geometry.Cohomology
