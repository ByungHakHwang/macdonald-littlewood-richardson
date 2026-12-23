import QtSelection.Geometry.MonomialChart.Atlas.Smooth
import QtSelection.Geometry.Punctual.SmoothStalkRegular

/-!
# Regularity of the localized Ferrers coefficient ring
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u


variable (K : Type u) [Field K] [Algebra ℚ K] {n : ℕ}
  (E : FerrersIndex.{u} n)

/-- Each prime localization of the actual Ferrers chart ring is regular
local, by smoothness of the affine chart over its coefficient field. -/
theorem haimanFerrersCoefficient_isRegularLocalRing
    (p : Ideal (CoordinateRing K (ferrersWords E))) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) := by
  let A := CommRingCat.of (CoordinateRing K (ferrersWords E))
  let x : PrimeSpectrum A := ⟨p, inferInstance⟩
  have := isRegularLocalRing_stalk_of_smooth (chartToBase K (ferrersWords E)) x
  exact IsRegularLocalRing.of_ringEquiv (Spec.stalkIso A x).commRingCatIsoToRingEquiv

end QtSelection.Geometry.Character
