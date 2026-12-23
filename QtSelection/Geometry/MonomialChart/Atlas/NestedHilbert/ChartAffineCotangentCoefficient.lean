import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCotangentAffineOpen
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalSheafProjective
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCotangentCoefficient

/-!
# Restricting native cotangent coordinates to an affine refinement
-/

noncomputable section

open Module
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open NestedCommutator

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
  (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
  (hs : ∀ i : ULift.{u} (Fin n), ferrersWords E (ix (some i)) = ferrersWords D i)
  (hn : 0 < n)

local notation "C" => nestedChartRing S D E
local notation "P" => universalAdaptedNestedPoint S D E ix hs hn (Nat.succ_pos n)

variable {R : Type u} [CommRing R] [Algebra S R]

/-- Extending a relative cotangent coefficient agrees with the dual change
of coefficients on the normalized tangent slice. -/
theorem chartAffineOpenCotangentEquiv_coefficient (f : AlgHom S C R)
    (hf : f.toRingHom.FormallyEtale) (x : KaehlerDifferential S C) :
    HEq (chartAffineOpenCotangentEquiv S D E hDE ix hs hn f hf
        (letI : Algebra C R := f.toRingHom.toAlgebra;
          (chartRefinementKaehler S D E f hf) ((1 : R) ⊗ₜ[C] x)))
      (letI : Algebra C R := f.toRingHom.toAlgebra;
        (adaptedSliceCoefficientMap_isBaseChange (S := R) (P)).toDual
        (chartUniversalCotangentEquiv S D E hDE ix hs hn x)) := by
  let _ : Algebra C R := f.toRingHom.toAlgebra
  let k := chartRefinementKaehler S D E f hf
  have he := chartPointKaehlerEquivDualSlice_coefficient S D E hDE ix hs hn f x
  change HEq (chartPointKaehlerEquivDualSlice S D E hDE ix hs hn f
    (k.symm (k ((1 : R) ⊗ₜ[C] x)))) _
  rw [LinearEquiv.symm_apply_apply]
  simpa only [AlgHom.comp_id, chartUniversalCotangentEquiv, universalAdaptedNestedPoint,
    LinearEquiv.trans_apply, TensorProduct.lid_symm_apply] using he

end QtSelection.Geometry.MonomialChart.Atlas
