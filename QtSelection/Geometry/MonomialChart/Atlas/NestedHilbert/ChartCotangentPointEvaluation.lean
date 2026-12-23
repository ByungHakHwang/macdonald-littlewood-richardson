import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalWithBases

/-!
# Evaluation of actual relative differentials in an adapted nested chart
-/

noncomputable section

open Module
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open NestedCommutator TraceBridge

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
  (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
  (hs : ∀ i : ULift.{u} (Fin n), ferrersWords E (ix (some i)) = ferrersWords D i)
  (hn : 0 < n) {R : Type u} [CommRing R] [Algebra S R]
  (f : AlgHom S (nestedChartRing S D E) R)

local notation "C" => nestedChartRing S D E
local notation "derivEquiv" => chartPointDerivationLinearEquivSlice S D E ix hs hn (Nat.succ_pos n) f
local notation "dualEquiv" => chartPointKaehlerDualEquivSlice S D E ix hs hn (Nat.succ_pos n) f
local notation "cotangentEquiv" => chartPointKaehlerEquivDualSlice S D E hDE ix hs hn f

set_option maxHeartbeats 2100000 in
omit [Algebra ℚ S] in
/-- The chosen chart's point derivation and computed tangent slice are related
by the ordinary universal lift through the Kähler module. -/
theorem chartPointKaehlerDualEquivSlice_lift (δ : PointDerivation f) :
    let _ : Algebra C R := f.toRingHom.toAlgebra
    (dualEquiv) (δ.liftKaehlerDifferential.liftBaseChange R) = (derivEquiv) δ := by
  let _ : Algebra C R := f.toRingHom.toAlgebra
  let _ : IsScalarTower S C R := IsScalarTower.of_algebraMap_eq (fun s ↦ (f.commutes s).symm)
  change (derivEquiv) ((KaehlerDifferential.linearMapEquivDerivation S (C))
    ((LinearMap.liftBaseChangeEquiv R).symm (δ.liftKaehlerDifferential.liftBaseChange R))) = _
  rw [show δ.liftKaehlerDifferential.liftBaseChange R =
      (LinearMap.liftBaseChangeEquiv R) δ.liftKaehlerDifferential from rfl,
    LinearEquiv.symm_apply_apply]
  exact congrArg (derivEquiv) ((KaehlerDifferential.linearMapEquivDerivation S (C)).apply_symm_apply δ)

/-- The chart's cotangent coordinate evaluates the normalized tangent lift
by applying its defining derivation to the original algebra element. -/
theorem chartPointKaehlerEquivDualSlice_apply_tmul_d (δ : PointDerivation f) (a : R) (c : C) :
    let _ : Algebra C R := f.toRingHom.toAlgebra
    (cotangentEquiv) (a ⊗ₜ[C] KaehlerDifferential.D S (C) c) ((derivEquiv) δ) = a * δ c := by
  let _ : Algebra C R := f.toRingHom.toAlgebra
  let x := a ⊗ₜ[C] KaehlerDifferential.D S (C) c
  change (dualEquiv).symm ((derivEquiv) δ) x = _
  rw [← chartPointKaehlerDualEquivSlice_lift S D E ix hs hn f δ, LinearEquiv.symm_apply_apply]
  change δ.liftKaehlerDifferential.liftBaseChange R (a ⊗ₜ[C] KaehlerDifferential.D S (C) c) = _
  rw [LinearMap.liftBaseChange_tmul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]

end QtSelection.Geometry.MonomialChart.Atlas
