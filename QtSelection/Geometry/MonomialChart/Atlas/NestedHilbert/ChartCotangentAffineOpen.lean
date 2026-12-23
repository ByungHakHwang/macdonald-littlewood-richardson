import QtSelection.Geometry.Canonical.AffineOpenKaehler
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCotangentPointEvaluation

/-!
# Native cotangent and tangent coordinates of an affine refinement of a Ferrers chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open NestedCommutator TraceBridge

universe u

variable (S : Type u) [CommRing S] [rat : Algebra ℚ S] {n : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
  (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
  (hs : ∀ i : ULift.{u} (Fin n), ferrersWords E (ix (some i)) = ferrersWords D i)
  (hn : 0 < n) {R : Type u} [CommRing R] [Algebra S R]
  (f : AlgHom S (nestedChartRing S D E) R)

local notation "C" => nestedChartRing S D E
local notation "P" => adaptedNestedChartPointEquiv S D E ix hs hn (Nat.succ_pos n) f
local notation "δC" => chartPointDerivationLinearEquivSlice S D E ix hs hn (Nat.succ_pos n) f
local notation "κC" => chartPointKaehlerDualEquivSlice S D E ix hs hn (Nat.succ_pos n) f

omit rat in
/-- Restrict a derivation of the refinement's coordinate ring to the chart ring. -/
def chartRestrictDerivation (δ : Derivation S R R) : PointDerivation f := by
  let _ : Algebra C R := f.toRingHom.toAlgebra
  let _ : IsScalarTower S C R := IsScalarTower.of_algebraMap_eq (fun s ↦ (f.commutes s).symm)
  exact δ.compAlgebraMap C

omit rat in
@[simp]
theorem chartRestrictDerivation_apply (δ : Derivation S R R) (x : C) :
    chartRestrictDerivation S D E f δ x = δ (f x) := rfl

variable (hf : f.toRingHom.FormallyEtale)

omit rat in
/-- Relative Kähler differentials of an affine refinement are those of
the original chart after extending coefficients. -/
def chartRefinementKaehler :
    let _ : Algebra C R := f.toRingHom.toAlgebra
    R ⊗[C] KaehlerDifferential S C ≃ₗ[R] KaehlerDifferential S R := by
  let _ : Algebra C R := f.toRingHom.toAlgebra
  let _ : IsScalarTower S C R := IsScalarTower.of_algebraMap_eq (fun s ↦ (f.commutes s).symm)
  let _ : Algebra.FormallyEtale C R := hf
  exact KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale S C R

omit rat in
/-- The affine refinement sends a simple tensor of a universal differential to its coefficient image. -/
theorem chartRefinementKaehler_tmul_d (r : R) (x : C) :
    let _ : Algebra C R := f.toRingHom.toAlgebra
    chartRefinementKaehler S D E f hf (r ⊗ₜ[C] KaehlerDifferential.D S C x) =
      r • KaehlerDifferential.D S R (f x) := by
  let _ : Algebra C R := f.toRingHom.toAlgebra
  let _ : IsScalarTower S C R := IsScalarTower.of_algebraMap_eq (fun s ↦ (f.commutes s).symm)
  let _ : Algebra.FormallyEtale C R := hf
  change KaehlerDifferential.mapBaseChange S C R (r ⊗ₜ[C] KaehlerDifferential.D S C x) = _
  rw [KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D]
  rfl

omit rat in
/-- On a smaller affine open, derivations of its own coordinate ring give
the actual normalized tangent directions in the Ferrers frame. -/
def chartAffineOpenTangentEquiv : Derivation S R R ≃ₗ[R] AdaptedDirectionSlice P := by
  let _ : Algebra C R := f.toRingHom.toAlgebra
  exact (KaehlerDifferential.linearMapEquivDerivation S R).symm ≪≫ₗ
    (chartRefinementKaehler S D E f hf).dualMap ≪≫ₗ (κC)

include hDE in
/-- The native cotangent of the smaller affine open is the dual of the
actual normalized tangent directions in the Ferrers frame. -/
def chartAffineOpenCotangentEquiv : KaehlerDifferential S R ≃ₗ[R] Dual R (AdaptedDirectionSlice P) := by
  let _ : Algebra C R := f.toRingHom.toAlgebra
  exact (chartRefinementKaehler S D E f hf).symm ≪≫ₗ (chartPointKaehlerEquivDualSlice S D E hDE ix hs hn f)

omit rat in
private theorem chartRefinementKaehler_dual_lift (δ : Derivation S R R) :
    let _ : Algebra C R := f.toRingHom.toAlgebra
    (chartRefinementKaehler S D E f hf).dualMap δ.liftKaehlerDifferential =
      (chartRestrictDerivation S D E f δ).liftKaehlerDifferential.liftBaseChange R := by
  let _ : Algebra C R := f.toRingHom.toAlgebra
  let e := chartRefinementKaehler S D E f hf
  let F := e.dualMap δ.liftKaehlerDifferential
  let G := (chartRestrictDerivation S D E f δ).liftKaehlerDifferential.liftBaseChange R
  change F = G
  apply (LinearMap.liftBaseChangeEquiv R).symm.injective
  have h : (LinearMap.liftBaseChangeEquiv R).symm F = (LinearMap.liftBaseChangeEquiv R).symm G := by
    apply Derivation.liftKaehlerDifferential_unique
    ext x
    change δ.liftKaehlerDifferential (e (1 ⊗ₜ[C] KaehlerDifferential.D S C x)) =
      G (1 ⊗ₜ[C] KaehlerDifferential.D S C x)
    rw [show e (1 ⊗ₜ[C] KaehlerDifferential.D S C x) =
      (1 : R) • KaehlerDifferential.D S R (f x) from chartRefinementKaehler_tmul_d S D E f hf 1 x,
      one_smul, Derivation.liftKaehlerDifferential_comp_D]
    rw [show G (1 ⊗ₜ[C] KaehlerDifferential.D S C x) =
      (1 : R) • (chartRestrictDerivation S D E f δ).liftKaehlerDifferential (KaehlerDifferential.D S C x)
        from LinearMap.liftBaseChange_tmul _ _ _ _]
    rw [one_smul, Derivation.liftKaehlerDifferential_comp_D, chartRestrictDerivation_apply]
  exact h

omit rat in
theorem chartAffineOpenTangentEquiv_apply (δ : Derivation S R R) :
    chartAffineOpenTangentEquiv S D E ix hs hn f hf δ = (δC) (chartRestrictDerivation S D E f δ) := by
  let _ : Algebra C R := f.toRingHom.toAlgebra
  change (κC) ((chartRefinementKaehler S D E f hf).dualMap δ.liftKaehlerDifferential) = _
  rw [chartRefinementKaehler_dual_lift, chartPointKaehlerDualEquivSlice_lift]

/-- Native chart cotangent and tangent coordinates evaluate by the actual
universal derivation pairing on the refinement's coefficient ring. -/
theorem chartAffineOpenCotangentEquiv_apply
    (z : KaehlerDifferential S R) (δ : Derivation S R R) :
    chartAffineOpenCotangentEquiv S D E hDE ix hs hn f hf z
      (chartAffineOpenTangentEquiv S D E ix hs hn f hf δ) = δ.liftKaehlerDifferential z := by
  let _ : Algebra C R := f.toRingHom.toAlgebra
  let k := chartRefinementKaehler S D E f hf
  change (κC).symm ((κC) (k.dualMap δ.liftKaehlerDifferential)) (k.symm z) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.dualMap_apply, LinearEquiv.apply_symm_apply]

end QtSelection.Geometry.MonomialChart.Atlas
