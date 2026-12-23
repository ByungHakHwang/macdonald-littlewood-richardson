import QtSelection.Geometry.Canonical.ClosedImmersionAffineTopDualSections
import QtSelection.Geometry.Canonical.ClosedImmersionStalkTopDual
import QtSelection.Geometry.Canonical.RelativeExteriorCotangentPointCoefficients

/-!
# Native affine and stalk coordinates of the determinant-valued target
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open QtSelection.Algebra

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

set_option hygiene false
local notation "V" => i ⁻¹ᵁ U
local notation "QuotSec" => Γ(X, i ⁻¹ᵁ U)
local notation "QuotStk" => X.presheaf.stalk y
local notation "aKB" => ((affineBaseSections κ (i ≫ f)).app (op V)).hom.toAlgebra
local notation "aKD" => affineBaseStalkAlgebra κ (i ≫ f) y
local notation "aBD" => (X.presheaf.germ (i ⁻¹ᵁ U) y hy).hom.toAlgebra
local notation "ω" => relativeExteriorCotangentSheaf κ (i ≫ f)
local notation "Push" => Scheme.Modules.pushforward i
set_option hygiene true

variable (κ : Type u) [CommRing κ] {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
  (f : Y ⟶ Spec (CommRingCat.of κ)) {U : Y.Opens} (hU : IsAffineOpen U) (y : X) (hy : i y ∈ U)

/-- Evaluating the determinant-valued direct image after taking a native
germ gives the coefficient extension of the affine evaluation. -/
theorem closedImmersionTopDualTargetCoords_germ (M : X.Modules) [M.IsQuasicoherent] (s : ℕ)
    (hEval : Function.Bijective (schemeModuleInternalHomStalkEval M (ω s) y))
    (φ : Γ((Push).obj (schemeModuleInternalHom M (ω s)), U)) (m : Γ(M, V)) :
    letI : Algebra κ QuotSec := aKB
    letI : Algebra κ QuotStk := aKD
    letI : Algebra QuotSec QuotStk := aBD
    letI : IsScalarTower κ QuotSec QuotStk := isScalarTower_affineBaseSections_stalk κ (i ≫ f) y V hy
    (show schemeModuleStalk M y →ₗ[QuotStk] (⋀[QuotStk]^s Ω[QuotStk⁄κ]) from
      closedImmersionStalkTopDualTargetEquiv κ i f y M s hEval
        (relativeExteriorCotangentStalkEquiv κ (i ≫ f) s y)
        (schemeModuleStalkGerm ((Push).obj (schemeModuleInternalHom M (ω s))) (i y) U hy φ))
      (schemeModuleStalkGerm M y V hy m) =
    exteriorCoefficientMap (A := QuotStk) s (KaehlerDifferential.map κ κ QuotSec QuotStk)
      ((show Γ(M, V) →ₗ[QuotSec] (⋀[QuotSec]^s Ω[QuotSec⁄κ]) from
        closedImmersionAffineTopDualTargetSectionsEquiv κ i f hU M s φ) m) := by
  let _ : Algebra κ QuotSec := aKB
  let _ : Algebra κ QuotStk := aKD
  let _ : Algebra QuotSec QuotStk := aBD
  let _ : IsScalarTower κ QuotSec QuotStk := isScalarTower_affineBaseSections_stalk κ (i ≫ f) y V hy
  let H := schemeModuleInternalHom M (ω s)
  let W := (Push).obj H
  let e := relativeExteriorCotangentStalkEquiv κ (i ≫ f) s y
  let u := schemeModuleStalkGerm M y V hy m
  let w := schemeModuleInternalHomSectionEval M (ω s) V φ m
  let v := (relativeExteriorCotangentSectionsEquiv κ (i ≫ f) s (hU.preimage i)).symm w
  have hGerm : (closedImmersionModulePushforwardStalkIso i H y).hom
      (schemeModuleStalkGerm W (i y) U hy φ) = schemeModuleStalkGerm H y V hy φ :=
    schemeModulePushforwardStalkMap_germ i H y U hy φ
  have hEval' : schemeModuleInternalHomStalkEval M (ω s) y (schemeModuleStalkGerm H y V hy φ) u =
      schemeModuleStalkGerm (ω s) y V hy w := schemeModuleInternalHomStalkEval_germ y V hy φ m
  have hv : (relativeExteriorCotangentSectionsEquiv κ (i ≫ f) s (hU.preimage i)) v = w :=
    (relativeExteriorCotangentSectionsEquiv κ (i ≫ f) s (hU.preimage i)).apply_symm_apply w
  change e (schemeModuleInternalHomStalkEval M (ω s) y
      ((closedImmersionModulePushforwardStalkIso i H y).hom (schemeModuleStalkGerm W (i y) U hy φ)) u) =
    exteriorCoefficientMap (A := QuotStk) s (KaehlerDifferential.map κ κ QuotSec QuotStk) v
  calc
    _ = e (schemeModuleInternalHomStalkEval M (ω s) y (schemeModuleStalkGerm H y V hy φ) u) :=
      congrArg (fun z ↦ e (schemeModuleInternalHomStalkEval M (ω s) y z u)) hGerm
    _ = e (schemeModuleStalkGerm (ω s) y V hy w) := congrArg e hEval'
    _ = relativeExteriorCotangentStalkGerm κ (i ≫ f) y s V hy v :=
      (congrArg (fun z ↦ e (schemeModuleStalkGerm (ω s) y V hy z)) hv.symm).trans
        (relativeExteriorCotangentStalkEquiv_germ κ (i ≫ f) s y (hU.preimage i) hy v)
    _ = _ := relativeExteriorCotangentStalkGerm_eq_exteriorCoefficientMap κ (i ≫ f) y hy s v

end QtSelection.Geometry.Canonical
