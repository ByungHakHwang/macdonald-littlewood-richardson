import QtSelection.Geometry.Canonical.SchemeModulePullbackUnitComposition
import QtSelection.Geometry.Canonical.SchemeModuleTensorPullbackNaturality
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedLargerDeterminantPullbackUnit

/-!
# Pullback of a larger determinant generator to the ordered tensor chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily Canonical QuadraticChart Representable

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable (K : Type u) [Field K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))

local notation "C" => CoordinateRing K (ferrersWords E)
local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "j" => nestedChartToGlobal K D E (Nat.succ_pos k) (Nat.succ_pos (k + 1))
local notation "p" => Spec.map (CommRingCat.ofHom (AlgHom.id K R).toRingHom) ≫ j
local notation "F₀" => largerFerrersUniversalFamily K k E
local notation "F" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1)
  ((p) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1))
local notation "β" => Spec.map (CommRingCat.ofHom (nestedChartLargerCoeffHom K k D E).toRingHom)
local notation "b" => Spec.algebraMap R A
local notation "V" => ⋀[C]^((k + 1) + 1) (MvPolynomial PlaneVar C ⧸ (F₀).ideal)
local notation "W" => ⋀[R]^((k + 1) + 1) (MvPolynomial PlaneVar R ⧸ (F).ideal)
local notation "H₀" => ModuleCat.of C (Module.Dual C (V))
local notation "H" => ModuleCat.of R (Module.Dual R (W))

local instance largerDeterminantCompositeUnitAlgebra : Algebra C R :=
  (nestedChartLargerCoeffHom K k D E).toRingHom.toAlgebra

local notation "h" => (nestedChartSecondFamily_eq_baseChange K k D E).symm
local notation "d" => containmentSmallerChartCoefficientDualEquiv (F) (F₀) (h)
local notation "L" => largerFerrersDeterminantDualSheaf K k E
local notation "e" => nestedChartLargerDeterminantPullbackIso K k D E

/-- The native coefficient generator on the ordered tensor chart is the
pullback unit of the original Ferrers determinant, along the whole composite. -/
theorem orderedNestedLargerDeterminantComposite_hom_top_unit (l : H₀) :
    ((Scheme.Modules.pullback (b)).mapIso (e).symm ≪≫
        (Scheme.Modules.pullbackComp (b) (β)).app (L)).hom.app ⊤
      (schemeModulePullbackSectionHom (b) (tilde (H)) ⊤
        (tilde.toOpen («R» := CommRingCat.of R) (H) ⊤ ((d) ((1 : R) ⊗ₜ[C] l)))) =
    schemeModulePullbackSectionHom (b ≫ β) (L) ⊤ (tilde.toOpen («R» := CommRingCat.of C) (H₀) ⊤ l) := by
  let x := tilde.toOpen («R» := CommRingCat.of C) (H₀) ⊤ l
  let y := schemeModulePullbackSectionHom (β) (L) ⊤ x
  let z := tilde.toOpen («R» := CommRingCat.of R) (H) ⊤ ((d) ((1 : R) ⊗ₜ[C] l))
  let u := e
  let q := (Scheme.Modules.pullbackComp (b) (β)).app (L)
  have hu : u.hom.app ⊤ y = z := nestedChartLargerDeterminantPullbackIso_hom_top_unit K k D E l
  have hu' : u.inv.app ⊤ z = y :=
    (congrArg (u.inv.app ⊤) hu).symm.trans (congr($(u.hom_inv_id).val.app (op ⊤) y))
  have hn := schemeModulePullbackSectionHom_naturality (b) u.inv ⊤ z
  have hq := schemeModulePullbackComp_inv_app_unit (b) (β) (L) ⊤ x
  let t := schemeModulePullbackSectionHom (b ≫ β) (L) ⊤ x
  change q.inv.app ⊤ t = schemeModulePullbackSectionHom (b)
    ((Scheme.Modules.pullback (β)).obj (L)) ⊤ y at hq
  have hn' : ((Scheme.Modules.pullback (b)).map u.inv).app ⊤
      (schemeModulePullbackSectionHom (b) (tilde (H)) ⊤ z) =
      schemeModulePullbackSectionHom (b) ((Scheme.Modules.pullback (β)).obj (L)) ⊤
        (u.inv.app ⊤ z) := hn
  change q.hom.app ⊤ (((Scheme.Modules.pullback (b)).map u.inv).app ⊤
    (schemeModulePullbackSectionHom (b) (tilde (H)) ⊤ z)) = t
  exact (congrArg (q.hom.app ⊤) (hn'.trans
    ((congrArg (schemeModulePullbackSectionHom (b) ((Scheme.Modules.pullback (β)).obj (L)) ⊤)
      hu').trans hq.symm))).trans (congr($(q.inv_hom_id).val.app (op ⊤) t))

end QtSelection.Geometry.MonomialChart.Atlas
