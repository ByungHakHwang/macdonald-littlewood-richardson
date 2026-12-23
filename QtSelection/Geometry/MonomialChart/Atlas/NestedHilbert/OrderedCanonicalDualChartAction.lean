import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualChartScalarRestriction
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualChartCoordinates
import QtSelection.Geometry.Canonical.SchemeModuleDualTensorOpenChartCoordinates

/-!
# Ordered coefficient actions in Ferrers chart coordinates
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Cohomology Character QuadraticChart Representable
open scoped TensorProduct

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

set_option hygiene false
local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "b" => Spec.algebraMap R A
local notation "O[" V "]" => SheafOfModules.unit (V).ringCatSheaf
local notation "q₀" => orderedNestedTensorChartBasePoint K k D E
local notation "qA" => (q₀) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1)
local notation "Q₂" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1) (qA)
local notation "H" => ModuleCat.of R (Module.Dual R (⋀[R]^((k + 1) + 1) (MvPolynomial PlaneVar R ⧸ (Q₂).ideal)))
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

private theorem chartScalarTransport {C₀ : Type*} [Category C₀] {U₀ V₀ : C₀}
    {x : U₀ ⟶ U₀} {y : V₀ ⟶ V₀} {f f' : U₀ ⟶ V₀}
    (h : f = f') (e : x ≫ f = f ≫ y) : x ≫ f' = f' ≫ y := h ▸ e

section Restriction

variable {X₀ Y₀ : Scheme.{u}} (i₀ : Y₀ ⟶ X₀) [IsOpenImmersion i₀]
  {m w : X₀.Modules} {m' w' : Y₀.Modules}
  (eM : m.restrict i₀ ≅ m') (eW : w.restrict i₀ ≅ w')

/-- Reading the factors of a twisted dual on an open chart carries
precomposition to the chart precomposition when the source map commutes. -/
theorem schemeModuleDualTensorOpenChartIso_precomp_of_intertwine
    (p : m ⟶ m) (q : m' ⟶ m')
    (h : (Scheme.Modules.restrictFunctor i₀).map p ≫ eM.hom = eM.hom ≫ q) :
    (Scheme.Modules.restrictFunctor i₀).map (schemeModuleTwistedDualPrecomp w p) ≫
        (schemeModuleDualTensorOpenChartIso i₀ eM eW).hom =
      (schemeModuleDualTensorOpenChartIso i₀ eM eW).hom ≫ schemeModuleTwistedDualPrecomp w' q := by
  let e := schemeModuleTwistedDualRestrictionIso i₀ m w
  let t := schemeModuleTensorCongrIso ((schemeModuleInternalHomFunctor (O[Y₀])).mapIso eM.symm.op) eW
  have h₀ := schemeModuleTwistedDualRestrictionIso_precomp i₀ m w p
  have h₁ := schemeModuleTwistedDualCongrIso_precomp (w.restrict i₀) eM eW
    ((Scheme.Modules.restrictFunctor i₀).map p) q h
  have he : (schemeModuleDualTensorOpenChartIso i₀ eM eW).hom = e.hom ≫ t.hom := by
    dsimp only [schemeModuleDualTensorOpenChartIso, e, t, schemeModuleTwistedDualRestrictionIso, Iso.trans_hom]
    simp only [Category.assoc]
    rfl
  exact chartScalarTransport he.symm (Canonical.scalarComparison_comp h₀ h₁)

end Restriction

private theorem conjugateScalar_mapIso {C₀ D₀ : Type*} [Category C₀] [Category D₀] {Q₀ : D₀ ⥤ C₀}
    {U₀ : C₀} {V₀ V₁ : D₀} {t : U₀ ≅ Q₀.obj V₀} {f : V₀ ≅ V₁} {e : U₀ ≅ Q₀.obj V₁}
    {x : Q₀.obj V₀ ⟶ Q₀.obj V₀} {y : Q₀.obj V₁ ⟶ Q₀.obj V₁}
    (he : e = t ≪≫ Q₀.mapIso f) (h : x ≫ Q₀.map f.hom = Q₀.map f.hom ≫ y) :
    (t.hom ≫ x ≫ t.inv) ≫ e.hom = e.hom ≫ y :=
  Canonical.scalarComparison_comp_mapIso he (by simp only [Category.assoc, Iso.inv_hom_id,
    Category.comp_id]) h

/-- The target coordinates carry chart coefficient multiplication to
multiplication on the finite direct image of the native determinant. -/
theorem orderedCanonicalDualTargetChartCoordinates_scalar (r : A) :
    orderedNestedCanonicalDualChartTargetScalar K k D E r ≫
        (orderedCanonicalDualTargetChartCoordinates K k D E).hom =
      (orderedCanonicalDualTargetChartCoordinates K k D E).hom ≫
        affinePushforwardScalar R A ((Scheme.Modules.pullback (b)).obj (tilde (H))) r :=
  conjugateScalar_mapIso (orderedCanonicalDualTargetChartCoordinates_def K k D E)
    (affinePushforwardScalar_naturality R A
      (orderedNestedLargerDeterminantChartPullbackIso K k D E).hom r)

end QtSelection.Geometry.MonomialChart.Atlas
