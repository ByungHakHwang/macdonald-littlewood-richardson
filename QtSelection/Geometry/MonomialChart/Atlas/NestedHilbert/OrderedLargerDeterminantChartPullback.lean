import QtSelection.Geometry.Canonical.SchemeModulePullbackOpenSquareComposite
import QtSelection.Geometry.Canonical.SchemeModulePullbackSectionEvaluation
import QtSelection.Geometry.Canonical.SchemeModuleSectionIdentities
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualGlobalDeterminant
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedLargerDeterminantCompositeUnit
import QtSelection.Geometry.MonomialChart.Atlas.TautologicalDeterminantPolynomialEvaluation

/-!
# Native generators of the larger determinant on the actual ordered chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily Canonical Character QuadraticChart Representable

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "C" => CoordinateRing K (ferrersWords E)
local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "X" => hilbertScheme K ((k + 1) + 1)
local notation "Z" => orderedNestedFirstScheme K k
local notation "Y" => Spec (CommRingCat.of A)
local notation "p" => orderedNestedTensorChartBasePoint K k D E
local notation "F₀" => largerFerrersUniversalFamily K k E
local notation "F" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1)
  ((p) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1))
local notation "β" => Spec.map (CommRingCat.ofHom (nestedChartLargerCoeffHom K k D E).toRingHom)
local notation "b" => Spec.algebraMap R A
local notation "i" => ferrersChartInclusion K hm E
local notation "c" => orderedNestedTensorChartInclusion K k D E
local notation "g" => orderedNestedFirstToLarge K k ≫ isospectralToHilbert K hm
local notation "τ" => b ≫ β
local notation "L" => hilbertTautologicalDeterminantDualSheaf K ((k + 1) + 1)
local notation "L₀" => largerFerrersDeterminantDualSheaf K k E
local notation "V₀" => ⋀[C]^((k + 1) + 1) (MvPolynomial PlaneVar C ⧸ (F₀).ideal)
local notation "V" => ⋀[R]^((k + 1) + 1) (MvPolynomial PlaneVar R ⧸ (F).ideal)
local notation "H₀" => ModuleCat.of C (Module.Dual C (V₀))
local notation "H" => ModuleCat.of R (Module.Dual R (V))
local notation "I" => (Scheme.Hom.opensFunctor («X» := Spec (CommRingCat.of C)) i).obj ⊤
local notation "J" => c ''ᵁ (⊤ : (Y).Opens)
local notation "h" => (nestedChartSecondFamily_eq_baseChange K k D E).symm
local notation "d" => containmentSmallerChartCoefficientDualEquiv (F) (F₀) (h)
local notation "e₀" => largerFerrersGlobalDeterminantRestrictIso K k E
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  [IsAlgClosed K] [Flat (isospectralToHilbert K (Nat.succ_pos k))]

local instance orderedLargerDeterminantChartPullbackAlgebra : Algebra C R :=
  (nestedChartLargerCoeffHom K k D E).toRingHom.toAlgebra

private theorem orderedLargerDeterminantChart_comm : c ≫ g = (τ) ≫ i := by
  rw [Category.assoc]
  exact orderedNestedTensorChartInclusion_comp_largeHilbert K k D E

/-- The ordered chart lies above the larger Ferrers open. -/
theorem orderedLargerDeterminantChart_image_le : (J) ≤ (g) ⁻¹ᵁ (I) := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨(τ) z, trivial,
    congrArg (fun a : Y ⟶ X ↦ a z) (orderedLargerDeterminantChart_comm K k D E).symm⟩

/-- The coordinates of the larger determinant on the ordered tensor chart, compared with the
pullback along the whole composite. -/
def orderedNestedLargerDeterminantCompositeIso :
    (Scheme.Modules.pullback (b)).obj (tilde (H)) ≅ (Scheme.Modules.pullback (τ)).obj (L₀) :=
  (Scheme.Modules.pullback (b)).mapIso (nestedChartLargerDeterminantPullbackIso K k D E).symm ≪≫
    (Scheme.Modules.pullbackComp (b) (β)).app (L₀)

omit [Algebra ℚ K] [IsAlgClosed K] [Flat (isospectralToHilbert K (Nat.succ_pos k))] in
theorem orderedNestedLargerDeterminantCompositeIso_hom_top_unit (l : H₀) :
    (orderedNestedLargerDeterminantCompositeIso K k D E).hom.app ⊤
      (schemeModulePullbackSectionHom (b) (tilde (H)) ⊤
        (tilde.toOpen («R» := CommRingCat.of R) (H) ⊤ ((d) ((1 : R) ⊗ₜ[C] l)))) =
    schemeModulePullbackSectionHom (τ) (L₀) ⊤ (tilde.toOpen («R» := CommRingCat.of C) (H₀) ⊤ l) :=
  orderedNestedLargerDeterminantComposite_hom_top_unit K k D E l

/-- The pullback of the global determinant on the actual ordered chart
has precisely the native larger-family determinant coordinates. -/
def orderedNestedLargerDeterminantChartPullbackIso :
    ((Scheme.Modules.pullback (g)).obj (L)).restrict (c) ≅
      (Scheme.Modules.pullback (b)).obj (tilde (H)) :=
  schemeModulePullbackOpenSquareCompositeIso (g) (τ) (i) (c)
      (orderedLargerDeterminantChart_comm K k D E) (L) ≪≫
    (Scheme.Modules.pullback (τ)).mapIso (e₀) ≪≫
    (orderedNestedLargerDeterminantCompositeIso K k D E).symm

/-- The associated generator on the larger Ferrers open, interpreted as
an actual section of the global tautological determinant. -/
def orderedNestedLargerDeterminantGlobalSection (l : H₀) : Γ((L), (I)) :=
  (e₀).inv.app ⊤ (tilde.toOpen («R» := CommRingCat.of C) (H₀) ⊤ l)

/-- The actual ordered chart coordinates carry the pullback of a larger
Ferrers determinant section to the native coefficient extension. -/
theorem orderedNestedLargerDeterminantChartPullbackIso_hom_top_unit (l : H₀) :
    (orderedNestedLargerDeterminantChartPullbackIso K k D E).hom.app ⊤
      (schemeModulePullbackSectionOnLE (g) (L) (orderedLargerDeterminantChart_image_le K k D E)
        (orderedNestedLargerDeterminantGlobalSection K k E l)) =
    schemeModulePullbackSectionHom (b) (tilde (H)) ⊤
      (tilde.toOpen («R» := CommRingCat.of R) (H) ⊤ ((d) ((1 : R) ⊗ₜ[C] l))) := by
  have ha := schemeModulePullbackOpenSquareCompositeIso_hom_top_unit (g) (τ) (i) (c)
    (orderedLargerDeterminantChart_comm K k D E) (L) (orderedLargerDeterminantChart_image_le K k D E)
    (orderedNestedLargerDeterminantGlobalSection K k E l)
  have hx : orderedNestedLargerDeterminantGlobalSection K k E l =
      (e₀).inv.app ⊤ (tilde.toOpen («R» := CommRingCat.of C) (H₀) ⊤ l) := rfl
  have hc := orderedNestedLargerDeterminantCompositeIso_hom_top_unit K k D E l
  have hs : orderedNestedLargerDeterminantChartPullbackIso K k D E =
      schemeModulePullbackOpenSquareCompositeIso (g) (τ) (i) (c)
          (orderedLargerDeterminantChart_comm K k D E) (L) ≪≫
        (Scheme.Modules.pullback (τ)).mapIso (e₀) ≪≫
        (orderedNestedLargerDeterminantCompositeIso K k D E).symm := rfl
  have hy := (congrArg ((e₀).hom.app ⊤) hx).trans (schemeModuleIso_hom_app_inv_app (e₀) ⊤ _)
  have he := schemeModulePullbackSectionHom_naturality (τ) (e₀).hom ⊤
    (orderedNestedLargerDeterminantGlobalSection K k E l)
  exact schemeModuleIso_app_of_eq_trans_mapIso (Scheme.Modules.pullback (τ)) hs ⊤ ha
    (he.trans ((congrArg (schemeModulePullbackSectionHom (τ) (L₀) ⊤) hy).trans hc.symm))

omit [Algebra ℚ K] [IsAlgClosed K] [Flat (isospectralToHilbert K hn)] in
/-- A polynomial wedge tests the pulled-back determinant before any choice
of Ferrers coordinates. -/
def orderedNestedLargerDeterminantPolynomialPullback
    (v : Fin ((k + 1) + 1) → Plane («R» := K)) :
    (Scheme.Modules.pullback (g)).obj (L) ⟶ SheafOfModules.unit (Z).ringCatSheaf :=
  (Scheme.Modules.pullback (g)).map (hilbertTautologicalDeterminantPolynomialEvaluation K
    (hilbertToBase K ((k + 1) + 1)) (𝟙 (X)) v) ≫ (schemeModulePullbackUnitIso (g)).hom

/-- Intrinsic evaluation of a pulled-back determinant generator agrees
with the evaluation in the larger chart and the actual map on sections. -/
theorem orderedNestedLargerDeterminantPolynomialPullback_app_generator
    (v : Fin ((k + 1) + 1) → Plane («R» := K)) (l : H₀) :
    (orderedNestedLargerDeterminantPolynomialPullback K k v).app (J)
      (schemeModulePullbackSectionOnLE (g) (L) (orderedLargerDeterminantChart_image_le K k D E)
        (orderedNestedLargerDeterminantGlobalSection K k E l)) =
    (g).appLE (I) (J) (orderedLargerDeterminantChart_image_le K k D E)
      (((i).appIso ⊤).inv
        (tilde.toOpen («R» := CommRingCat.of C) (ModuleCat.of C C) ⊤
          (l (exteriorPower.ιMulti C ((k + 1) + 1) (fun j ↦ Ideal.Quotient.mk (F₀).ideal
            (MvPolynomial.map (algebraMap K C) (v j))))))) := by
  let ev := hilbertTautologicalDeterminantPolynomialEvaluation K (hilbertToBase K ((k + 1) + 1)) (𝟙 (X)) v
  let x := orderedNestedLargerDeterminantGlobalSection K k E l
  let hJ := orderedLargerDeterminantChart_image_le K k D E
  exact (schemeModulePullbackStructureMap_app_sectionOnLE (g) ev hJ x).trans
    (congrArg ((g).appLE (I) (J) hJ)
      (hilbertTautologicalDeterminantPolynomialEvaluation_app_inv_toOpen_ofFamily K
        (hilbertToBase K ((k + 1) + 1)) (𝟙 (X)) (i) (largerFerrersChart_over_base K k E)
        (F₀) (largerFerrersUniversalFamily_classified K k E) ⊤ v l))

end QtSelection.Geometry.MonomialChart.Atlas
