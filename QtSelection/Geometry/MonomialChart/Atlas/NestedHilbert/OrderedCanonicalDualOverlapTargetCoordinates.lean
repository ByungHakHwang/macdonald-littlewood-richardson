import QtSelection.Geometry.AffineFamily.FamilyDeterminantDualCoefficient
import QtSelection.Geometry.Canonical.ModuleCatTensorProductTower
import QtSelection.Geometry.MonomialChart.Atlas.AffineChartGlobalSectionCoordinates
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalActualCoefficient
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedLargerDeterminantOverlapFirst

/-!
# The actual determinant sections in common affine coordinates
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily Canonical Character Representable QuadraticChart

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500

set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "R" => nestedChartRing K D E
local notation "T" => nestedChartOverlapRing K D E D' E'
local notation "B" => orderedChartFiberRing K D T
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "j'" => nestedChartToGlobal K D' E' hn hm
local notation "V" => (j).opensRange ⊓ (j').opensRange
local notation "G" => orderedNestedLargerDeterminantDirectImage K k
local notation "f" => nestedChartOverlapFirstCoeffHom K D E D' E'
local notation "q" => Spec.algebraMap R T ≫ (j)
local notation "q₀" => orderedNestedTensorChartBasePoint K k D E
local notation "ι" => nestedHilbertInclusion K (k + 1) ((k + 1) + 1)
local notation "Q₀" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1) ((q₀) ≫ (ι))
local notation "qF" => Spec.map (CommRingCat.ofHom (f).toRingHom) ≫ (j)
local notation "Q" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1) ((qF) ≫ (ι))
local notation "hQ" => nestedChartRefinement_largeFamily K D E hn (f)
local notation "Dₜ" => ModuleCat.of T (Dual T (⋀[T]^((k + 1) + 1) (MvPolynomial PlaneVar T ⧸ (Q).ideal)))
local notation "H₀" => ModuleCat.of R (Dual R (⋀[R]^((k + 1) + 1) (MvPolynomial PlaneVar R ⧸ (Q₀).ideal)))
local notation "H[" W "]" => ModuleCat.of T ((B) ⊗[T] (W))
local notation "d" => familyDeterminantDualCoefficientEquiv (Q₀) (Q) (hQ)
local notation "τ" => nestedChartOverlapSectionIso K (n := k + 1) hn D D' E E'
local notation "hV" => nestedChartOverlap_opensRange K D E D' E' hn hm
local notation "F" => moduleSpecΓFunctor («R» := CommRingCat.of T)
local notation "M" => (G).restrict (q)
local notation "L[" W "]" => (ModuleCat.restrictScalars (algebraMap T B)).obj
  (ModuleCat.of B (B ⊗[T] (W)))
local notation "σ" => ((N).presheaf.mapIso (eqToIso (hV)).op ≪≫ affineSpecOpenCoordinateIso (q))
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  (D' : FerrersIndex.{u} (k + 1)) (E' : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

attribute [local instance] nestedChartOverlapAlgebra orderedNestedOverlapFirstSmallerAlgebra

attribute [local instance] orderedLargerDeterminantOverlapFirstBaseOpen

private def orderedCanonicalDualOverlapTargetTopIso (W : ModuleCat.{u} T)
    (δ : T ⊗[R] (H₀) ≃ₗ[T] W) : (F).obj (M) ≅ H[W] := by
  let e₀ : (F).obj (M) ≅ L[W] := orderedNestedOverlapFirstDeterminantSectionIso K k D E D' E' W δ
  let e₁ : L[W] ≅ H[W] := moduleCatTensorProductRestrictScalarsIso T (B) W
  exact e₀ ≪≫ e₁

omit [Algebra ℚ K] [IsAlgClosed K] [Flat (isospectralToHilbert K hn)] in
theorem orderedCanonicalDualOverlapTargetScalar_eq :
    @Eq (Γ(N, V) →+* T) (σ).hom.hom (τ).hom.hom := by
  unfold nestedChartOverlapSectionIso
  rfl

private def orderedCanonicalDualOverlapTargetRawIsoOfModule (W : ModuleCat.{u} T)
    (δ : T ⊗[R] (H₀) ≃ₗ[T] W) :
    (G).val.obj (op (V)) ≅ (ModuleCat.restrictScalars (σ).hom.hom).obj (H[W]) :=
  affineModuleGlobalSectionsCoordinateIsoOnEqualOpen («X» := (N)) («T» := (T))
    (q) (G) (H[W]) (orderedCanonicalDualOverlapTargetTopIso K k D E D' E' W δ) (V) (hV)

private def orderedCanonicalDualOverlapTargetSectionIsoOfModule (W : ModuleCat.{u} T)
    (δ : T ⊗[R] (H₀) ≃ₗ[T] W) :
    (G).val.obj (op (V)) ≅ (ModuleCat.restrictScalars (τ).hom.hom).obj (H[W]) :=
  orderedCanonicalDualOverlapTargetRawIsoOfModule K k D E D' E' W δ ≪≫
    (ModuleCat.restrictScalarsCongr
      (orderedCanonicalDualOverlapTargetScalar_eq K k D E D' E')).app (H[W])

private theorem orderedCanonicalDualOverlapTargetSectionIsoOfModule_hom (W : ModuleCat.{u} T)
    (δ : T ⊗[R] (H₀) ≃ₗ[T] W) (x : Γ(G, V)) :
    (orderedCanonicalDualOverlapTargetSectionIsoOfModule K k D E D' E' W δ).hom x =
      (orderedNestedOverlapFirstDeterminantSectionIso K k D E D' E' W δ).hom
        (orderedNestedOverlapFirstDeterminantSection K k D E D' E' x) := by
  let c₀ := orderedCanonicalDualOverlapTargetTopIso K k D E D' E' W δ
  let y : (F).obj (M) := orderedNestedOverlapFirstDeterminantSection K k D E D' E' x
  have h : (orderedCanonicalDualOverlapTargetRawIsoOfModule K k D E D' E' W δ).hom x = c₀.hom y :=
    affineModuleGlobalSectionsCoordinateIsoOnEqualOpen_hom_apply («X» := (N)) («T» := (T))
      (q) (G) (H[W]) c₀ (V) (hV) x
  change (orderedCanonicalDualOverlapTargetRawIsoOfModule K k D E D' E' W δ).hom x = _
  exact h.trans (show c₀.hom y = (orderedNestedOverlapFirstDeterminantSectionIso K k D E D' E' W δ).hom y from rfl)

/-- The actual determinant direct image sections on a common open, with
native determinant coordinates and their original ambient scalar action. -/
def orderedCanonicalDualOverlapTargetSectionIso :
    (G).val.obj (op (V)) ≅ (ModuleCat.restrictScalars (τ).hom.hom).obj (H[Dₜ]) :=
  orderedCanonicalDualOverlapTargetSectionIsoOfModule K k D E D' E' (Dₜ) (d)

/-- Its underlying map is the first affine determinant section comparison. -/
theorem orderedCanonicalDualOverlapTargetSectionIso_hom_native (x : Γ(G, V)) :
    (orderedCanonicalDualOverlapTargetSectionIso K k D E D' E').hom x =
      (orderedNestedOverlapFirstDeterminantSectionIso K k D E D' E' (Dₜ) (d)).hom
        (orderedNestedOverlapFirstDeterminantSection K k D E D' E' x) :=
  orderedCanonicalDualOverlapTargetSectionIsoOfModule_hom K k D E D' E' (Dₜ) (d) x

end QtSelection.Geometry.MonomialChart.Atlas
