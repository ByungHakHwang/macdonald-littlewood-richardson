import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualOverlapTargetCoordinates

/-!
# The first determinant sections with the restricted ordered coefficient action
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
local notation "d" => familyDeterminantDualCoefficientEquiv (Q₀) (Q) (hQ)
local notation "τ" => nestedChartOverlapSectionIso K (n := k + 1) hn D D' E E'
local notation "hV" => nestedChartOverlap_opensRange K D E D' E' hn hm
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

private def orderedCanonicalDualOverlapRestrictedTargetRawIso (W : ModuleCat.{u} T)
    (δ : T ⊗[R] (H₀) ≃ₗ[T] W) :
    (G).val.obj (op (V)) ≅ (ModuleCat.restrictScalars (σ).hom.hom).obj (L[W]) :=
  affineModuleGlobalSectionsCoordinateIsoOnEqualOpen («X» := (N)) («T» := (T))
    (q) (G) (L[W]) (orderedNestedOverlapFirstDeterminantSectionIso K k D E D' E' W δ) (V) (hV)

private def orderedCanonicalDualOverlapRestrictedTargetIsoOfModule (W : ModuleCat.{u} T)
    (δ : T ⊗[R] (H₀) ≃ₗ[T] W) :
    (G).val.obj (op (V)) ≅ (ModuleCat.restrictScalars (τ).hom.hom).obj (L[W]) :=
  orderedCanonicalDualOverlapRestrictedTargetRawIso K k D E D' E' W δ ≪≫
    (ModuleCat.restrictScalarsCongr
      (orderedCanonicalDualOverlapTargetScalar_eq K k D E D' E')).app (L[W])

private theorem orderedCanonicalDualOverlapRestrictedTargetIsoOfModule_hom (W : ModuleCat.{u} T)
    (δ : T ⊗[R] (H₀) ≃ₗ[T] W) (x : Γ(G, V)) :
    (orderedCanonicalDualOverlapRestrictedTargetIsoOfModule K k D E D' E' W δ).hom x =
      (orderedNestedOverlapFirstDeterminantSectionIso K k D E D' E' W δ).hom
        (orderedNestedOverlapFirstDeterminantSection K k D E D' E' x) := by
  change (orderedCanonicalDualOverlapRestrictedTargetRawIso K k D E D' E' W δ).hom x = _
  exact affineModuleGlobalSectionsCoordinateIsoOnEqualOpen_hom_apply («X» := (N)) («T» := (T))
    (q) (G) (L[W]) (orderedNestedOverlapFirstDeterminantSectionIso K k D E D' E' W δ) (V) (hV) x

/-- First determinant coordinates with the ordered coefficient action
restricted to the actual overlap's section ring. -/
def orderedCanonicalDualOverlapTargetRestrictedSectionIso :
    (G).val.obj (op (V)) ≅ (ModuleCat.restrictScalars (τ).hom.hom).obj (L[Dₜ]) :=
  orderedCanonicalDualOverlapRestrictedTargetIsoOfModule K k D E D' E' (Dₜ) (d)

/-- Read the same first affine section in the restricted ordered coefficient module. -/
theorem orderedCanonicalDualOverlapTargetRestrictedSectionIso_hom_native (x : Γ(G, V)) :
    (orderedCanonicalDualOverlapTargetRestrictedSectionIso K k D E D' E').hom x =
      (orderedNestedOverlapFirstDeterminantSectionIso K k D E D' E' (Dₜ) (d)).hom
        (orderedNestedOverlapFirstDeterminantSection K k D E D' E' x) :=
  orderedCanonicalDualOverlapRestrictedTargetIsoOfModule_hom K k D E D' E' (Dₜ) (d) x

/-- The identification with restricted ordered scalars preserves tensor values. -/
theorem orderedCanonicalDualOverlapTargetRestrictedSectionIso_hom_apply (x : Γ(G, V)) :
    @Eq ((B) ⊗[T] (Dₜ))
      ((orderedCanonicalDualOverlapTargetRestrictedSectionIso K k D E D' E').hom x)
      ((orderedCanonicalDualOverlapTargetSectionIso K k D E D' E').hom x) := by
  let y : (B) ⊗[T] (Dₜ) :=
    (orderedNestedOverlapFirstDeterminantSectionIso K k D E D' E' (Dₜ) (d)).hom
      (orderedNestedOverlapFirstDeterminantSection K k D E D' E' x)
  have ha : @Eq ((B) ⊗[T] (Dₜ))
      ((orderedCanonicalDualOverlapTargetRestrictedSectionIso K k D E D' E').hom x) y :=
    orderedCanonicalDualOverlapTargetRestrictedSectionIso_hom_native K k D E D' E' x
  have hb : @Eq ((B) ⊗[T] (Dₜ))
      ((orderedCanonicalDualOverlapTargetSectionIso K k D E D' E').hom x) y :=
    orderedCanonicalDualOverlapTargetSectionIso_hom_native K k D E D' E' x
  exact ha.trans hb.symm

end QtSelection.Geometry.MonomialChart.Atlas
