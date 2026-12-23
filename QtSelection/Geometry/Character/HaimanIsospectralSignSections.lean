import QtSelection.Geometry.Canonical.SchemeModuleSignEigensheafQuasicoherent
import QtSelection.Geometry.Character.GraphClosureGlobalSignChartQuotient
import QtSelection.Geometry.Character.GraphClosureGlobalSignSectionEquiv
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.ChartRelabelCompatibility

/-!
# The sign eigensheaf of the isospectral structure direct image

The label permutations act on functions of the actual isospectral scheme. On
each Ferrers open this action is the coordinate relabelling of the reduced
ordered algebra.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules

namespace QtSelection.Geometry.Character

open Canonical MonomialChart.Atlas MonomialChart.Representable

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [Field K] [Algebra ℚ K] {n : ℕ} (hn : 0 < n)

local notation "X" => ferrersScheme K hn
local notation "Y" => isospectralHilbertScheme K hn
local notation "p" => isospectralToHilbert K hn

/-- The direct image of the structure sheaf of the actual isospectral scheme. -/
abbrev isospectralStructureDirectImage : (X).Modules :=
  (Scheme.Modules.pushforward (p)).obj (SheafOfModules.unit (Y).ringCatSheaf)

local notation "P" => isospectralStructureDirectImage K hn

private theorem isospectralRelabel_hom_one :
    (isospectralRelabelIso K hn (1 : Equiv.Perm (OrderedLabel.{u} n))).hom = 𝟙 (Y) := by
  apply isospectral_hom_ext K hn
  · simp
  · simp

private theorem isospectralRelabel_hom_mul (σ τ : Equiv.Perm (OrderedLabel.{u} n)) :
    (isospectralRelabelIso K hn (σ * τ)).hom =
      (isospectralRelabelIso K hn σ).hom ≫ (isospectralRelabelIso K hn τ).hom := by
  apply isospectral_hom_ext K hn
  · simp [Category.assoc]
  · simp [Category.assoc, orderedPointRelabel_mul]

private theorem structurePushforwardMapOver_id_for_isospectral :
    structurePushforwardMapOver (𝟙 (Y)) (Category.id_comp (p)) = 𝟙 (P) := by
  ext W : 1
  apply ConcreteCategory.hom_ext
  intro x
  change (structurePushforwardMapOver (𝟙 (Y)) (Category.id_comp (p))).app W x =
    Scheme.Modules.Hom.app (𝟙 (P)) W x
  rw [structurePushforwardMapOver_app, Scheme.Modules.Hom.id_app]
  simp [Scheme.Hom.appLE]
  let z : Γ(Y, (p) ⁻¹ᵁ W) := x
  exact congrArg (fun f : Γ(Y, (p) ⁻¹ᵁ W) ⟶ Γ(Y, (p) ⁻¹ᵁ W) ↦ f z)
    ((Y).presheaf.map_id (op ((p) ⁻¹ᵁ W)))

/-- Permutations act on the actual ordered structure algebra by pullback of functions. -/
def isospectralStructureDirectImageAction : Equiv.Perm (OrderedLabel.{u} n) →* End (P) where
  toFun σ := End.of (structurePushforwardMapOver (isospectralRelabelIso K hn σ).hom
    (isospectralRelabelIso_hom_toHilbert K hn σ))
  map_one' := by
    apply End.homEquiv.injective
    change structurePushforwardMapOver (isospectralRelabelIso K hn 1).hom
      (isospectralRelabelIso_hom_toHilbert K hn 1) = 𝟙 (P)
    simpa only [isospectralRelabel_hom_one K hn] using structurePushforwardMapOver_id_for_isospectral K hn
  map_mul' σ τ := by
    apply End.homEquiv.injective
    change structurePushforwardMapOver (isospectralRelabelIso K hn (σ * τ)).hom
      (isospectralRelabelIso_hom_toHilbert K hn (σ * τ)) =
      structurePushforwardMapOver (isospectralRelabelIso K hn τ).hom
        (isospectralRelabelIso_hom_toHilbert K hn τ) ≫
      structurePushforwardMapOver (isospectralRelabelIso K hn σ).hom
        (isospectralRelabelIso_hom_toHilbert K hn σ)
    rw [← structurePushforwardMapOver_comp]
    congr 1
    exact isospectralRelabel_hom_mul K hn σ τ

/-- The actual sign eigensheaf of the isospectral structure direct image. -/
abbrev isospectralStructureSignSheaf : (X).Modules :=
  schemeModuleSignEigensheaf (isospectralStructureDirectImageAction K hn)
    (fun σ ↦ (Equiv.Perm.sign σ : ℤ))

theorem isospectralStructureSignSheaf_isQuasicoherent :
    (isospectralStructureSignSheaf K hn).IsQuasicoherent := by
  let := Cohomology.structureUnit_isQuasicoherent (Y)
  let : (P).IsQuasicoherent :=
    isQuasicoherent_affinePushforward (p) (SheafOfModules.unit (Y).ringCatSheaf)
  exact schemeModuleSignEigensheaf_isQuasicoherent _ _

variable (D : FerrersIndex.{u} n)

local notation "R" => CoordinateRing K (ferrersWords D)
local notation "A" => reducedOrderedChartRing K D
local notation "j" => ferrersChartInclusion K hn D
local notation "i" => isospectralChartInclusion K hn D
local notation "U" => (j).opensRange

omit [Algebra ℚ K] in
private theorem isospectralChartRelabel_comp_toChart (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    Spec.map (CommRingCat.ofHom (reducedOrderedChartRelabel K D σ).toRingHom) ≫
      reducedOrderedChartToChart K D = reducedOrderedChartToChart K D := by
  rw [reducedOrderedChartToChart_eq]
  exact spec_algHom_comp_algebraMap (reducedOrderedChartRelabel K D σ)

/-- The relabelling on a reduced affine chart is the restriction of the global action. -/
theorem isospectralChartInclusion_relabel (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    Spec.map (CommRingCat.ofHom (reducedOrderedChartRelabel K D σ).toRingHom) ≫ (i) =
      (i) ≫ (isospectralRelabelIso K hn σ).hom := by
  apply isospectral_hom_ext K hn
  · rw [Category.assoc, Category.assoc, isospectralRelabelIso_hom_toHilbert,
      (isospectralChartInclusion_isPullback K hn D).w, ← Category.assoc,
      isospectralChartRelabel_comp_toChart]
  · calc
      _ = ((i) ≫ isospectralToOrderedPoints K hn) ≫ orderedPointRelabel K σ :=
        isospectralChartInclusion_relabel_toOrderedPoints K D hn σ
      _ = (i) ≫ (isospectralToOrderedPoints K hn ≫ orderedPointRelabel K σ) :=
        Category.assoc _ _ _
      _ = (i) ≫ ((isospectralRelabelIso K hn σ).hom ≫ isospectralToOrderedPoints K hn) :=
        congrArg ((i) ≫ ·) (isospectralRelabelIso_hom_toOrderedPoints K hn σ).symm
      _ = _ := (Category.assoc _ _ _).symm

/-- The native affine Ferrers coordinate identification for the base scalars. -/
abbrev isospectralSignChartScalarEquiv : Γ(X, U) ≃+* R :=
  graphAmbientCoefficientEquiv (j)

local notation "eR" => isospectralSignChartScalarEquiv K hn D

local instance : RingHomInvPair (eR).toRingHom (eR).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (eR)

local instance : RingHomInvPair (eR).symm.toRingHom (eR).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (eR)

private theorem isospectralChartPullback_spec :
    IsPullback (Spec.algebraMap R A) (i) (j) (p) := by
  change IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R A))) (i) (j) (p)
  rw [← reducedOrderedChartToChart_eq]
  exact (isospectralChartInclusion_isPullback K hn D).flip

local notation "H" => isospectralChartPullback_spec K hn D

/-- The actual ordered chart sections, semilinearly identified with the reduced algebra. -/
def isospectralStructureChartSectionsEquiv : Γ(P, U) ≃ₛₗ[(eR).toRingHom] A :=
  graphChartSectionsSemilinearEquiv (j) H

theorem isospectralStructureDirectImageAction_app_chart (σ : Equiv.Perm (OrderedLabel.{u} n)) (x : Γ(P, U)) :
    isospectralStructureChartSectionsEquiv K hn D
      ((isospectralStructureDirectImageAction K hn σ).asHom.app U x) =
    reducedOrderedChartRelabel K D σ (isospectralStructureChartSectionsEquiv K hn D x) :=
  graphChartSections_mapOver H H (isospectralRelabelIso K hn σ).hom
    (isospectralRelabelIso_hom_toHilbert K hn σ) (reducedOrderedChartRelabel K D σ).toRingHom
    (isospectralChartInclusion_relabel K hn D σ) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) x

/-- The chart section comparison identifies the native eigensheaf with the
ordinary alternating submodule of the reduced ordered algebra. -/
def isospectralSignChartSectionsEquiv :
    Γ(isospectralStructureSignSheaf K hn, U) ≃ₛₗ[(eR).toRingHom]
      SignIdeal.commonCharacterEigenspace
        (fun σ : Equiv.Perm (OrderedLabel.{u} n) ↦ (reducedOrderedChartRelabel K D σ).toLinearMap)
        (fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : R)) :=
  graphSignSectionsEquivOfSemilinear U (isospectralStructureDirectImageAction K hn)
    (fun σ ↦ (Equiv.Perm.sign σ : ℤ)) (eR) (isospectralStructureChartSectionsEquiv K hn D)
    (fun σ ↦ (reducedOrderedChartRelabel K D σ).toLinearMap)
    (isospectralStructureDirectImageAction_app_chart K hn D)

end QtSelection.Geometry.Character
