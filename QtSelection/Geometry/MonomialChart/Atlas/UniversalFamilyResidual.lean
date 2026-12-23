import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyAffineContainment
import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyAffineModule
import QtSelection.Geometry.AffineFamily.ResidualPoint
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# The residual module of an inclusion of universal finite families
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (Plane)

universe u

variable (S : Type u) [CommRing S] {X : Scheme.{u}}
  (a : X ⟶ Spec (CommRingCat.of S)) {l m : ℕ}

/-- A universal family's tautological module is the direct image of its structure sheaf. -/
def hilbertTautologicalModule {d : ℕ} (f : X ⟶ hilbertScheme S d) : X.Modules :=
  (Scheme.Modules.pushforward (hilbertUniversalFamilyToBase S a f)).obj
    (SheafOfModules.unit (hilbertUniversalFamilyScheme S a f).ringCatSheaf)

variable (f : X ⟶ hilbertScheme S l) (g : X ⟶ hilbertScheme S m)
  (hfg : hilbertUniversalFamilyIdeal S a g ≤ hilbertUniversalFamilyIdeal S a f)

local notation "πf" => hilbertUniversalFamilyToBase S a f
local notation "πg" => hilbertUniversalFamilyToBase S a g
local notation "Mf" => hilbertTautologicalModule S a f
local notation "Mg" => hilbertTautologicalModule S a g

/-- An inclusion of the embedded universal families gives the quotient of tautological modules. -/
def hilbertTautologicalModuleRestriction : Mg ⟶ Mf := by
  let j := Scheme.IdealSheafData.inclusion hfg
  let O := SheafOfModules.unit (hilbertUniversalFamilyScheme S a f).ringCatSheaf
  have hj : j ≫ (πg) = πf := Scheme.IdealSheafData.inclusion_subschemeι_assoc hfg _
  exact (Scheme.Modules.pushforward (πg)).map (SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom) ≫
    (Scheme.Modules.pushforwardComp j (πg)).hom.app O ≫
    (Scheme.Modules.pushforwardCongr hj).hom.app O

/-- The kernel of the tautological quotient for two nested embedded families. -/
def hilbertUniversalResidualModule : X.Modules :=
  kernel (hilbertTautologicalModuleRestriction S a f g hfg)

set_option quotPrecheck false
set_option hygiene false
local notation "F" => familyOfAffineHilbertPoint S l (j ≫ f)
local notation "G" => familyOfAffineHilbertPoint S m (j ≫ g)
local notation "U" => Scheme.Hom.opensRange j
set_option hygiene true

variable {R : Type u} [CommRing R] [Algebra S R] (j : Spec (CommRingCat.of R) ⟶ X)
  [IsOpenImmersion j] (h : j ≫ a = Spec.algebraMap S R)

private abbrev sectionScalars : RingCat := X.ringCatSheaf.obj.obj (op j.opensRange)
private abbrev chartLinear : ModuleCat R ⥤ ModuleCat (sectionScalars j) :=
  ModuleCat.restrictScalars (affineSpecOpenCoordinateIso j).hom.hom

private abbrev evaluateChart : SheafOfModules.{u} X.ringCatSheaf ⥤ ModuleCat (sectionScalars j) :=
  SheafOfModules.evaluation X.ringCatSheaf (op j.opensRange)

private instance evaluateChart_preservesZero : (evaluateChart j).PreservesZeroMorphisms :=
  ⟨fun _ _ ↦ rfl⟩

private def chartQuotient (hI : (G).ideal ≤ (F).ideal) :
    (chartLinear j).obj (ModuleCat.of R (Plane (R := R) ⧸ (G).ideal)) ⟶
      (chartLinear j).obj (ModuleCat.of R (Plane (R := R) ⧸ (F).ideal)) :=
  (chartLinear j).map (ModuleCat.ofHom (AffineFamily.containmentQuotient (F) (G) hI).toLinearMap)

set_option backward.isDefEq.respectTransparency false in
private theorem chartQuotient_square (hI : (G).ideal ≤ (F).ideal) :
    (evaluateChart j).map (hilbertTautologicalModuleRestriction S a f g hfg) ≫
        (hilbertUniversalFamilyAffineSectionModuleIso S a f j h).hom =
      (hilbertUniversalFamilyAffineSectionModuleIso S a g j h).hom ≫ chartQuotient S f g j hI :=
  ModuleCat.hom_ext (LinearMap.ext (fun z ↦
    hilbertUniversalFamilyAffineContainmentRestriction_apply S a f g hfg j h hI
      (show Γ(hilbertUniversalFamilyScheme S a g, (πg) ⁻¹ᵁ (U)) from z)))

set_option backward.isDefEq.respectTransparency false in
/-- The actual affine section module is the kernel between the classified
coordinate quotient algebras, with its natural action by the section ring. -/
def hilbertUniversalResidualModuleAffineIso (hI : (G).ideal ≤ (F).ideal) :
    (evaluateChart j).obj (hilbertUniversalResidualModule S a f g hfg) ≅
      (chartLinear j).obj (ModuleCat.of R (AffineFamily.containmentKernel (F) (G) hI)) :=
  let ev := evaluateChart j
  let q := hilbertTautologicalModuleRestriction S a f g hfg
  let qR := chartQuotient S f g j hI
  PreservesKernel.iso ev q ≪≫
    kernel.mapIso (ev.map q) qR
      (hilbertUniversalFamilyAffineSectionModuleIso S a g j h)
      (hilbertUniversalFamilyAffineSectionModuleIso S a f j h)
      (chartQuotient_square S a f g hfg j h hI) ≪≫
    ModuleCat.kernelIsoKer qR

set_option backward.isDefEq.respectTransparency false in
/-- The residual affine comparison evaluates the inclusion section in the
larger quotient and uses its vanishing in the smaller quotient. -/
theorem hilbertUniversalResidualModuleAffineIso_hom_val (hI : (G).ideal ≤ (F).ideal)
    (z : (evaluateChart j).obj (hilbertUniversalResidualModule S a f g hfg)) :
    ((hilbertUniversalResidualModuleAffineIso S a f g hfg j h hI).hom z).val =
      (hilbertUniversalFamilyAffineSectionIso S a j h g).hom
        ((kernel.ι (hilbertTautologicalModuleRestriction S a f g hfg)).app (U) z) := by
  let ev := evaluateChart j
  let q := hilbertTautologicalModuleRestriction S a f g hfg
  let qR := chartQuotient S f g j hI
  let eG := hilbertUniversalFamilyAffineSectionModuleIso S a g j h
  let E := hilbertUniversalResidualModuleAffineIso S a f g hfg j h hI
  let sub := ModuleCat.ofHom (X := ModuleCat.of (sectionScalars j) qR.hom.ker)
    (Y := (chartLinear j).obj (ModuleCat.of R (Plane (R := R) ⧸ (G).ideal))) qR.hom.ker.subtype
  have he : E.hom ≫ sub = ev.map (kernel.ι q) ≫ eG.hom := by
    dsimp only [E, hilbertUniversalResidualModuleAffineIso, Iso.trans_hom, sub]
    rw [Category.assoc, Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype, kernel.mapIso_hom,
        kernel.lift_ι, PreservesKernel.iso_hom, kernelComparison_comp_ι_assoc]
  exact congrArg (fun k : ev.obj (kernel q) ⟶ _ ↦ k z) he

end QtSelection.Geometry.MonomialChart.Atlas
