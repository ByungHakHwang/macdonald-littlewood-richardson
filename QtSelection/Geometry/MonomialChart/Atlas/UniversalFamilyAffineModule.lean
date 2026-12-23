import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyAffine
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The affine module of sections of a universal Hilbert family
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (Plane)

universe u

variable (S : Type u) [CommRing S] {X : Scheme.{u}}
  (a : X ⟶ Spec (CommRingCat.of S)) {l : ℕ} (f : X ⟶ hilbertScheme S l)
  {R : Type u} [CommRing R] [Algebra S R] (j : Spec (CommRingCat.of R) ⟶ X)
  [IsOpenImmersion j] (h : j ≫ a = Spec.algebraMap S R)

local notation "U" => Scheme.Hom.opensRange j
local notation "Z" => hilbertUniversalFamilyScheme S a f
local notation "π" => hilbertUniversalFamilyToBase S a f
local notation "F" => familyOfAffineHilbertPoint S l (j ≫ f)
private abbrev sectionRing : RingCat := X.ringCatSheaf.obj.obj (op j.opensRange)

private abbrev familySections : ModuleCat (sectionRing j) :=
  let M := (Scheme.Modules.pushforward (π)).obj (SheafOfModules.unit (Scheme.ringCatSheaf (Z)))
  M.val.obj (op j.opensRange)

private abbrev chartModule : ModuleCat (sectionRing j) :=
  (ModuleCat.restrictScalars (affineSpecOpenCoordinateIso j).hom.hom).obj
    (ModuleCat.of R (Plane (R := R) ⧸ (F).ideal))

/-- The actual tautological module on an affine chart is the coordinate
algebra of the classified family as a module over the chart ring. -/
def hilbertUniversalFamilyAffineSectionModuleIso : familySections S a f j ≅ chartModule S f j := by
  let E := hilbertUniversalFamilyAffineSectionIso S a j h f
  let e : familySections S a f j ≃ₗ[sectionRing j] chartModule S f j :=
    { toEquiv := E.commRingCatIsoToRingEquiv.toEquiv
      map_add' := E.commRingCatIsoToRingEquiv.map_add
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply]
        let r' : Γ(X, U) := r
        let x' : Γ(Z, (π) ⁻¹ᵁ (U)) := x
        let t : R := (affineSpecOpenCoordinateIso j).hom r'
        let y : Plane (R := R) ⧸ (F).ideal := E.hom x'
        have hr : E.hom (((π).app (U)) r') = algebraMap R (Plane (R := R) ⧸ (F).ideal) t :=
          congrArg (fun g : Γ(X, U) ⟶ _ ↦ g r')
            (hilbertUniversalFamilyAffineSectionIso_base S a j h f)
        change E.hom.hom (((π).app (U)) r' * x') = t • y
        exact (E.hom.hom.map_mul _ _).trans
          ((congrArg (fun q : Plane (R := R) ⧸ (F).ideal ↦ q * y) hr).trans
            (Algebra.smul_def t y).symm) }
  exact e.toModuleIso

end QtSelection.Geometry.MonomialChart.Atlas
