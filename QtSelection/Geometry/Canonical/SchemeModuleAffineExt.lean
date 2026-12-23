import QtSelection.Geometry.Canonical.CochainLinearDual
import QtSelection.Geometry.Canonical.SchemeModuleReflectedInternalHom
import QtSelection.Geometry.Canonical.SpecLinearSectionsComparison
import QtSelection.Geometry.Cohomology.AffineLinearSectionsHomology
import QtSelection.Geometry.Cohomology.SchemeQuasicoherentCohomology

/-!
# Ext on affine sections of a sheaf dual complex

On an affine scheme a termwise projective sheaf resolution computes Ext on
modules of sections. If the dual complex has quasi-coherent terms, its
section cohomology agrees with sections of its cohomology sheaf.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex HomologicalComplex Opposite QtSelection.Geometry.Cohomology

namespace QtSelection.Geometry.Canonical

universe u

variable (R : CommRingCat.{u})

local notation "X" => Spec R
local notation "F" => moduleSpecΓFunctor (R := R)
private instance : (F).IsRightAdjoint := (tilde.adjunction (R := R)).isRightAdjoint

local notation "F₁" => Functor.mapHomologicalComplex (F) (ComplexShape.up ℤ)

/-- The module of global sections of an affine cohomology sheaf is the
cohomology of the complex of section modules. -/
def moduleSpecSectionComplexHomologyIso (K : CochainComplex (X).Modules ℤ) (i : ℤ)
    (hK : ∀ j : ℤ, (K.X j).IsQuasicoherent) :
    ((F₁).obj K).homology i ≅ (F).obj (K.homology i) := by
  let e := specLinearGlobalSectionsIso R
  let e₁ := NatIso.mapHomologicalComplex e (.up ℤ)
  let e₂ := schemeLinearSectionsHomologyIso (𝟙 (X)) ⊤ (isAffineOpen_top (X)) K i hK
    (schemeComplexHomology_isQuasicoherent K i hK)
  exact homologyMapIso (e₁.app K).symm i ≪≫ e₂ ≪≫ e.app (K.homology i)

set_option maxHeartbeats 1700000 in
/-- With a projective resolution on affine sections, Ext is the global
section module of the native reflected sheaf dual complex's cohomology. -/
def schemeModuleAffineExtEquiv
    (K : CochainComplex (X).Modules ℤ) (A N : (X).Modules) (d : ℤ)
    (π : K ⟶ (CochainComplex.singleFunctor (X).Modules 0).obj A) [QuasiIso π]
    [K.IsStrictlyLE d] [∀ i : ℤ, Projective ((F).obj (K.X i))]
    (hK : ∀ i : ℤ, (K.X i).IsQuasicoherent)
    (hL : ∀ i : ℤ, ((schemeModuleReflectedInternalHom K N).X i).IsQuasicoherent)
    (v : (F).obj N ≃ₗ[R] R) (n : ℕ) :
    Ext ((F).obj A) (ModuleCat.of R R) n ≃ₗ[R]
      (F).obj ((schemeModuleReflectedInternalHom K N).homology n) := by
  let L := schemeModuleReflectedInternalHom K N
  let K₀ : CochainComplex (ModuleCat R) ℤ := (F₁).obj K
  let L₀ : CochainComplex (ModuleCat R) ℤ := (F₁).obj L
  let _ : K₀.IsStrictlyLE d := (isStrictlyLE_iff K₀ d).mpr fun i hi ↦
    (F).map_isZero (K.isZero_of_isStrictlyLE d i hi)
  let _ (i : ℤ) : Projective (K₀.X i) := inferInstanceAs (Projective ((F).obj (K.X i)))
  let eπ (i : ℤ) : K.homology i ≅ ((CochainComplex.singleFunctor (X).Modules 0).obj A).homology i :=
    asIso (homologyMap π i)
  have h0 (i : ℤ) (hi : i ≠ 0) : IsZero (K₀.homology i) :=
    ((F).map_isZero ((isZero_single_obj_homology (.up ℤ) 0 A i hi).of_iso (eπ i))).of_iso
      (moduleSpecSectionComplexHomologyIso R K i hK)
  let _ : K₀.IsGE 0 := (isGE_iff K₀ 0).mpr fun i hi ↦
    (exactAt_iff_isZero_homology K₀ i).mpr (h0 i (by omega))
  let _ : K₀.IsLE 0 := (isLE_iff K₀ 0).mpr fun i hi ↦
    (exactAt_iff_isZero_homology K₀ i).mpr (h0 i (by omega))
  let eA : K₀.homology 0 ≅ (F).obj A := moduleSpecSectionComplexHomologyIso R K 0 hK ≪≫
    (F).mapIso (eπ 0 ≪≫ singleObjHomologySelfIso (.up ℤ) 0 A)
  let p (i : ℤ) : L₀.X i ≃ₗ[R] Module.Dual R (K₀.X (-i)) :=
    let _ : (K.X (-i)).IsQuasicoherent := hK (-i)
    (specModuleInternalHomSectionOverBaseEquiv R (K.X (-i)) N).trans (LinearEquiv.congrRight v)
  have hp (i : ℤ) (s : L₀.X i) : p (i + 1) (L₀.d i (i + 1) s) =
      (K₀.d (-(i + 1)) (-i)).hom.dualMap (p i s) := by
    apply LinearMap.ext
    intro y
    change v (schemeModuleInternalHomSectionEval (K.X (-(i + 1))) N ⊤
      ((L.d i (i + 1)).app ⊤ s) y) =
      v (schemeModuleInternalHomSectionEval (K.X (-i)) N ⊤ s
        ((K.d (-(i + 1)) (-i)).app ⊤ y))
    rw [schemeModuleReflectedInternalHom_d]
    exact congrArg v (LinearMap.congr_fun
      (schemeModuleInternalHomSectionEval_precomp (N := N) (K.d (-(i + 1)) (-i)) ⊤ s) y)
  exact (extLinearEquivOfBoundedPairedComplex K₀ d ((F).obj A) n eA L₀ p hp).trans
    (moduleSpecSectionComplexHomologyIso R L n hL).toLinearEquiv

end QtSelection.Geometry.Canonical
