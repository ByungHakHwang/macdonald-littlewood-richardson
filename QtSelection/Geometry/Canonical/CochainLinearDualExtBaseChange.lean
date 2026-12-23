import QtSelection.Geometry.Canonical.CochainLinearDualBaseChange
import QtSelection.Geometry.Canonical.CochainLinearDualExtNaturality
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# Flat coefficient extension of Ext computed by a finite projective resolution
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CochainComplex HomologicalComplex
open CochainComplex.HomComplex
open scoped ChangeOfRings TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

section ReflectedExt

variable {R : Type u} [CommRing R]

/-- The resolution comparison with the cohomology of the ordinary reflected dual. -/
def extLinearEquivOfBoundedReflectedDual
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (d : ℤ)
    [K.IsStrictlyLE d] [K.IsGE 0] [K.IsLE 0] [∀ i : ℤ, Projective (K.X i)]
    (M : ModuleCat.{u} R) (n : ℕ) (hM : K.homology 0 ≅ M) :
    Ext M (ModuleCat.of R R) n ≃ₗ[R] (cochainLinearDual K).homology n :=
  (extLinearEquivOfBoundedProjectiveConcentration R K d M (ModuleCat.of R R) n hM).trans
    (homologyMapIso (cochainLinearDualIso K) n).toLinearEquiv

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition in Ext is precomposition on the reflected dual of the resolution. -/
theorem extLinearEquivOfBoundedReflectedDual_precomp
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) (dK dL : ℤ)
    [K.IsStrictlyLE dK] [K.IsGE 0] [K.IsLE 0] [∀ i : ℤ, Projective (K.X i)]
    [L.IsStrictlyLE dL] [L.IsGE 0] [L.IsLE 0] [∀ i : ℤ, Projective (L.X i)]
    (M N : ModuleCat.{u} R) (n : ℕ) (hM : K.homology 0 ≅ M) (hN : L.homology 0 ≅ N)
    (f : K ⟶ L) (g : M ⟶ N) (h : homologyMap f 0 ≫ hN.hom = hM.hom ≫ g)
    (ξ : Ext N (ModuleCat.of R R) n) :
    extLinearEquivOfBoundedReflectedDual K dK M n hM ((Ext.mk₀ g).comp ξ (zero_add n)) =
      homologyMap (cochainLinearDualMap f) n (extLinearEquivOfBoundedReflectedDual L dL N n hN ξ) := by
  let B := ModuleCat.of R R
  let C := (singleFunctor (ModuleCat.{u} R) 0).obj B
  let H := homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) (n : ℤ)
  let y := extLinearEquivOfBoundedProjectiveConcentration R L dL N B n hN ξ
  let eK := (cochainLinearDualIso K).hom
  let eL := (cochainLinearDualIso L).hom
  have hComp : H.map (linearHomComplexPrecomp R f C) ≫ H.map eK =
      H.map eL ≫ H.map (cochainLinearDualMap f) := by
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg H.map (cochainLinearDualIso_naturality f)
  change H.map eK
      (extLinearEquivOfBoundedProjectiveConcentration R K dK M B n hM
        ((Ext.mk₀ g).comp ξ (zero_add n))) =
    (H.map eL ≫ H.map (cochainLinearDualMap f)) y
  rw [extLinearEquivOfBoundedProjectiveConcentration_precomp R K L dK dL M N B n hM hN f g h ξ]
  exact congrArg (fun a ↦ a y) hComp

private abbrev extDualPrecomp {M N : ModuleCat.{u} R} (g : M ⟶ N) (n : ℕ) :
    ModuleCat.of R (Ext N (ModuleCat.of R R) n) ⟶ ModuleCat.of R (Ext M (ModuleCat.of R R) n) :=
  ModuleCat.ofHom (Ext.precompOfLinear (Ext.mk₀ g) R (ModuleCat.of R R) (zero_add n))

set_option backward.isDefEq.respectTransparency false in
private theorem extBoundedReflectedDual_precomp_hom
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) (dK dL : ℤ)
    [K.IsStrictlyLE dK] [K.IsGE 0] [K.IsLE 0] [∀ i : ℤ, Projective (K.X i)]
    [L.IsStrictlyLE dL] [L.IsGE 0] [L.IsLE 0] [∀ i : ℤ, Projective (L.X i)]
    (M N : ModuleCat.{u} R) (n : ℕ) (hM : K.homology 0 ≅ M) (hN : L.homology 0 ≅ N)
    (f : K ⟶ L) (g : M ⟶ N) (h : homologyMap f 0 ≫ hN.hom = hM.hom ≫ g) :
    extDualPrecomp g n ≫ (extLinearEquivOfBoundedReflectedDual K dK M n hM).toModuleIso.hom =
      (extLinearEquivOfBoundedReflectedDual L dL N n hN).toModuleIso.hom ≫
        homologyMap (cochainLinearDualMap f) n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro ξ
  exact extLinearEquivOfBoundedReflectedDual_precomp K L dK dL M N n hM hN f g h ξ

end ReflectedExt

section Flat

set_option quotPrecheck false
set_option hygiene false
local notation "E" => ModuleCat.extendScalars (algebraMap R S)
local notation "Ec" => Functor.mapHomologicalComplex (E) (ComplexShape.up ℤ)
set_option hygiene true

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]

attribute [local instance] algebraExtendScalarsAdditive algebraExtendScalarsPreservesFiniteLimits

local instance extendScalarsPreservesProjective :
    (ModuleCat.extendScalars.{u, u, u} (algebraMap R S)).PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (ModuleCat.extendRestrictScalarsAdj (algebraMap R S))

variable {K : CochainComplex (ModuleCat.{u} R) ℤ}

set_option backward.isDefEq.respectTransparency false in
local instance extendedCochainIsStrictlyLE {d : ℤ} [K.IsStrictlyLE d] :
    CochainComplex.IsStrictlyLE ((Ec).obj K) d :=
  (isStrictlyLE_iff ((Ec).obj K) d).mpr fun i hi ↦
    (E).map_isZero (K.isZero_of_isStrictlyLE d i hi)

set_option backward.isDefEq.respectTransparency false in
local instance extendedCochainIsGE [K.IsGE 0] : CochainComplex.IsGE ((Ec).obj K) 0 :=
  (isGE_iff ((Ec).obj K) 0).mpr fun i hi ↦
    (exactAt_iff_isZero_homology ((Ec).obj K) i).mpr
      (((E).map_isZero (K.isZero_of_isGE 0 i hi)).of_iso ((K.sc i).mapHomologyIso (E)))

set_option backward.isDefEq.respectTransparency false in
local instance extendedCochainIsLE [K.IsLE 0] : CochainComplex.IsLE ((Ec).obj K) 0 :=
  (isLE_iff ((Ec).obj K) 0).mpr fun i hi ↦
    (exactAt_iff_isZero_homology ((Ec).obj K) i).mpr
      (((E).map_isZero (K.isZero_of_isLE 0 i hi)).of_iso ((K.sc i).mapHomologyIso (E)))

local instance cochainDegreeProjective [∀ i : ℤ, Module.Projective R (K.X i)] :
    ∀ i : ℤ, Projective (K.X i) := fun i ↦ (K.X i).projective_of_categoryTheory_projective

local instance extendedCochainDegreeProjective [∀ i : ℤ, Module.Projective R (K.X i)] :
    ∀ i : ℤ, Projective (((Ec).obj K).X i) := fun i ↦ (E).projective_obj (K.X i)

set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero identification of a resolution after flat extension. -/
def extendedCochainHomologyZeroIso (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : ModuleCat.{u} R) (hM : K.homology 0 ≅ M) :
    ((Ec).obj K).homology 0 ≅ (E).obj M :=
  (K.sc 0).mapHomologyIso (E) ≪≫ (E).mapIso hM

set_option backward.isDefEq.respectTransparency false in
/-- Flat scalar extension of Ext into the base ring, through a bounded-above
resolution by degreewise finite projective modules. -/
def extDualFlatBaseChangeIso (K : CochainComplex (ModuleCat.{u} R) ℤ) (d : ℤ)
    [K.IsStrictlyLE d] [K.IsGE 0] [K.IsLE 0]
    [∀ i : ℤ, Module.Finite R (K.X i)] [∀ i : ℤ, Module.Projective R (K.X i)]
    (M : ModuleCat.{u} R) (n : ℕ) (hM : K.homology 0 ≅ M) :
    (E).obj (ModuleCat.of R (Ext M (ModuleCat.of R R) n)) ≅
      ModuleCat.of S (Ext ((E).obj M) (ModuleCat.of S S) n) :=
  (E).mapIso (extLinearEquivOfBoundedReflectedDual K d M n hM).toModuleIso ≪≫
    cochainLinearDualExtendScalarsHomologyIso R S K n ≪≫
    (extLinearEquivOfBoundedReflectedDual ((Ec).obj K) d ((E).obj M) n
      (extendedCochainHomologyZeroIso R S K M hM)).symm.toModuleIso

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 1800 in
/-- On a represented Ext class, coefficient extension is the class of
the corresponding extended reflected cocycle. -/
theorem extDualFlatBaseChangeIso_hom_tmul (K : CochainComplex (ModuleCat.{u} R) ℤ) (d : ℤ)
    [K.IsStrictlyLE d] [K.IsGE 0] [K.IsLE 0]
    [∀ i : ℤ, Module.Finite R (K.X i)] [∀ i : ℤ, Module.Projective R (K.X i)]
    (M : ModuleCat.{u} R) (n : ℕ) (hM : K.homology 0 ≅ M)
    (s : S) (z : (cochainLinearDual K).cycles (n : ℤ)) :
    (extDualFlatBaseChangeIso R S K d M n hM).hom
        (s ⊗ₜ[R, algebraMap R S]
          (extLinearEquivOfBoundedReflectedDual K d M n hM).symm
            ((cochainLinearDual K).homologyπ (n : ℤ) z)) =
      (extLinearEquivOfBoundedReflectedDual ((Ec).obj K) d ((E).obj M) n
        (extendedCochainHomologyZeroIso R S K M hM)).symm
          ((cochainLinearDual ((Ec).obj K)).homologyπ (n : ℤ)
            ((cochainLinearDualExtendScalarsCyclesIso R S K n).hom (s ⊗ₜ[R, algebraMap R S] z))) := by
  let e := extLinearEquivOfBoundedReflectedDual K d M n hM
  let e' := extLinearEquivOfBoundedReflectedDual ((Ec).obj K) d ((E).obj M) n
    (extendedCochainHomologyZeroIso R S K M hM)
  change e'.symm ((cochainLinearDualExtendScalarsHomologyIso R S K n).hom
      (s ⊗ₜ[R, algebraMap R S] (e (e.symm ((cochainLinearDual K).homologyπ (n : ℤ) z))))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact congrArg e'.symm (cochainLinearDualExtendScalarsHomologyIso_hom_tmul R S K n s z)

set_option backward.isDefEq.respectTransparency false in
/-- Flat Ext base change intertwines precomposition by a module morphism
and by its scalar extension, using compatible maps of resolutions. -/
@[reassoc]
theorem extDualFlatBaseChangeIso_naturality
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) (dK dL : ℤ)
    [K.IsStrictlyLE dK] [K.IsGE 0] [K.IsLE 0]
    [L.IsStrictlyLE dL] [L.IsGE 0] [L.IsLE 0]
    [∀ i : ℤ, Module.Finite R (K.X i)] [∀ i : ℤ, Module.Projective R (K.X i)]
    [∀ i : ℤ, Module.Finite R (L.X i)] [∀ i : ℤ, Module.Projective R (L.X i)]
    (M N : ModuleCat.{u} R) (n : ℕ) (hM : K.homology 0 ≅ M) (hN : L.homology 0 ≅ N)
    (f : K ⟶ L) (g : M ⟶ N) (h : homologyMap f 0 ≫ hN.hom = hM.hom ≫ g) :
    (E).map (ModuleCat.ofHom (Ext.precompOfLinear (Ext.mk₀ g) R (ModuleCat.of R R) (zero_add n))) ≫
        (extDualFlatBaseChangeIso R S K dK M n hM).hom =
      (extDualFlatBaseChangeIso R S L dL N n hN).hom ≫
        ModuleCat.ofHom (Ext.precompOfLinear (Ext.mk₀ ((E).map g)) S (ModuleCat.of S S) (zero_add n)) := by
  let K' : CochainComplex (ModuleCat.{u} S) ℤ := (Ec).obj K
  let L' : CochainComplex (ModuleCat.{u} S) ℤ := (Ec).obj L
  let f' : K' ⟶ L' := (Ec).map f
  let g' := (E).map g
  let hM' := extendedCochainHomologyZeroIso R S K M hM
  let hN' := extendedCochainHomologyZeroIso R S L N hN
  have h₀ : homologyMap f' 0 ≫ hN'.hom = hM'.hom ≫ g' := by
    have hExt : homologyMap f' 0 ≫ ((L.sc 0).mapHomologyIso (E)).hom =
        ((K.sc 0).mapHomologyIso (E)).hom ≫ (E).map (homologyMap f 0) :=
      ShortComplex.mapHomologyIso_hom_naturality
        ((shortComplexFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) (0 : ℤ)).map f) (E)
    change homologyMap f' 0 ≫ ((L.sc 0).mapHomologyIso (E)).hom ≫ (E).map hN.hom =
      (((K.sc 0).mapHomologyIso (E)).hom ≫ (E).map hM.hom) ≫ (E).map g
    rw [← Category.assoc, hExt, Category.assoc, ← (E).map_comp, h, (E).map_comp, Category.assoc]
  let eK := (extLinearEquivOfBoundedReflectedDual K dK M n hM).toModuleIso
  let eL := (extLinearEquivOfBoundedReflectedDual L dL N n hN).toModuleIso
  let eK' := (extLinearEquivOfBoundedReflectedDual K' dK ((E).obj M) n hM').toModuleIso
  let eL' := (extLinearEquivOfBoundedReflectedDual L' dL ((E).obj N) n hN').toModuleIso
  let bK := cochainLinearDualExtendScalarsHomologyIso R S K n
  let bL := cochainLinearDualExtendScalarsHomologyIso R S L n
  let u := extDualPrecomp g n
  let u' := extDualPrecomp g' n
  have hR : u ≫ eK.hom = eL.hom ≫ homologyMap (cochainLinearDualMap f) n :=
    extBoundedReflectedDual_precomp_hom K L dK dL M N n hM hN f g h
  have hS : u' ≫ eK'.hom = eL'.hom ≫ homologyMap (cochainLinearDualMap f') n :=
    extBoundedReflectedDual_precomp_hom K' L' dK dL ((E).obj M) ((E).obj N) n
      hM' hN' f' g' h₀
  have hMid : (E).map u ≫ (E).map eK.hom ≫ bK.hom =
      (E).map eL.hom ≫ bL.hom ≫ homologyMap (cochainLinearDualMap f') n := by
    have hB := cochainLinearDualExtendScalarsHomologyIso_naturality R S f (n : ℤ)
    rw [← Category.assoc, ← (E).map_comp, hR, (E).map_comp, Category.assoc, hB]
  change (E).map u ≫ ((E).map eK.hom ≫ bK.hom ≫ eK'.inv) =
    ((E).map eL.hom ≫ bL.hom ≫ eL'.inv) ≫ u'
  apply (cancel_mono eK'.hom).mp
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hS, Iso.inv_hom_id_assoc]
    using hMid

end Flat

end QtSelection.Geometry.Canonical
