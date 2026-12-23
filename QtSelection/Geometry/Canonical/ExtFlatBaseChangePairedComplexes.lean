import QtSelection.Geometry.Canonical.CochainLinearDualExtBaseChange

/-!
# Flat Ext base change with compatible paired cochain models
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CochainComplex HomologicalComplex

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "E" => ModuleCat.extendScalars (algebraMap R S)
local notation "c" => ComplexShape.up ℤ
local notation "Ec" => Functor.mapHomologicalComplex (E) c
set_option hygiene true

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]

attribute [local instance] algebraExtendScalarsPreservesFiniteLimits extendScalarsPreservesProjective

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 3000 in
/-- When two paired cochain models are related by flat extension, the
paired cohomology comparison computes flat base change on actual Ext. -/
theorem extDualFlatBaseChangeIso_paired_cohomology
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) (P Q : CochainComplex (ModuleCat.{u} S) ℤ)
    (d d' : ℤ) [K.IsStrictlyLE d] [K.IsGE 0] [K.IsLE 0]
    [P.IsStrictlyLE d'] [P.IsGE 0] [P.IsLE 0]
    [∀ i : ℤ, Module.Finite R (K.X i)] [∀ i : ℤ, Module.Projective R (K.X i)]
    [∀ i : ℤ, Projective (K.X i)] [∀ i : ℤ, Projective (P.X i)]
    (A : ModuleCat.{u} R) (B : ModuleCat.{u} S) (hA : K.homology 0 ≅ A) (hB : P.homology 0 ≅ B)
    (pR : L ≅ cochainLinearDual K) (pS : Q ≅ cochainLinearDual P)
    (a : (Ec).obj K ≅ P) (b : (Ec).obj L ≅ Q) (eA : (E).obj A ≅ B)
    (h₀ : homologyMap a.hom 0 ≫ hB.hom =
      (extendedCochainHomologyZeroIso R S K A hA).hom ≫ eA.hom)
    (hPair : b.hom ≫ pS.hom = (Ec).map pR.hom ≫
      (cochainLinearDualExtendScalarsIso R S K).hom ≫ cochainLinearDualMap a.inv) (n : ℕ) :
    (E).map (extLinearEquivOfBoundedReflectedDual K d A n hA).toModuleIso.hom ≫
        (E).map (homologyMap pR.inv n) ≫ ((L.sc n).mapHomologyIso (E)).inv ≫ homologyMap b.hom n =
      (extDualFlatBaseChangeIso R S K d A n hA).hom ≫
        ((linearExtFunctor S (ModuleCat.{u} S) n).flip.obj (ModuleCat.of S S)).map eA.inv.op ≫
        (extLinearEquivOfBoundedReflectedDual P d' B n hB).toModuleIso.hom ≫ homologyMap pS.inv n := by
  let K' : CochainComplex (ModuleCat.{u} S) ℤ := (Ec).obj K
  let hA' := extendedCochainHomologyZeroIso R S K A hA
  let _ : K'.IsStrictlyLE d := (isStrictlyLE_iff K' d).mpr fun i hi ↦
    (E).map_isZero (K.isZero_of_isStrictlyLE d i hi)
  let _ : K'.IsGE 0 := (isGE_iff K' 0).mpr fun i hi ↦
    (exactAt_iff_isZero_homology K' i).mpr
      (((E).map_isZero (K.isZero_of_isGE 0 i hi)).of_iso ((K.sc i).mapHomologyIso (E)))
  let _ : K'.IsLE 0 := (isLE_iff K' 0).mpr fun i hi ↦
    (exactAt_iff_isZero_homology K' i).mpr
      (((E).map_isZero (K.isZero_of_isLE 0 i hi)).of_iso ((K.sc i).mapHomologyIso (E)))
  let _ (i : ℤ) : Projective (K'.X i) := (E).projective_obj (K.X i)
  let eR := (extLinearEquivOfBoundedReflectedDual K d A n hA).toModuleIso
  let e := (extLinearEquivOfBoundedReflectedDual K' d ((E).obj A) n hA').toModuleIso
  let eS := (extLinearEquivOfBoundedReflectedDual P d' B n hB).toModuleIso
  let I := cochainLinearDualExtendScalarsIso R S K
  let J := (linearExtFunctor S (ModuleCat.{u} S) n).flip.obj (ModuleCat.of S S)
  let H := homologyFunctor (ModuleCat.{u} S) c (n : ℤ)
  have h₀' : homologyMap a.inv 0 ≫ hA'.hom = hB.hom ≫ eA.inv := by
    apply (cancel_mono eA.hom).mp
    change homologyMap a.inv 0 ≫ hA'.hom ≫ eA.hom = (hB.hom ≫ eA.inv) ≫ eA.hom
    rw [← h₀, ← Category.assoc, ← homologyMap_comp, a.inv_hom_id, homologyMap_id,
      Category.id_comp, Category.assoc, eA.inv_hom_id, Category.comp_id]
  have hExt : J.map eA.inv.op ≫ eS.hom = e.hom ≫ H.map (cochainLinearDualMap a.inv) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro ξ
    exact extLinearEquivOfBoundedReflectedDual_precomp P K' d' d B ((E).obj A) n hB hA' a.inv eA.inv h₀' ξ
  have hPair' : I.hom ≫ cochainLinearDualMap a.inv ≫ pS.inv = (Ec).map pR.inv ≫ b.hom := by
    apply (cancel_mono pS.hom).mp
    apply (cancel_epi ((Ec).map pR.hom)).mp
    rw [Category.assoc, Category.assoc, Category.assoc, pS.inv_hom_id, Category.comp_id,
      ← hPair, ← Category.assoc ((Ec).map pR.hom), ← (Ec).map_comp, pR.hom_inv_id, (Ec).map_id,
      Category.id_comp]
  have hPairH : H.map I.hom ≫ H.map (cochainLinearDualMap a.inv) ≫ H.map pS.inv =
      H.map ((Ec).map pR.inv) ≫ H.map b.hom := by
    rw [← H.map_comp, ← H.map_comp, hPair', H.map_comp]
  have hHom : (((cochainLinearDual K).sc n).mapHomologyIso (E)).inv ≫ H.map ((Ec).map pR.inv) =
      (E).map (homologyMap pR.inv n) ≫ ((L.sc n).mapHomologyIso (E)).inv := by
    exact (ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor (ModuleCat.{u} R) c n).map pR.inv) (E)).symm
  have hExtPair : e.inv ≫ J.map eA.inv.op ≫ eS.hom ≫ H.map pS.inv =
      H.map (cochainLinearDualMap a.inv) ≫ H.map pS.inv := by
    rw [reassoc_of% hExt, e.inv_hom_id_assoc]
  let pre := (E).map eR.hom
  change (E).map eR.hom ≫ (E).map (homologyMap pR.inv n) ≫ ((L.sc n).mapHomologyIso (E)).inv ≫ H.map b.hom =
    (E).map eR.hom ≫ (((cochainLinearDual K).sc n).mapHomologyIso (E)).inv ≫ H.map I.hom ≫
      e.inv ≫ J.map eA.inv.op ≫ eS.hom ≫ H.map pS.inv
  calc
    _ = pre ≫ (((cochainLinearDual K).sc n).mapHomologyIso (E)).inv ≫ H.map ((Ec).map pR.inv) ≫ H.map b.hom :=
      congrArg (pre ≫ ·) ((reassoc_of% hHom) (H.map b.hom)).symm
    _ = pre ≫ (((cochainLinearDual K).sc n).mapHomologyIso (E)).inv ≫ H.map I.hom ≫
        H.map (cochainLinearDualMap a.inv) ≫ H.map pS.inv :=
      congrArg (fun v ↦ pre ≫ (((cochainLinearDual K).sc n).mapHomologyIso (E)).inv ≫ v) hPairH.symm
    _ = _ := congrArg (fun v ↦ pre ≫ (((cochainLinearDual K).sc n).mapHomologyIso (E)).inv ≫
      H.map I.hom ≫ v) hExtPair.symm

end QtSelection.Geometry.Canonical
