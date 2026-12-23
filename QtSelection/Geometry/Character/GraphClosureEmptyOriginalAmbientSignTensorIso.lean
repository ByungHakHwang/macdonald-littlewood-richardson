import QtSelection.Geometry.Character.GraphClosureEmptyNativeGraphTensorIso

/-!
# The empty-input sign quotient on the original Hilbert ambient

Restricting along the ambient isomorphism carries the canonical closed tensor
quotient on the normalized pair to the quotient on the original triple.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open QtSelection.Geometry.Canonical

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

section Restriction

set_option hygiene false
local notation "F" => Scheme.Modules.restrictFunctor j
local notation "D" => schemeClosedStructureModule (g ≫ j)
local notation "G" => schemeClosedStructureModule g
set_option hygiene true

variable {X B Y : Scheme.{u}} (j : X ⟶ B) [IsOpenImmersion j] (g : Y ⟶ X) (M : B.Modules)

/-- Restricting the composed direct image recovers the original direct image. -/
private def restrictComposedStructureIso : (D).restrict j ≅ (G) :=
  (F).mapIso ((Scheme.Modules.pushforwardComp g j).symm.app (SheafOfModules.unit Y.ringCatSheaf)) ≪≫
    (Scheme.Modules.restrictFunctorAdjCounitIso j).app (G)

private theorem restrictComposedStructureIso_hom_one (U : X.Opens) :
    (show Γ(Y, g ⁻¹ᵁ U) from
      (restrictComposedStructureIso j g).hom.app U
        (1 : Γ(Y, (g ≫ j) ⁻¹ᵁ (j ''ᵁ U)))) = 1 := by
  let h : (g ≫ j) ⁻¹ᵁ (j ''ᵁ U) = g ⁻¹ᵁ U :=
    congrArg (fun V : X.Opens ↦ g ⁻¹ᵁ V) (j.preimage_image_eq U)
  change Y.presheaf.map (eqToHom h.symm).op (1 : Γ(Y, (g ≫ j) ⁻¹ᵁ (j ''ᵁ U))) = 1
  exact map_one _

private def restrictClosedTensorIso :
    (schemeModuleTensor (D) M).restrict j ≅ schemeModuleTensor (G) (M.restrict j) :=
  schemeModuleTensorRestrictIso j (D) M ≪≫
    schemeModuleTensorCongrIso (restrictComposedStructureIso j g) (Iso.refl (M.restrict j))

private theorem restrictClosedTensorIso_quotient :
    (F).map (schemeModuleClosedTensorQuotient (g ≫ j) M) ≫ (restrictClosedTensorIso j g M).hom =
      schemeModuleClosedTensorQuotient g (M.restrict j) := by
  apply Scheme.Modules.hom_ext (X := X)
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  let V := j ''ᵁ U
  let a := restrictComposedStructureIso j g
  let e := schemeModuleTensorRestrictIso j (D) M
  let t : Γ((D).restrict j, U) := (1 : Γ(Y, (g ≫ j) ⁻¹ᵁ V))
  let z := schemeModuleTensorSection ((D).restrict j) (M.restrict j) U t x
  let w : Γ((schemeModuleTensor (D) M).restrict j, U) :=
    schemeModuleTensorSection (D) M V (1 : Γ(Y, (g ≫ j) ⁻¹ᵁ V)) x
  have hq : ((F).map (schemeModuleClosedTensorQuotient (g ≫ j) M)).app U x = w := by
    change (schemeModuleClosedTensorQuotient (g ≫ j) M).app V (show Γ(M, V) from x) = w
    simpa only [one_smul, map_one] using
      schemeModuleClosedTensorQuotient_app_smul (g ≫ j) M V (1 : Γ(B, V)) x
  have he : e.inv.app U z = w :=
    schemeModuleTensorRestrictIso_inv_toSheafify_tmul j (D) M U t x
  have he' : e.hom.app U w = z := by
    rw [← he]
    exact congrArg (fun f : schemeModuleTensor ((D).restrict j) (M.restrict j) ⟶
      schemeModuleTensor ((D).restrict j) (M.restrict j) ↦ f.app U z) e.inv_hom_id
  have hG : (schemeModuleClosedTensorQuotient g (M.restrict j)).app U x =
      schemeModuleTensorSection (G) (M.restrict j) U (1 : Γ(Y, g ⁻¹ᵁ U)) x := by
    simpa only [one_smul, map_one] using
      schemeModuleClosedTensorQuotient_app_smul g (M.restrict j) U (1 : Γ(X, U)) x
  have ha : (show Γ(Y, g ⁻¹ᵁ U) from a.hom.app U t) = 1 :=
    restrictComposedStructureIso_hom_one j g U
  change ((restrictClosedTensorIso j g M).hom.app U)
    (((F).map (schemeModuleClosedTensorQuotient (g ≫ j) M)).app U x) =
      (schemeModuleClosedTensorQuotient g (M.restrict j)).app U x
  rw [hq, hG]
  change (schemeModuleTensorMap a.hom (𝟙 (M.restrict j))).app U (e.hom.app U w) = _
  rw [he', show z = schemeModuleTensorSection ((D).restrict j) (M.restrict j) U t x from rfl,
    schemeModuleTensorMap_app_tensorSection, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  exact congrArg (fun y : Γ(Y, g ⁻¹ᵁ U) ↦
    schemeModuleTensorSection (G) (M.restrict j) U (show Γ((G), U) from y) x) ha

private theorem exists_restrictClosedTensorQuotientIso {N : B.Modules} (r : M ⟶ N)
    (a : schemeModuleTensor (D) M ≅ N)
    (ha : schemeModuleClosedTensorQuotient (g ≫ j) M ≫ a.hom = r) :
    ∃ b : schemeModuleTensor (G) (M.restrict j) ≅ N.restrict j,
      schemeModuleClosedTensorQuotient g (M.restrict j) ≫ b.hom = (F).map r := by
  let t := restrictClosedTensorIso j g M
  refine ⟨t.symm ≪≫ (F).mapIso a, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    ← restrictClosedTensorIso_quotient j g M, Category.assoc]
  change (F).map (schemeModuleClosedTensorQuotient (g ≫ j) M) ≫
    t.hom ≫ t.inv ≫ (F).map a.hom = (F).map r
  rw [Iso.hom_inv_id_assoc, ← Functor.map_comp, ha]

end Restriction

section OriginalAmbient

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ} (hn : 0 < n)
  [Flat (isospectralToHilbert K hn)]

local notation "In" => emptyInputOrderedInputSignSheaf K hn
local notation "jL" => (emptyLeftNativeGraphAmbientIso K hn).hom
local notation "jR" => (emptyRightNativeGraphAmbientIso K hn).hom
local notation "gL" => (hilbertUnionGraphMap K 0 n).imageι
local notation "gR" => (hilbertUnionGraphMap K n 0).imageι
local notation "eL" => emptyLeftOrderedNativeMatchingIso K hn
local notation "eR" => emptyRightOrderedNativeMatchingIso K hn

/-- On the original left-empty Hilbert triple, the actual schematic graph
structure algebra cuts out the signed matching from the input sign sheaf. -/
theorem exists_emptyLeftOriginalAmbientGraphSignIso_of_flat_of_socle
    (hSocle : punctualOrderedFiberSocleOne K) :
    ∃ a : schemeModuleTensor (schemeClosedStructureModule (gL)) ((In).restrict (jL)) ≅
        (emptyInputMatchingSignSheafViaIso K hn (eL)).restrict (jL),
      schemeModuleClosedTensorQuotient (gL) ((In).restrict (jL)) ≫ a.hom =
        (Scheme.Modules.restrictFunctor (jL)).map (emptyInputMatchingSignRestrictionViaIso K hn (eL)) := by
  obtain ⟨a, ha⟩ := exists_emptyLeftNativeGraphMatchingSignSheafIso_of_flat_of_socle K hn hSocle
  exact exists_restrictClosedTensorQuotientIso (jL) (gL) (In) _ a ha

/-- On the original right-empty Hilbert triple, the actual schematic graph
structure algebra cuts out the signed matching from the input sign sheaf. -/
theorem exists_emptyRightOriginalAmbientGraphSignIso_of_flat_of_socle
    (hSocle : punctualOrderedFiberSocleOne K) :
    ∃ a : schemeModuleTensor (schemeClosedStructureModule (gR)) ((In).restrict (jR)) ≅
        (emptyInputMatchingSignSheafViaIso K hn (eR)).restrict (jR),
      schemeModuleClosedTensorQuotient (gR) ((In).restrict (jR)) ≫ a.hom =
        (Scheme.Modules.restrictFunctor (jR)).map (emptyInputMatchingSignRestrictionViaIso K hn (eR)) := by
  obtain ⟨a, ha⟩ := exists_emptyRightNativeGraphMatchingSignSheafIso_of_flat_of_socle K hn hSocle
  exact exists_restrictClosedTensorQuotientIso (jR) (gR) (In) _ a ha

end OriginalAmbient

end QtSelection.Geometry.Character
