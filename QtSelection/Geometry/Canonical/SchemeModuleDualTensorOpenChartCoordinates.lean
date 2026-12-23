import QtSelection.Geometry.Canonical.SchemeModuleDualTensorChartEvaluation

/-!
# Changing the source module and the twist on an open chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local notation "O[" V "]" => (SheafOfModules.unit (V).ringCatSheaf : (V).Modules)
local notation "F[" M "," V "]" => schemeModuleDualTensorInternalHomMap M V

set_option hygiene false
local notation "D[" M "]" => schemeModuleInternalHom M (O[X])
local notation "D'[" M "]" => schemeModuleInternalHom M (O[Y])
set_option hygiene true

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
  {P W : X.Modules} {P' W' : Y.Modules}
  (eP : P.restrict j ≅ P') (eW : W.restrict j ≅ W')

private def openChartDualTargetIso :
    schemeModuleInternalHom (P.restrict j) (Scheme.Modules.restrict (O[X]) j) ≅ D'[P.restrict j] :=
  (SheafOfModules.fullyFaithfulForget Y.ringCatSheaf).preimageIso
    ((PresheafOfModules.ihomFunctor (R := Y.presheaf) (P.restrict j).val).mapIso
      ((SheafOfModules.forget Y.ringCatSheaf).mapIso (Scheme.Modules.restrictUnitIso j)))

/-- Restriction of a twisted dual, followed by the prescribed native
coordinates for its two factors. -/
def schemeModuleDualTensorOpenChartIso :
    (schemeModuleTensor (D[P]) W).restrict j ≅ schemeModuleTensor (D'[P']) W' :=
  schemeModuleTensorRestrictIso j (D[P]) W ≪≫
    schemeModuleTensorCongrIso
      (schemeModuleInternalHomRestrictIso j P (O[X]) ≪≫ openChartDualTargetIso (P := P) j)
      (Iso.refl (W.restrict j)) ≪≫
    schemeModuleTensorCongrIso ((schemeModuleInternalHomFunctor (O[Y])).mapIso eP.symm.op) eW

/-- The chart map into internal Hom is restriction followed by
precomposition on the source and postcomposition on the twist. -/
def schemeModuleInternalHomOpenChartMap :
    (schemeModuleInternalHom P W).restrict j ⟶ schemeModuleInternalHom P' W' :=
  (schemeModuleInternalHomRestrictIso j P W).hom ≫
    schemeModuleInternalHomPrecomp (N := W.restrict j) eP.inv ≫
    schemeModuleChartInternalHomPostcomp P' eW.hom

/-- The dual tensor evaluation commutes with the actual chart coordinate map. -/
theorem schemeModuleDualTensorOpenChartIso_hom_eval :
    (schemeModuleDualTensorOpenChartIso j eP eW).hom ≫ F[P',W'] =
      (Scheme.Modules.restrictFunctor j).map F[P,W] ≫ schemeModuleInternalHomOpenChartMap j eP eW := by
  let a := schemeModuleTensorRestrictIso j (D[P]) W
  let b := schemeModuleTensorCongrIso
    (schemeModuleInternalHomRestrictIso j P (O[X]) ≪≫ openChartDualTargetIso (P := P) j)
    (Iso.refl (W.restrict j))
  let c := schemeModuleTensorCongrIso ((schemeModuleInternalHomFunctor (O[Y])).mapIso eP.symm.op) eW
  let r := (schemeModuleInternalHomRestrictIso j P W).hom
  let s := schemeModuleInternalHomPrecomp (N := W.restrict j) eP.inv
  let t := schemeModuleChartInternalHomPostcomp P' eW.hom
  let k := (Scheme.Modules.restrictFunctor j).map F[P,W]
  have h₁ : a.inv ≫ k ≫ r = b.hom ≫ F[P.restrict j,W.restrict j] :=
    schemeModuleDualTensorInternalHomMap_restrict j P W
  have h₂ : a.hom ≫ b.hom ≫ F[P.restrict j,W.restrict j] = k ≫ r := by
    rw [← h₁, Iso.hom_inv_id_assoc]
  have h₃ : c.hom ≫ F[P',W'] = F[P.restrict j,W.restrict j] ≫ s ≫ t :=
    schemeModuleDualTensorInternalHomMap_congr eP eW
  change (a.hom ≫ b.hom ≫ c.hom) ≫ F[P',W'] = k ≫ (r ≫ s ≫ t)
  simp only [Category.assoc]
  rw [h₃]
  calc
    a.hom ≫ b.hom ≫ F[P.restrict j,W.restrict j] ≫ s ≫ t =
        (a.hom ≫ b.hom ≫ F[P.restrict j,W.restrict j]) ≫ s ≫ t := by simp only [Category.assoc]
    _ = _ := by rw [h₂]; simp only [Category.assoc]

/-- Evaluation in the native chart is the actual ambient evaluation,
with the algebra section and the result read in their chart coordinates. -/
theorem schemeModuleDualTensorOpenChartIso_section_eval
    (U : Y.Opens) (z : Γ((schemeModuleTensor (D[P]) W).restrict j, U)) (x : Γ(P', U)) :
    schemeModuleInternalHomSectionEval P' W' U
      ((F[P',W']).app U ((schemeModuleDualTensorOpenChartIso j eP eW).hom.app U z)) x =
    eW.hom.app U (schemeModuleInternalHomSectionEval P W (j ''ᵁ U) ((F[P,W]).app (j ''ᵁ U) z)
      (eP.inv.app U x)) := by
  let r := (schemeModuleInternalHomRestrictIso j P W).hom
  let s := schemeModuleInternalHomPrecomp (N := W.restrict j) eP.inv
  let t := schemeModuleChartInternalHomPostcomp P' eW.hom
  let p := (F[P,W]).app (j ''ᵁ U) z
  let q := r.app U p
  let V := j ''ᵁ U
  let y : Γ(P, V) := eP.inv.app U x
  let v := schemeModuleInternalHomSectionEval P' W' U
  have h := schemeModuleDualTensorOpenChartIso_hom_eval j eP eW
  have h₀ := congr($(h).app U z)
  change (F[P',W']).app U ((schemeModuleDualTensorOpenChartIso j eP eW).hom.app U z) =
    t.app U (s.app U q) at h₀
  have h₁ := schemeModuleChartInternalHomPostcomp_sectionEval P' eW.hom U (s.app U q) x
  have h₂ := congrArg (fun f ↦ f x) (schemeModuleInternalHomSectionEval_precomp
    (N := W.restrict j) eP.inv U q)
  have h₃ := schemeModuleInternalHomRestrictIso_hom_sectionEval j P W U p y
  exact (congrArg (fun f ↦ v f x) h₀).trans
    (h₁.trans (congrArg (eW.hom.app U) (h₂.trans h₃)))

end QtSelection.Geometry.Canonical
