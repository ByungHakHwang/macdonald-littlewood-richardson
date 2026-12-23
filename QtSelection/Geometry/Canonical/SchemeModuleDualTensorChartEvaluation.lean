import QtSelection.Geometry.Canonical.SchemeModuleDualTensorInternalHom
import QtSelection.Geometry.Canonical.SchemeModuleInternalHomChartEvaluation
import QtSelection.Geometry.Canonical.SchemeModuleInternalHomEvaluationExt
import QtSelection.Geometry.Canonical.TensorOpenRestrictionNaturality

/-!
# Naturality of the dual tensor pairing on an affine chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite PresheafOfModules
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}}

private theorem tensorSection_map {A B : X.Modules} {U V : X.Opens} (r : op U ⟶ op V)
    (m : Γ(A, U)) (n : Γ(B, U)) :
    (schemeModuleTensor A B).val.map r (schemeModuleTensorSection A B U m n) =
      schemeModuleTensorSection A B V (A.val.map r m) (B.val.map r n) := by
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    (schemeModuleTensorPresheaf A B)
  exact (PresheafOfModules.naturality_apply η r (m ⊗ₜ[Γ(X, U)] n)).symm

/-- A map from a tensor sheaf to internal Hom is determined by its
evaluation on elementary tensor sections over all opens. -/
theorem schemeModuleTensor_hom_ext_of_internalHom_tensorSection_eval
    {A B P Q : X.Modules}
    {f g : schemeModuleTensor A B ⟶ schemeModuleInternalHom P Q}
    (h : ∀ (U : X.Opens) (m : Γ(A, U)) (n : Γ(B, U)) (x : Γ(P, U)),
      schemeModuleInternalHomSectionEval P Q U
          (f.app U (schemeModuleTensorSection A B U m n)) x =
        schemeModuleInternalHomSectionEval P Q U
          (g.app U (schemeModuleTensorSection A B U m n)) x) : f = g := by
  apply schemeModuleTensor_hom_ext_of_tensorSections
  intro U m n
  apply InternalHom.naturalFamilies_ext
  intro V r x
  let e := schemeModuleInternalHomSectionEval P Q V.unop
  let s := schemeModuleTensorSection A B U m n
  let t := schemeModuleTensorSection A B V.unop (A.val.map r m) (B.val.map r n)
  have hs : (schemeModuleTensor A B).val.map r s = t := tensorSection_map r m n
  have hf : (schemeModuleInternalHom P Q).val.map r (f.app U s) = f.app V.unop t :=
    (PresheafOfModules.naturality_apply f.val r s).symm.trans (congrArg (f.app V.unop) hs)
  have hg : (schemeModuleInternalHom P Q).val.map r (g.app U s) = g.app V.unop t :=
    (PresheafOfModules.naturality_apply g.val r s).symm.trans (congrArg (g.app V.unop) hs)
  exact ((schemeModuleInternalHomSectionEval_restrict P Q r (f.app U s) x).symm.trans
    ((congrArg (fun a ↦ e a x) hf).trans (h V.unop _ _ x))).trans
    ((congrArg (fun a ↦ e a x) hg).symm.trans
      (schemeModuleInternalHomSectionEval_restrict P Q r (g.app U s) x))

local notation "O[" V "]" => (SheafOfModules.unit (V).ringCatSheaf : (V).Modules)
local notation "D[" P "]" => schemeModuleInternalHom P (O[X])

/-- The dual tensor evaluation is natural in the finite-algebra module
and in the coefficient module, including actual chart coordinate isomorphisms. -/
theorem schemeModuleDualTensorInternalHomMap_congr
    {P P' W W' : X.Modules} (e : P ≅ P') (f : W ≅ W') :
    (schemeModuleTensorCongrIso ((schemeModuleInternalHomFunctor (O[X])).mapIso e.symm.op) f).hom ≫
      schemeModuleDualTensorInternalHomMap P' W' =
    schemeModuleDualTensorInternalHomMap P W ≫ schemeModuleInternalHomPrecomp (N := W) e.inv ≫
      schemeModuleChartInternalHomPostcomp P' f.hom := by
  apply schemeModuleTensor_hom_ext_of_internalHom_tensorSection_eval
  intro U φ w x
  let m := schemeModuleInternalHomPrecomp (N := O[X]) e.inv
  let t := schemeModuleTensorSection (D[P]) W U φ w
  let t' := schemeModuleTensorSection (D[P']) W' U (m.app U φ) (f.hom.app U w)
  let v := e.inv.app U x
  let c : Γ(X, U) := schemeModuleInternalHomSectionEval P (O[X]) U φ v
  have ht : (schemeModuleTensorMap m f.hom).app U t = t' :=
    schemeModuleTensorMap_app_tensorSection m f.hom U φ w
  have hφ : schemeModuleInternalHomSectionEval P' (O[X]) U (m.app U φ) x = c :=
    congrArg (fun q ↦ q x) (schemeModuleInternalHomSectionEval_precomp e.inv U φ)
  have hL := schemeModuleDualTensorInternalHomMap_app_tensorSection P' W' U (m.app U φ) (f.hom.app U w) x
  have hR := schemeModuleDualTensorInternalHomMap_app_tensorSection P W U φ w v
  let q := (schemeModuleDualTensorInternalHomMap P W).app U t
  have hpre := schemeModuleInternalHomSectionEval_precomp (N := W) e.inv U q
  have hpost := schemeModuleChartInternalHomPostcomp_sectionEval P' f.hom U
    ((schemeModuleInternalHomPrecomp (N := W) e.inv).app U q) x
  change schemeModuleInternalHomSectionEval P' W' U
    ((schemeModuleDualTensorInternalHomMap P' W').app U ((schemeModuleTensorMap m f.hom).app U t)) x =
    schemeModuleInternalHomSectionEval P' W' U
      ((schemeModuleChartInternalHomPostcomp P' f.hom).app U
        ((schemeModuleInternalHomPrecomp (N := W) e.inv).app U q)) x
  rw [ht, hL, hφ, hpost]
  have hv := congrArg (fun l ↦ l x) hpre
  change schemeModuleInternalHomSectionEval P' W U
    ((schemeModuleInternalHomPrecomp (N := W) e.inv).app U q) x =
    schemeModuleInternalHomSectionEval P W U q v at hv
  rw [hv, hR]
  exact ((f.hom.val.app (op U)).hom.map_smul c w).symm

/-- The dual tensor evaluation commutes with restriction along an
open immersion, through the actual restriction maps for tensor and Hom. -/
theorem schemeModuleDualTensorInternalHomMap_restrict {Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (P W : X.Modules) :
    (schemeModuleTensorRestrictIso j (D[P]) W).inv ≫
        (Scheme.Modules.restrictFunctor j).map (schemeModuleDualTensorInternalHomMap P W) ≫
          (schemeModuleInternalHomRestrictIso j P W).hom =
    schemeModuleTensorMap
      ((schemeModuleInternalHomRestrictIso j P (O[X])).hom ≫
        schemeModuleChartInternalHomPostcomp (P.restrict j) (Scheme.Modules.restrictUnitIso j).hom)
      (𝟙 (W.restrict j)) ≫
        schemeModuleDualTensorInternalHomMap (P.restrict j) (W.restrict j) := by
  apply schemeModuleTensor_hom_ext_of_internalHom_tensorSection_eval
  intro U φ w x
  let V := j ''ᵁ U
  let P₀ := P.restrict j
  let W₀ := W.restrict j
  let s := (schemeModuleTensorRestrictIso j (D[P]) W).inv
  let r := (schemeModuleInternalHomRestrictIso j P W).hom
  let rD := (schemeModuleInternalHomRestrictIso j P (O[X])).hom
  let rO := schemeModuleChartInternalHomPostcomp P₀ (Scheme.Modules.restrictUnitIso j).hom
  let d := rD ≫ rO
  let t := schemeModuleTensorSection ((D[P]).restrict j) W₀ U φ w
  let t' := schemeModuleTensorSection (D[P]) W V
    (show Γ(D[P], V) from φ) (show Γ(W, V) from w)
  let h := schemeModuleDualTensorInternalHomMap P W
  let h₀ := schemeModuleDualTensorInternalHomMap P₀ W₀
  have hs : s.app U t = t' := schemeModuleTensorRestrictIso_inv_toSheafify_tmul j (D[P]) W U φ w
  let v : Γ(P, V) := x
  let c : Γ(X, V) := schemeModuleInternalHomSectionEval P (O[X]) V φ v
  let c₀ : Γ(Y, U) := (j.appIso U).hom c
  have hL : schemeModuleInternalHomSectionEval P₀ W₀ U (r.app U (h.app V t')) x =
      c • (show W.val.obj (op V) from w) :=
    (schemeModuleInternalHomRestrictIso_hom_sectionEval j P W U (h.app V t') v).trans
      (schemeModuleDualTensorInternalHomMap_app_tensorSection P W V φ w v)
  have ht : (schemeModuleTensorMap d (𝟙 W₀)).app U t =
      schemeModuleTensorSection (schemeModuleInternalHom P₀ (O[Y])) W₀ U (d.app U φ) w := by
    rw [schemeModuleTensorMap_app_tensorSection, Scheme.Modules.Hom.id_app]
    rfl
  have hφ : schemeModuleInternalHomSectionEval P₀ (O[Y]) U (d.app U φ) x = c₀ := by
    have hpost := schemeModuleChartInternalHomPostcomp_sectionEval P₀
      (Scheme.Modules.restrictUnitIso j).hom U (rD.app U φ) x
    change _ = (j.appIso U).hom
      (schemeModuleInternalHomSectionEval P₀ (Scheme.Modules.restrict (O[X]) j) U (rD.app U φ) x) at hpost
    exact hpost.trans (congrArg (j.appIso U).hom
      (schemeModuleInternalHomRestrictIso_hom_sectionEval j P (O[X]) U φ v))
  have hR : schemeModuleInternalHomSectionEval P₀ W₀ U
      (h₀.app U ((schemeModuleTensorMap d (𝟙 W₀)).app U t)) x =
      c₀ • (show W₀.val.obj (op U) from w) := by
    rw [ht, schemeModuleDualTensorInternalHomMap_app_tensorSection, hφ]
  have hscalar : (c₀ • (show W₀.val.obj (op U) from w)) = c • (show W.val.obj (op V) from w) := by
    change ((j.appIso U).inv ((j.appIso U).hom c)) • (show W.val.obj (op V) from w) = _
    rw [Iso.hom_inv_id_apply]
  change schemeModuleInternalHomSectionEval P₀ W₀ U (r.app U (h.app V (s.app U t))) x = _
  rw [hs]
  exact hL.trans (hscalar.symm.trans hR.symm)

end QtSelection.Geometry.Canonical
