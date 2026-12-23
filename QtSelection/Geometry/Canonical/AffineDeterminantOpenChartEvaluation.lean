import QtSelection.Geometry.Canonical.AffineDualPushforwardDeterminantEvaluation
import QtSelection.Geometry.Canonical.SchemeModuleDualTensorOpenChartCoordinates

/-!
# Inverse determinant evaluation in affine chart coordinates
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false

local notation "O[" Z "]" => (SheafOfModules.unit (Z).ringCatSheaf : (Z).Modules)

variable {N : Scheme.{u}} {P W G : N.Modules}
  (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
  [Module.Finite R A] [Module.Projective R A]
  (W₀ H : ModuleCat.{u} R)

local notation "X" => Spec (CommRingCat.of R)
local notation "Y" => Spec (CommRingCat.of A)
local notation "b" => Spec.algebraMap R A
local notation "P₀" => (Scheme.Modules.pushforward b).obj (O[Y])
local notation "M" => schemeModuleTensor (schemeModuleInternalHom P (O[N])) W
local notation "F" => schemeModuleDualTensorInternalHomMap P W
local notation "F₀" => schemeModuleDualTensorInternalHomMap (P₀) (tilde W₀)

variable (j : Spec (CommRingCat.of R) ⟶ N) [IsOpenImmersion j]
  (r : P.restrict j ≅ (Scheme.Modules.pushforward (Spec.algebraMap R A)).obj
    (SheafOfModules.unit (Spec (CommRingCat.of A)).ringCatSheaf))
  (w : W.restrict j ≅ tilde (R := CommRingCat.of R) W₀)
  (t : G.restrict j ≅ (Scheme.Modules.pushforward (Spec.algebraMap R A)).obj
    ((Scheme.Modules.pullback (Spec.algebraMap R A)).obj (tilde (R := CommRingCat.of R) H)))
  (d : (A ⊗[R] H) ≃ₗ[A] (A ⊗[R] W₀) ⊗[A] affineAlgebraDual R A)

/-- With prescribed coordinates for the algebra, dualizing module and determinant,
the inverse affine determinant map evaluates by coinduction in the ambient sheaf. -/
theorem affineDeterminantOpenChart_inv_eval
    (U : (X).Opens) (v : A ⊗[R] H) (x : A) :
    let e := schemeModuleDualTensorOpenChartIso j r w ≪≫
      affinePushforwardDualTensorIsoOfDeterminant R A W₀ H d ≪≫ t.symm
    let v₀ := affineDeterminantPullbackGenerator R A H U v
    let x₀ := (affinePushforwardUnitIsoTilde R A).inv.app U (tilde.toOpen (ModuleCat.of R A) U x)
    schemeModuleInternalHomSectionEval P W (j ''ᵁ U)
      ((F).app (j ''ᵁ U) (e.inv.app U (t.inv.app U v₀))) (r.inv.app U x₀) =
    w.inv.app U (tilde.toOpen W₀ U ((affineDualProjectionToCoinduced R A W₀ (d v)).eval x)) := by
  intro e v₀ x₀
  let c := schemeModuleDualTensorOpenChartIso j r w
  let f := affinePushforwardDualTensorIsoOfDeterminant R A W₀ H d
  let s := e.inv.app U (t.inv.app U v₀)
  have h : t.inv ≫ e.inv ≫ c.hom = f.inv := by
    change t.inv ≫ (c ≪≫ f ≪≫ t.symm).inv ≫ c.hom = _
    simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id,
      Iso.inv_hom_id_assoc, Category.comp_id]
  have hs : c.hom.app U s = f.inv.app U v₀ := congr($(h).app U v₀)
  have hS := schemeModuleDualTensorOpenChartIso_section_eval j r w U s x₀
  have hN := affinePushforwardDualTensorIsoOfDeterminant_inv_eval_native R A W₀ H d U v x
  have hC : schemeModuleInternalHomSectionEval (P₀) (tilde W₀) U
      ((F₀).app U (c.hom.app U s)) x₀ =
      schemeModuleInternalHomSectionEval (P₀) (tilde W₀) U ((F₀).app U (f.inv.app U v₀)) x₀ :=
    congrArg (fun z ↦ schemeModuleInternalHomSectionEval (P₀) (tilde W₀) U ((F₀).app U z) x₀) hs
  have he := hS.symm.trans (hC.trans hN)
  let wU := (SheafOfModules.evaluation (X).ringCatSheaf (op U)).mapIso w
  exact (wU.hom_inv_id_apply _).symm.trans (congrArg wU.inv he)

/-- The same evaluation for a named comparison and named sections. -/
theorem affineDeterminantOpenChart_inv_eval_of_eq
    {e : (M).restrict j ≅ G.restrict j}
    (he : e = schemeModuleDualTensorOpenChartIso j r w ≪≫
      affinePushforwardDualTensorIsoOfDeterminant R A W₀ H d ≪≫ t.symm)
    (U : (X).Opens) (v : A ⊗[R] H) (x : A)
    {y : Γ(G.restrict j, U)} (hy : y = t.inv.app U (affineDeterminantPullbackGenerator R A H U v))
    {x₁ : Γ(P.restrict j, U)} (hx : x₁ = r.inv.app U
      ((affinePushforwardUnitIsoTilde R A).inv.app U (tilde.toOpen (ModuleCat.of R A) U x))) :
    schemeModuleInternalHomSectionEval P W (j ''ᵁ U) ((F).app (j ''ᵁ U) (e.inv.app U y)) x₁ =
      w.inv.app U (tilde.toOpen W₀ U ((affineDualProjectionToCoinduced R A W₀ (d v)).eval x)) := by
  subst he hy hx
  exact affineDeterminantOpenChart_inv_eval R A W₀ H j r w t d U v x

end QtSelection.Geometry.Canonical
