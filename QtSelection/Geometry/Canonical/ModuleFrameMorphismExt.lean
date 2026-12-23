import QtSelection.Geometry.Canonical.ModuleFrameMorphisms

/-!
# A morphism is determined by frame evaluations on a cover
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

namespace QtSelection.Geometry.Canonical

universe u v

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {M N : X.Modules} {ι : Type v}

/-- Evaluate a sheaf morphism at one fixed local section. -/
def moduleMorphismEvaluate {U : X.Opens} (s : Γ(M, U)) : (M ⟶ N) →+ Γ(N, U) where
  toFun f := f.app U s
  map_zero' := by simp
  map_add' f g := by simp

theorem moduleMorphismEvaluate_postcompose {Q : X.Modules} {U : X.Opens} (s : Γ(M, U))
    (f : M ⟶ N) (g : N ⟶ Q) :
    moduleMorphismEvaluate s (f ≫ g) = g.val.app (op U) (moduleMorphismEvaluate s f) :=
  rfl

theorem moduleMorphismEvaluate_precompose_smul {Q : X.Modules} {U : X.Opens}
    (s : Γ(Q, U)) (t : Γ(M, U)) (f : Q ⟶ M) (g : M ⟶ N) (a : Γ(X, U))
    (hf : f.app U s = a • t) :
    moduleMorphismEvaluate s (f ≫ g) = a • moduleMorphismEvaluate t g := by
  rw [moduleMorphismEvaluate_postcompose]
  change g.app U (f.app U s) = a • g.app U t
  rw [hf, Hom.app_smul]

/-- The evaluations on one local frame per chart determine a morphism
from a line bundle. -/
theorem moduleMorphism_ext_of_frameCover (U : ι → X.Opens) (hU : (⨆ i, U i) = ⊤)
    (s : ∀ i, Γ(M, U i)) (hs : ∀ i, IsFrameOn (s i) (U i))
    {φ ψ : M ⟶ N} (h : ∀ i, φ.val.app (op (U i)) (s i) = ψ.val.app (op (U i)) (s i)) :
    φ = ψ := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  ext z
  apply TopCat.Presheaf.IsSheaf.section_ext N.isSheaf
  intro x hx
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hU.symm ▸ Opens.mem_top x)
  let W := V.unop ⊓ U j
  let g := (homOfLE (inf_le_left : W ≤ V.unop)).op
  let h' := (homOfLE (inf_le_right : W ≤ U j)).op
  refine ⟨W, inf_le_left, ⟨hx, hj⟩, ?_⟩
  change N.val.map g (φ.val.app V z) = N.val.map g (ψ.val.app V z)
  rw [← PresheafOfModules.naturality_apply φ.val g, ← PresheafOfModules.naturality_apply ψ.val g]
  obtain ⟨a, ha⟩ := (hs j inf_le_right inf_le_right).2 (M.val.map g z)
  change a • ((M.presheaf.map h' (s j)) : Γ(M, W)) = M.val.map g z at ha
  rw [← ha, (φ.val.app (op W)).hom.map_smul, (ψ.val.app (op W)).hom.map_smul]
  apply congrArg (fun m : Γ(N, W) ↦ a • m)
  change φ.val.app (op W) (M.val.map h' (s j)) = ψ.val.app (op W) (M.val.map h' (s j))
  rw [PresheafOfModules.naturality_apply φ.val h', PresheafOfModules.naturality_apply ψ.val h', h j]

end QtSelection.Geometry.Canonical
