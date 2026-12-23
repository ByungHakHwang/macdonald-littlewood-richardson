import QtSelection.Upstream.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycle

/-!
# Gluing a scheme module from its frames

Frames on an open cover, with the specified transition functions, identify
a sheaf of modules with the sheaf constructed from the unit cocycle.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Scheme.Modules Scheme.Modules.GlueOfCocycle

namespace QtSelection.Geometry.Canonical

universe u

variable {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens} {M : X.Modules}
  (c : UnitCocycle U) (w : ∀ i, Γ(M, U i))

private abbrev restrictModule {A B : X.Opens} (h : B ≤ A) (s : Γ(M, A)) : Γ(M, B) :=
  M.presheaf.map (homOfLE h).op s

private theorem restrictModule_comp {A B C : X.Opens} (h : B ≤ A) (q : C ≤ B) (s : Γ(M, A)) :
    restrictModule q (restrictModule h s) = restrictModule (q.trans h) s := by
  change M.presheaf.map (homOfLE q).op (M.presheaf.map (homOfLE h).op s) =
    M.presheaf.map (homOfLE (q.trans h)).op s
  rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]
  rfl

private theorem restrictModule_refl {A : X.Opens} (s : Γ(M, A)) :
    restrictModule (le_refl A) s = s := by
  change M.presheaf.map (homOfLE (le_refl A)).op s = s
  rw [Subsingleton.elim (homOfLE (le_refl A)) (𝟙 A), op_id, M.presheaf.map_id]
  rfl

private theorem restrictModule_smul {A B : X.Opens} (h : B ≤ A) (r : Γ(X, A)) (s : Γ(M, A)) :
    restrictModule h (r • s) = rO h r • restrictModule h s :=
  M.map_smul (homOfLE h) r s

/-- Inside an overlap, the restricted frames of a glued line bundle differ by the restricted unit. -/
theorem glueFrame_restrict_eq_smul (i j : ι) {V : X.Opens} (hV : V ≤ U i ⊓ U j) :
    (glueOfCocycle c).presheaf.map (homOfLE (hV.trans inf_le_right)).op (glueFrame c j) =
      rO hV (c.u i j) •
        (glueOfCocycle c).presheaf.map (homOfLE (hV.trans inf_le_left)).op (glueFrame c i) :=
  (restrictModule_comp _ hV _).symm.trans <|
    (congrArg (restrictModule hV) (map_glueFrame_eq_smul c i j)).trans <|
    (restrictModule_smul hV _ _).trans (congrArg (rO hV (c.u i j) • ·) (restrictModule_comp _ hV _))

variable (hw : ∀ i, IsFrameOn (w i) (U i))
  (ht : ∀ i j,
    M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (w j) =
      c.u i j • M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (w i))

include ht in
private theorem frameTransition (i j : ι) {V : X.Opens} (h : V ≤ U i ⊓ U j) :
    restrictModule (h.trans inf_le_right) (w j) =
      rO h (c.u i j) • restrictModule (h.trans inf_le_left) (w i) := by
  have e := congrArg (restrictModule h) (ht i j)
  rwa [restrictModule_smul, restrictModule_comp, restrictModule_comp] at e

private def frameCoordinate (i : ι) {V : X.Opens} (h : V ≤ U i) : Γ(M, V) ≃ₗ[Γ(X, V)] Γ(X, V) :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (restrictModule h (w i)))
    ((hw i).bijective h h)).symm

private theorem coordinate_smul_frame (i : ι) {V : X.Opens} (h : V ≤ U i) (s : Γ(M, V)) :
    frameCoordinate w hw i h s • restrictModule h (w i) = s :=
  (frameCoordinate w hw i h).symm_apply_apply s

private theorem frameCoordinate_restrict (i : ι) {V W : X.Opens} (h : V ≤ U i) (q : W ≤ V)
    (s : Γ(M, V)) :
    rO q (frameCoordinate w hw i h s) = frameCoordinate w hw i (q.trans h) (restrictModule q s) := by
  apply ((hw i).bijective (q.trans h) (q.trans h)).injective
  change rO q (frameCoordinate w hw i h s) • restrictModule (q.trans h) (w i) =
    frameCoordinate w hw i (q.trans h) (restrictModule q s) • restrictModule (q.trans h) (w i)
  rw [coordinate_smul_frame]
  have e := congrArg (restrictModule q) (coordinate_smul_frame w hw i h s)
  rwa [restrictModule_smul, restrictModule_comp] at e

private def frameCoefficients (T : X.Opens) (s : Γ(M, T)) : Γ(glueOfCocycle c, T) :=
  glueMk c T (fun i => frameCoordinate w hw i inf_le_right (restrictModule inf_le_left s)) <| by
    intro i j
    let h : T ⊓ (U i ⊓ U j) ≤ U i ⊓ U j := inf_le_right
    apply ((hw i).bijective (h.trans inf_le_left) (h.trans inf_le_left)).injective
    change rO (leTi T i j) _ • restrictModule (h.trans inf_le_left) (w i) =
      (rO h (c.u i j) * rO (leTj T i j) _) • restrictModule (h.trans inf_le_left) (w i)
    rw [frameCoordinate_restrict, coordinate_smul_frame, mul_comm, mul_smul,
      ← frameTransition c w ht i j h, frameCoordinate_restrict, coordinate_smul_frame,
      restrictModule_comp, restrictModule_comp]

private def frameCoefficientsAddHom (T : X.Opens) : Γ(M, T) →+ Γ(glueOfCocycle c, T) where
  toFun := frameCoefficients c w hw ht T
  map_zero' := by
    apply glue_ext c
    intro i
    change frameCoordinate w hw i inf_le_right (restrictModule inf_le_left (0 : Γ(M, T))) = _
    rw [show restrictModule inf_le_left (0 : Γ(M, T)) = 0 from map_zero _, map_zero, map_zero]
  map_add' x y := by
    apply glue_ext c
    intro i
    rw [map_add]
    change frameCoordinate w hw i inf_le_right (restrictModule inf_le_left (x + y)) =
      frameCoordinate w hw i inf_le_right (restrictModule inf_le_left x) +
        frameCoordinate w hw i inf_le_right (restrictModule inf_le_left y)
    rw [show restrictModule inf_le_left (x + y) =
      restrictModule inf_le_left x + restrictModule inf_le_left y from map_add _ _ _, map_add]

private def frameCoefficientHom : M ⟶ glueOfCocycle c :=
  ⟨PresheafOfModules.homMk
    { app := fun T => AddCommGrpCat.ofHom (frameCoefficientsAddHom c w hw ht T.unop)
      naturality := by
        intro A B q
        ext s
        change Γ(M, A.unop) at s
        apply glue_ext c
        intro i
        change frameCoordinate w hw i inf_le_right
          (restrictModule inf_le_left (restrictModule q.unop.le s)) =
          rO (inf_le_inf_right (U i) q.unop.le)
            (frameCoordinate w hw i inf_le_right (restrictModule inf_le_left s))
        rw [frameCoordinate_restrict, restrictModule_comp, restrictModule_comp] }
    (fun T r s => by
      change Γ(X, T.unop) at r
      change Γ(M, T.unop) at s
      apply glue_ext c
      intro i
      change frameCoordinate w hw i inf_le_right (restrictModule inf_le_left (r • s)) =
        rO inf_le_left r * frameCoordinate w hw i inf_le_right (restrictModule inf_le_left s)
      rw [restrictModule_smul, LinearEquiv.map_smul, smul_eq_mul])⟩

private theorem frameCoefficientHom_bijective (hU : ⨆ i, U i = ⊤) (T : X.Opens) :
    Function.Bijective ((frameCoefficientHom c w hw ht).app T) := by
  let V := fun i => T ⊓ U i
  have hV : T ≤ ⨆ i, V i := by
    rw [show (⨆ i, V i) = T ⊓ (⨆ i, U i) from (inf_iSup_eq _ _).symm, hU, inf_top_eq]
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf, M.isSheaf⟩
  constructor
  · intro x y h
    apply F.eq_of_locally_eq' V T (fun _ => homOfLE inf_le_left) hV
    intro i
    have e := congrArg (glueComponent c T i) h
    change frameCoordinate w hw i inf_le_right (restrictModule inf_le_left x) =
      frameCoordinate w hw i inf_le_right (restrictModule inf_le_left y) at e
    exact (frameCoordinate w hw i inf_le_right).injective e
  · intro x
    let f (i : ι) : Γ(M, V i) := glueComponent c T i x • restrictModule inf_le_right (w i)
    have hf : TopCat.Presheaf.IsCompatible M.presheaf V f := by
      intro i j
      let h : V i ⊓ V j ≤ T ⊓ (U i ⊓ U j) := le_inf
        (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
      have hx := congrArg (rO h) (glueComponent_transition c T i j x)
      rw [map_mul, rO_rO, rO_rO, rO_rO] at hx
      let q : V i ⊓ V j ≤ U i ⊓ U j := h.trans inf_le_right
      change restrictModule inf_le_left (f i) = restrictModule inf_le_right (f j)
      dsimp only [f]
      rw [restrictModule_smul, restrictModule_smul, restrictModule_comp, restrictModule_comp,
        frameTransition c w ht i j q, smul_smul, mul_comm, ← hx]
    obtain ⟨s, hs, _⟩ := F.existsUnique_gluing' V T (fun _ => homOfLE inf_le_left) hV f hf
    refine ⟨s, glue_ext c fun i => ?_⟩
    change frameCoordinate w hw i inf_le_right (restrictModule inf_le_left s) =
      glueComponent c T i x
    have e := hs i
    change restrictModule inf_le_left s = f i at e
    rw [e]
    exact (frameCoordinate w hw i inf_le_right).apply_symm_apply (glueComponent c T i x)

/-- A sheaf with local frames and the specified transition cocycle is
isomorphic to the sheaf glued from that cocycle. -/
def frameCocycleGlueIso (hU : ⨆ i, U i = ⊤) : glueOfCocycle c ≅ M := by
  let α := frameCoefficientHom c w hw ht
  haveI : IsIso α := Hom.isIso_iff_isIso_app.mpr fun T =>
    (ConcreteCategory.isIso_iff_bijective _).mpr (frameCoefficientHom_bijective c w hw ht hU T)
  exact (asIso α).symm

/-- The restriction of the comparison to a cover member is its corresponding
coefficient times the prescribed frame. -/
theorem frameCocycleGlueIso_hom_app_restrict (hU : ⨆ i, U i = ⊤)
    (T : X.Opens) (x : Γ(glueOfCocycle c, T)) (i : ι) :
    M.presheaf.map (homOfLE (inf_le_left : T ⊓ U i ≤ T)).op
        ((frameCocycleGlueIso c w hw ht hU).hom.app T x) =
      glueComponent c T i x • M.presheaf.map (homOfLE (inf_le_right : T ⊓ U i ≤ U i)).op (w i) := by
  let e := frameCocycleGlueIso c w hw ht hU
  have h : (e.hom.app T ≫ e.inv.app T) x = x := by
    rw [← Hom.comp_app, e.hom_inv_id, Hom.id_app]
    rfl
  have he := congrArg (glueComponent c T i) h
  change frameCoordinate w hw i inf_le_right
    (restrictModule inf_le_left (e.hom.app T x)) = glueComponent c T i x at he
  change restrictModule inf_le_left (e.hom.app T x) =
    glueComponent c T i x • restrictModule inf_le_right (w i)
  rw [← he, coordinate_smul_frame]

@[simp]
theorem frameCocycleGlueIso_hom_app_glueFrame (hU : ⨆ i, U i = ⊤) (i : ι) :
    (frameCocycleGlueIso c w hw ht hU).hom.app (U i) (glueFrame c i) = w i := by
  have h := frameCocycleGlueIso_hom_app_restrict c w hw ht hU (U i) (glueFrame c i) i
  rw [glueComponent_glueFrame_self, one_smul] at h
  change restrictModule inf_le_left
    ((frameCocycleGlueIso c w hw ht hU).hom.app (U i) (glueFrame c i)) =
      restrictModule inf_le_right (w i) at h
  have hh := congrArg (restrictModule (le_inf le_rfl le_rfl : U i ≤ U i ⊓ U i)) h
  rwa [restrictModule_comp, restrictModule_comp, restrictModule_refl, restrictModule_refl] at hh

end QtSelection.Geometry.Canonical
