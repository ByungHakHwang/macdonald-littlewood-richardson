import QtSelection.Geometry.Canonical.SchemeModuleNativeStalk
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Literal module stalks of a direct image under a closed immersion
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules) (x : X)

local notation "Q" => Functor.obj (Scheme.Modules.pushforward f) M

private theorem schemeModulePushforwardStalkGerm (V : Y.Opens) (hV : f x ∈ V) (b : Γ(Q, V)) :
    M.presheaf.stalkPushforward Ab f.base x ((Q).presheaf.germ V (f x) hV b) =
      M.presheaf.germ (f ⁻¹ᵁ V) x hV b :=
  ConcreteCategory.congr_hom (TopCat.Presheaf.stalkPushforward_germ Ab f.base M.presheaf V x hV) b

/-- The comparison of the literal pushed-forward stalk with the source
stalk respects the scalar action of the target's local ring. -/
def schemeModulePushforwardStalkMap :
    schemeModuleStalk Q (f x) ⟶
      (ModuleCat.restrictScalars (f.stalkMap x).hom).obj (schemeModuleStalk M x) := by
  let S := Y.presheaf.stalk (f x)
  let V₀ := (ModuleCat.restrictScalars (f.stalkMap x).hom).obj (schemeModuleStalk M x)
  let μ : schemeModuleStalk Q (f x) →+ V₀ := (M.presheaf.stalkPushforward Ab f.base x).hom
  let l : schemeModuleStalk Q (f x) →ₗ[S] V₀ := {
    __ := μ
    map_smul' := by
      intro r m
      obtain ⟨U, hU, a, ha⟩ := Y.presheaf.exists_germ_eq r
      obtain ⟨V, hVU, hV, b, hb⟩ := (Q).presheaf.exists_le_germ_eq m hU
      let b' : Γ(M, f ⁻¹ᵁ V) := b
      let t := Y.presheaf.map (homOfLE hVU).op a
      have ht : Y.presheaf.germ V (f x) hV t = r :=
        (Y.presheaf.germ_res_apply (homOfLE hVU) (f x) hV a).trans ha
      have hμ (c : Γ(Q, V)) : μ ((Q).presheaf.germ V (f x) hV c) =
          M.presheaf.germ (f ⁻¹ᵁ V) x hV c := schemeModulePushforwardStalkGerm f M x V hV c
      change μ (r • m) = (f.stalkMap x r) • (show schemeModuleStalk M x from μ m)
      calc
        μ (r • m) = μ ((Q).presheaf.germ V (f x) hV (t • b)) :=
          congrArg μ (((schemeModuleStalk_germ_smul Q (f x) V hV t b).trans
            (congrArg₂ (· • ·) ht hb)).symm)
        _ = M.presheaf.germ (f ⁻¹ᵁ V) x hV ((f.app V t) • b') := hμ _
        _ = (f.stalkMap x (Y.presheaf.germ V (f x) hV t)) •
            (show schemeModuleStalk M x from M.presheaf.germ (f ⁻¹ᵁ V) x hV b') := by
          rw [f.germ_stalkMap_apply]
          exact schemeModuleStalk_germ_smul M x (f ⁻¹ᵁ V) hV ((f.app V) t) b'
        _ = _ := congrArg₂ (· • ·) (congrArg (f.stalkMap x) ht)
          ((hμ b).symm.trans (congrArg μ hb)) }
  let l' := ModuleCat.ofHom l
  exact l'

@[simp]
theorem schemeModulePushforwardStalkMap_germ (V : Y.Opens) (hV : f x ∈ V) (b : Γ(Q, V)) :
    schemeModulePushforwardStalkMap f M x ((Q).presheaf.germ V (f x) hV b) =
      M.presheaf.germ (f ⁻¹ᵁ V) x hV b :=
  schemeModulePushforwardStalkGerm f M x V hV b

/-- The stalk of the direct image along a closed immersion at a point
of its image is the source stalk with its specified restricted scalars. -/
def closedImmersionModulePushforwardStalkIso [IsClosedImmersion f] :
    schemeModuleStalk Q (f x) ≅
      (ModuleCat.restrictScalars (f.stalkMap x).hom).obj (schemeModuleStalk M x) := by
  have h : IsIso (M.presheaf.stalkPushforward Ab f.base x) :=
    TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing Ab
      f.isClosedEmbedding.isEmbedding.isInducing M.presheaf x
  have : IsIso (schemeModulePushforwardStalkMap f M x) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (ConcreteCategory.bijective_of_isIso (M.presheaf.stalkPushforward Ab f.base x))
  exact asIso (schemeModulePushforwardStalkMap f M x)

/-- A stalk of a closed direct image is zero away from the image of the
closed immersion. -/
theorem closedImmersionModulePushforwardStalk_isZero [IsClosedImmersion f]
    (y : Y) (hy : y ∉ Set.range f) : Limits.IsZero (schemeModuleStalk Q y) := by
  let V : Y.Opens := ⟨(Set.range f)ᶜ, f.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hz (m : schemeModuleStalk Q y) : m = 0 := by
    obtain ⟨U, hU, b, hb⟩ := (Q).presheaf.exists_germ_eq m
    let W := U ⊓ V
    have hyW : y ∈ W := ⟨hU, hy⟩
    let i : W ⟶ U := homOfLE inf_le_left
    let c := (Q).presheaf.map i.op b
    have hPre : f ⁻¹ᵁ W = ⊥ := by
      apply bot_unique
      intro a ha
      change f a ∈ U ⊓ V at ha
      exact ha.2 ⟨a, rfl⟩
    let F := (SheafOfModules.toSheaf X.ringCatSheaf).obj M
    let U' := F.obj.obj (op (f ⁻¹ᵁ W))
    have ht : Limits.IsTerminal U' := TopCat.Sheaf.isTerminalOfEqEmpty F hPre
    have hZero : Limits.IsZero U' :=
      (Limits.isZero_zero AddCommGrpCat).of_iso ((Limits.isZero_zero AddCommGrpCat).isoIsTerminal ht).symm
    have hc : c = 0 := by
      exact ConcreteCategory.congr_hom ((Limits.IsZero.iff_id_eq_zero U').mp hZero) c
    calc
      m = (Q).presheaf.germ U y hU b := hb.symm
      _ = (Q).presheaf.germ W y hyW c := ((Q).presheaf.germ_res_apply i y hyW b).symm
      _ = 0 := by
        rw [hc]
        exact map_zero ((Q).presheaf.germ W y hyW).hom
  let : Subsingleton (schemeModuleStalk Q y) := ⟨fun m n ↦ (hz m).trans (hz n).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

end QtSelection.Geometry.Canonical
