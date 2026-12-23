import QtSelection.Geometry.Canonical.ModuleMorphismGluing
import QtSelection.Upstream.NYLL.SchemeTheory.Modules.Frames.Frames

/-!
# Sheaf morphisms specified by images of local frames
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules

namespace QtSelection.Geometry.Canonical

universe u v

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {M N : X.Modules} {U : X.Opens}

private abbrev res {V W : X.Opens} (h : V ≤ W) (s : Γ(M, W)) : Γ(M, V) :=
  M.presheaf.map (homOfLE h).op s

private theorem res_res {V W Z : X.Opens} (h : V ≤ W) (h' : W ≤ Z) (s : Γ(M, Z)) :
    res h (res h' s) = res (h.trans h') s := by
  rw [res, res, ← M.presheaf.map_comp_apply]
  rfl

private def localFrameCoefficient {s : Γ(M, U)} (hs : IsFrameOn s U)
    {W : X.Opens} (h : W ≤ U) : Γ(X, W) ≃ₗ[Γ(X, W)] Γ(M, W) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (res h s)) (hs h h)

private def localFrameSectionMap {s : Γ(M, U)} (hs : IsFrameOn s U)
    (t : Γ(N, U)) {W : X.Opens} (h : W ≤ U) : Γ(M, W) →ₗ[Γ(X, W)] Γ(N, W) :=
  (LinearMap.toSpanSingleton _ _ (res h t)).comp (localFrameCoefficient hs h).symm.toLinearMap

private theorem localFrameSectionMap_smul_frame {s : Γ(M, U)} (hs : IsFrameOn s U)
    (t : Γ(N, U)) {W : X.Opens} (h : W ≤ U) (c : Γ(X, W)) :
    localFrameSectionMap hs t h (c • res h s) = c • res h t := by
  change (localFrameCoefficient hs h).symm ((localFrameCoefficient hs h) c) • res h t = _
  rw [LinearEquiv.symm_apply_apply]

/-- The local sheaf morphism sending a given frame to a chosen section. -/
def moduleMorphismOverOfFrame {s : Γ(M, U)} (hs : IsFrameOn s U) (t : Γ(N, U)) :
    M.over U ⟶ N.over U := ⟨{
  app W := ModuleCat.ofHom (localFrameSectionMap hs t (leOfHom W.unop.hom))
  naturality {V W} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let g := leOfHom f.unop.left
    let hV := leOfHom V.unop.hom
    let hW := leOfHom W.unop.hom
    change localFrameSectionMap hs t hW (res g x) = res g (localFrameSectionMap hs t hV x)
    obtain ⟨c, rfl⟩ := (hs hV hV).2 x
    change localFrameSectionMap hs t hW (res g (c • res hV s)) =
      res g (localFrameSectionMap hs t hV (c • res hV s))
    rw [localFrameSectionMap_smul_frame, show res g (c • res hV s) =
      X.presheaf.map (homOfLE g).op c • res hW s by rw [res, M.map_smul, ← res, res_res],
      localFrameSectionMap_smul_frame]
    symm
    calc
      res g (c • res hV t) = X.presheaf.map (homOfLE g).op c • res g (res hV t) :=
        N.map_smul _ _ _
      _ = _ := by rw [res_res]
  }⟩

theorem moduleMorphismOverOfFrame_apply {s : Γ(M, U)} (hs : IsFrameOn s U) (t : Γ(N, U))
    {W : X.Opens} (h : W ≤ U) (c : Γ(X, W)) :
    moduleMorphismOverOnOpen U (moduleMorphismOverOfFrame hs t) h (c • res h s) =
      c • res h t :=
  localFrameSectionMap_smul_frame hs t h c

variable {ι : Type v} (V : ι → X.Opens) (hV : (⨆ i, V i) = ⊤)
  (s : ∀ i, Γ(M, V i)) (hs : ∀ i, IsFrameOn (s i) (V i))
  (t : ∀ i, Γ(N, V i))

private theorem moduleMorphismOverOfFrame_compat
    (a : ∀ i j, Γ(X, V i ⊓ V j))
    (ha : ∀ i j, res (inf_le_left : V i ⊓ V j ≤ V i) (s i) =
      a i j • res (inf_le_right : V i ⊓ V j ≤ V j) (s j))
    (ht : ∀ i j, res (inf_le_left : V i ⊓ V j ≤ V i) (t i) =
      a i j • res (inf_le_right : V i ⊓ V j ≤ V j) (t j))
    (i j : ι) {W : X.Opens} (hi : W ≤ V i) (hj : W ≤ V j) (x : M.val.obj (op W)) :
    moduleMorphismOverOnOpen (V i) (moduleMorphismOverOfFrame (hs i) (t i)) hi x =
      moduleMorphismOverOnOpen (V j) (moduleMorphismOverOfFrame (hs j) (t j)) hj x := by
  obtain ⟨c, rfl⟩ := (hs i hi hi).2 x
  change moduleMorphismOverOnOpen (V i) (moduleMorphismOverOfFrame (hs i) (t i)) hi
      (c • res hi (s i)) =
    moduleMorphismOverOnOpen (V j) (moduleMorphismOverOfFrame (hs j) (t j)) hj
      (c • res hi (s i))
  rw [moduleMorphismOverOfFrame_apply]
  let h := le_inf hi hj
  let b := X.presheaf.map (homOfLE h).op (a i j)
  have e {E : X.Modules} {z : ∀ i, Γ(E, V i)}
      (hz : res (inf_le_left : V i ⊓ V j ≤ V i) (z i) =
        a i j • res (inf_le_right : V i ⊓ V j ≤ V j) (z j)) :
      res hi (z i) = b • res hj (z j) := by
    rw [← res_res h inf_le_left, hz, res, E.map_smul, ← res, res_res]
  rw [e (ht i j), e (ha i j), ← mul_smul, ← mul_smul, moduleMorphismOverOfFrame_apply]

/-- Sections with the same transition law as a local frame define a
global morphism by specifying the images of the local frames. -/
def moduleMorphismOfFrameImages
    (a : ∀ i j, Γ(X, V i ⊓ V j))
    (ha : ∀ i j, res (inf_le_left : V i ⊓ V j ≤ V i) (s i) =
      a i j • res (inf_le_right : V i ⊓ V j ≤ V j) (s j))
    (ht : ∀ i j, res (inf_le_left : V i ⊓ V j ≤ V i) (t i) =
      a i j • res (inf_le_right : V i ⊓ V j ≤ V j) (t j)) :
    M ⟶ N :=
  moduleMorphismGluingOver V hV (fun i ↦ moduleMorphismOverOfFrame (hs i) (t i))
    (moduleMorphismOverOfFrame_compat V s hs t a ha ht)

theorem moduleMorphismOfFrameImages_apply
    (a : ∀ i j, Γ(X, V i ⊓ V j))
    (ha : ∀ i j, res (inf_le_left : V i ⊓ V j ≤ V i) (s i) =
      a i j • res (inf_le_right : V i ⊓ V j ≤ V j) (s j))
    (ht : ∀ i j, res (inf_le_left : V i ⊓ V j ≤ V i) (t i) =
      a i j • res (inf_le_right : V i ⊓ V j ≤ V j) (t j)) (i : ι) :
    (moduleMorphismOfFrameImages V hV s hs t a ha ht).val.app (op (V i)) (s i) = t i := by
  rw [moduleMorphismOfFrameImages, moduleMorphismGluingOver_apply _ _ _ _ i le_rfl]
  have e {E : X.Modules} (w : Γ(E, V i)) : res (le_refl (V i)) w = w := by simp [res]
  simpa only [e, one_smul] using
    moduleMorphismOverOfFrame_apply (hs i) (t i) (le_refl (V i)) (1 : Γ(X, V i))

end QtSelection.Geometry.Canonical
