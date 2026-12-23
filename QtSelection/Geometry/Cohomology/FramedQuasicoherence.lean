import QtSelection.Upstream.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycle
import Mathlib.AlgebraicGeometry.Modules.Tilde

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

namespace QtSelection.Geometry.Cohomology

universe u

variable {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}

private def frameSections (s : Γ(M, U)) : (M.over U).sections :=
  PresheafOfModules.sectionsMk
    (fun W : (Over U)ᵒᵖ ↦ M.presheaf.map W.unop.hom.op s)
    (fun {W V} g ↦ by
      change M.presheaf.map g.unop.left.op (M.presheaf.map W.unop.hom.op s) =
        M.presheaf.map V.unop.hom.op s
      exact congrArg (fun f : M.presheaf.obj (op U) ⟶ M.presheaf.obj (op V.unop.left) ↦ f s) <|
        (M.presheaf.map_comp W.unop.hom.op g.unop.left.op).symm.trans <|
          congrArg M.presheaf.map (Subsingleton.elim _ _))

/-- A frame on an open identifies the sheaf over that open with its structure module. -/
def frameOverIso (s : Γ(M, U)) (hs : IsFrameOn s U) :
    SheafOfModules.unit (X.ringCatSheaf.over U) ≅ M.over U := by
  let f := (M.over U).unitHomEquiv.symm (frameSections s)
  have hApp (W : (Over U)ᵒᵖ) : IsIso (f.val.app W) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (fun a : Γ(X, W.unop.left) ↦
      a • M.presheaf.map W.unop.hom.op s)
    exact hs (leOfHom W.unop.hom) (leOfHom W.unop.hom)
  exact (SheafOfModules.fullyFaithfulForget (X.ringCatSheaf.over U)).preimageIso <|
    PresheafOfModules.isoMk
      (M₁ := (SheafOfModules.unit (X.ringCatSheaf.over U)).val) (M₂ := (M.over U).val)
      (fun W ↦ @asIso _ _ _ _ (f.val.app W) (hApp W))
      (fun {Y Z} g ↦ f.val.naturality g)

private def framePresentation (s : Γ(M, U)) (hs : IsFrameOn s U) : (M.over U).Presentation := by
  let S := X.ringCatSheaf.over U
  let e : SheafOfModules.free (R := S) PUnit.{u+1} ≅ M.over U :=
    coproductUniqueIso (fun _ : PUnit.{u+1} ↦ SheafOfModules.unit S) ≪≫ frameOverIso s hs
  let z : SheafOfModules.free (R := S) PEmpty.{u+1} ⟶ SheafOfModules.free (R := S) PUnit.{u+1} := 0
  have hz : z ≫ e.hom = 0 := zero_comp
  refine SheafOfModules.presentationOfIsCokernelFree z e.hom hz ?_
  exact CokernelCofork.IsColimit.ofπ' e.hom hz fun k _ ↦
    ⟨e.inv ≫ k, by simp⟩

/-- A native sheaf of modules with a frame on every open of a cover is quasi-coherent. -/
theorem isQuasicoherent_of_frameCover {ι : Type u} (V : ι → X.Opens) (hV : ⨆ i, V i = ⊤)
    (s : ∀ i, Γ(M, V i)) (hs : ∀ i, IsFrameOn (s i) (V i)) : M.IsQuasicoherent := by
  let q : M.QuasicoherentData := {
    I := ι
    X := V
    coversTop := by
      rw [Opens.coversTop_iff, IsOpenCover]
      exact hV
    presentation i := framePresentation (s i) (hs i)
  }
  exact q.isQuasicoherent

/-- The sheaf glued from a unit cocycle on an open cover is quasi-coherent. -/
theorem isQuasicoherent_glueOfCocycle {ι : Type u} {V : ι → X.Opens}
    (c : UnitCocycle V) (hV : ⨆ i, V i = ⊤) : (glueOfCocycle c).IsQuasicoherent :=
  isQuasicoherent_of_frameCover V hV (glueFrame c) (isFrameOn_glueFrame c)

end QtSelection.Geometry.Cohomology
