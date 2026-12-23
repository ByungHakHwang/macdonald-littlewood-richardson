module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

/-!
# Quasi-coherence of the structure module
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace QtSelection.Geometry.Cohomology

universe u v

open SheafOfModules in
private def unitFreePresentation {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (unit R).Presentation := by
  let g : free (R := R) PUnit.{u + 1} ⟶ unit R :=
    Cofan.IsColimit.desc (isColimitFreeCofan PUnit.{u + 1}) (fun _ ↦ 𝟙 _)
  have hι : ιFree (R := R) PUnit.unit ≫ g = 𝟙 _ := by
    exact Cofan.IsColimit.fac (isColimitFreeCofan PUnit.{u + 1}) _ PUnit.unit
  have hg : g ≫ ιFree PUnit.unit = 𝟙 _ := by
    apply Cofan.IsColimit.hom_ext (isColimitFreeCofan PUnit.{u + 1})
    intro i
    cases i
    change ιFree PUnit.unit ≫ (g ≫ ιFree PUnit.unit) = ιFree PUnit.unit ≫ 𝟙 _
    rw [← Category.assoc, hι, Category.id_comp, Category.comp_id]
  let f : free (R := R) PEmpty.{u + 1} ⟶ free (R := R) PUnit.{u + 1} := 0
  let e : f ≫ g = 0 := by simp [f]
  refine presentationOfIsCokernelFree f g e (Cofork.IsColimit.mk _
    (fun s ↦ ιFree PUnit.unit ≫ s.π) ?_ ?_)
  · intro s
    change g ≫ (ιFree PUnit.unit ≫ s.π) = s.π
    rw [← Category.assoc, hg, Category.id_comp]
  · intro s m hm
    change g ≫ m = s.π at hm
    rw [← hm, ← Category.assoc, hι]
    exact (Category.id_comp m).symm

/-- The structure sheaf is quasi-coherent as a module over itself. -/
theorem structureUnit_isQuasicoherent (X : Scheme.{u}) :
    (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent := by
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let U : PUnit.{u + 1} → X.Opens := fun _ ↦ ⊤
  let q : M.QuasicoherentData := {
    I := PUnit.{u + 1}
    X := U
    coversTop := (Opens.coversTop_iff (↥X) U).2 (by simp [U, IsOpenCover])
    presentation := fun _ ↦ unitFreePresentation (X.ringCatSheaf.over (⊤ : X.Opens))
  }
  exact q.isQuasicoherent

end QtSelection.Geometry.Cohomology
