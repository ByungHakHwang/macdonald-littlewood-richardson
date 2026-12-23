import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# Base change of a labelled product
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Canonical

universe u v w

variable {C : Type u} [Category.{v} C] {H H' : C} {L : Type w}
  [HasPullbacks C] [HasProductsOfShape L (Over H)] [HasProductsOfShape L (Over H')]
  (j : H' ⟶ H) (Z : Over H) {D : L → Over H'} (c : Fan D) (hc : IsLimit c)
  (e : ∀ l : L, (Over.pullback j).obj Z ≅ D l)

/-- A labelled product pulls back to a product of the corresponding factors. -/
def labelledOverProductBaseChangeIso :
    (Over.pullback j).obj (∏ᶜ fun _ : L ↦ Z) ≅ c.pt :=
  PreservesProduct.iso (Over.pullback j) (fun _ : L ↦ Z) ≪≫
    Pi.mapIso e ≪≫ (limit.isLimit (Discrete.functor D)).conePointUniqueUpToIso hc

/-- The base-change comparison is the factor comparison on each projection. -/
@[reassoc]
theorem labelledOverProductBaseChangeIso_hom_proj (l : L) :
    (labelledOverProductBaseChangeIso j Z c hc e).hom ≫ c.proj l =
      (Over.pullback j).map (Pi.π (fun _ : L ↦ Z) l) ≫ (e l).hom := by
  have hproj : ((limit.isLimit (Discrete.functor D)).conePointUniqueUpToIso hc).hom ≫
      c.proj l = Pi.π D l :=
    IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit (Discrete.functor D)) hc (Discrete.mk l)
  simp only [labelledOverProductBaseChangeIso, Iso.trans_hom, Category.assoc, hproj,
    Pi.mapIso_hom_π]
  rw [← Category.assoc, PreservesProduct.iso_hom, piComparison_comp_π]

end QtSelection.Geometry.Canonical
