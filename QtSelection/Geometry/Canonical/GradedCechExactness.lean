module

public import QtSelection.Geometry.Canonical.GradedFractionExactness

/-!
# Degreewise exactness of graded Čech cochains

Each cochain is a family of fraction sections indexed by increasing coordinate
tuples. The section maps act independently on the entries of this family.
-/

public section

noncomputable section

namespace ProjSpaceCech.GradedModule.Hom

universe u

variable {R : Type u} [CommRing R] {n : ℕ}
  {D₁ D₂ D₃ : GradedModule R n}

attribute [local instance] GradedModule.acg GradedModule.modR
  GradedModule.sec.instAddCommGroup GradedModule.sec.instModule

@[simp]
theorem cochainMap_apply (f : D₁.Hom D₂) {i : ℕ}
    (x : D₁.cochain i) (s : Idx n i) :
    f.cochainMap i x s = f.secMap (Idx.img n s) (x s) := rfl

@[simp]
theorem cochainMap_comp (g : D₂.Hom D₃) (f : D₁.Hom D₂) (i : ℕ) :
    (g.comp f).cochainMap i = (g.cochainMap i).comp (f.cochainMap i) := by
  apply LinearMap.ext
  intro x
  funext s
  exact DFunLike.congr_fun (secMap_comp g f (Idx.img n s)) (x s)

end ProjSpaceCech.GradedModule.Hom
