import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Relative cotangent sheaf over an affine base
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

variable (S : Type u) [CommRing S] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of S))

/-- The affine base algebra acts on all the section rings. -/
def affineBaseSections : (Functor.const X.Opensᵒᵖ).obj (CommRingCat.of S) ⟶ X.presheaf where
  app U := (Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop ≫ X.presheaf.map U.unop.leTop.op
  naturality U V h := by
    simp only [Functor.const_obj_map]
    rw [Category.assoc, Category.assoc, ← X.presheaf.map_comp]
    rfl

/-- Relative differentials on section rings, with the canonical restrictions
induced by the universal derivations. -/
def relativeCotangentPresheaf : X.PresheafOfModules :=
  PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' (affineBaseSections S f)

end QtSelection.Geometry.Canonical
