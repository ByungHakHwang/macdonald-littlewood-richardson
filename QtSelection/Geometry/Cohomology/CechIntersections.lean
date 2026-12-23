module

public import QtSelection.Upstream.Stacks.CechComplex
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.CategoryTheory.Limits.Lattice

/-!
# Čech complexes under reindexing of intersections

Pullback of opens preserves their finite intersections. The comparison at
each Čech degree reindexes sections along those intersection equalities.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.CategoryTheory.CechComplex

namespace QtSelection.Geometry.Cohomology

universe u v u₁ v₁ u₂ v₂ w

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
variable {D : Type u₁} [Category.{v₁} D] [Quiver.IsThin D] [HasFiniteProducts D]
variable {A : Type u₂} [Category.{v₂} A] [Preadditive A] [HasProducts.{w} A]
variable {ι : Type w} (U : ι → C) (F : C ⥤ D) (P : Dᵒᵖ ⥤ A)
variable (hInter : ∀ {m : ℕ} (x : Fin m → ι), inter (F.obj ∘ U) x = F.obj (inter U x))

/-- The product of the section isomorphisms along each intersection equality. -/
def cechIntersectionsProductIso (n : ℕ) :
    ((cechComplexFunctor U).obj (F.op ⋙ P)).X n ≅
      ((cechComplexFunctor (F.obj ∘ U)).obj P).X n :=
  Pi.mapIso (fun x : Fin (n + 1) → ι ↦ P.mapIso (eqToIso (hInter x)).op)

omit [Quiver.IsThin D] in
/-- The components of the intersection comparison are single restrictions. -/
theorem cechIntersectionsProductIso_hom_comp_π (n : ℕ) (x : Fin (n + 1) → ι) :
    (cechIntersectionsProductIso U F P hInter n).hom ≫ π (F.obj ∘ U) P n x =
      π U (F.op ⋙ P) n x ≫ P.map (eqToHom (hInter x)).op := by
  exact Pi.mapIso_hom_π _ x

/-- A presheaf pulled back through a functor on opens has the expected Čech
complex when the functor carries the cover intersections to intersections. -/
def cechIntersectionsIso :
    (cechComplexFunctor U).obj (F.op ⋙ P) ≅
      (cechComplexFunctor (F.obj ∘ U)).obj P := by
  refine HomologicalComplex.Hom.isoOfComponents (cechIntersectionsProductIso U F P hInter) ?_
  intro i j hij
  obtain rfl : i + 1 = j := hij
  apply Stacks.CategoryTheory.CechComplex.hom_ext
  intro y
  simp only [Category.assoc, d_comp_π, Preadditive.comp_sum, Preadditive.comp_zsmul,
    cechIntersectionsProductIso_hom_comp_π]
  rw [← Category.assoc (((cechComplexFunctor U).obj (F.op ⋙ P)).d i (i + 1)),
    d_comp_π, Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  rw [Preadditive.zsmul_comp]
  congr 1
  rw [← Category.assoc, cechIntersectionsProductIso_hom_comp_π, Category.assoc,
    Functor.comp_map]
  simp only [Category.assoc, ← P.map_comp]
  exact congrArg (fun s ↦ π U (F.op ⋙ P) i (y ∘ a.succAbove) ≫ P.map s)
    (Subsingleton.elim _ _)

open TopologicalSpace in
/-- A continuous map preserves the finite intersections in Čech tuples. -/
theorem inter_preimage_eq {X Y : TopCat} (f : Y ⟶ X) {ι : Type w}
    (U : ι → Opens X) {m : ℕ} (x : Fin m → ι) :
    inter ((Opens.map f).obj ∘ U) x = (Opens.map f).obj (inter U x) := by
  apply SetLike.coe_injective
  simp only [inter_eq_iInf, Opens.coe_iInf, Function.comp_apply, Opens.map_coe]
  exact Set.preimage_iInter.symm

open TopologicalSpace in
/-- The Čech complex of the preimage cover identifies with the Čech
complex of the pushforward presheaf for the original cover. -/
def cechPreimageIso {X Y : TopCat} (f : Y ⟶ X) {ι : Type w}
    (U : ι → Opens X) (P : (Opens Y)ᵒᵖ ⥤ A) :
    (cechComplexFunctor U).obj ((Opens.map f).op ⋙ P) ≅
      (cechComplexFunctor ((Opens.map f).obj ∘ U)).obj P :=
  cechIntersectionsIso U (Opens.map f) P (inter_preimage_eq f U)

end QtSelection.Geometry.Cohomology
