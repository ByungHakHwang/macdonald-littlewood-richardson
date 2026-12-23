module

public import QtSelection.Upstream.Stacks.CechComplex
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Čech complexes under additive functors preserving finite products
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.CategoryTheory.CechComplex

namespace QtSelection.Geometry.Cohomology

universe u v u₁ v₁ u₂ v₂ w

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [HasProducts.{w} A]
variable {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasProducts.{w} B]
variable {ι : Type w} [Finite ι] (U : ι → C) (P : Cᵒᵖ ⥤ A)
variable (G : A ⥤ B) [G.Additive] [PreservesFiniteProducts G]

/-- The degreewise product comparison for a finite Čech cover. -/
def cechMapProductIso (n : ℕ) :
    G.obj (((cechComplexFunctor U).obj P).X n) ≅
      ((cechComplexFunctor U).obj (P ⋙ G)).X n :=
  PreservesProduct.iso G (fun x : Fin (n + 1) → ι ↦ P.obj (op (inter U x)))

omit [G.Additive] in
theorem cechMapProductIso_hom_comp_π (n : ℕ) (x : Fin (n + 1) → ι) :
    (cechMapProductIso U P G n).hom ≫ π U (P ⋙ G) n x = G.map (π U P n x) := by
  exact piComparison_comp_π G _ x

/-- Applying the functor to the Čech complex agrees with taking the Čech
complex of the resulting presheaf. -/
def mapFiniteCechComplexIso :
    (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj ((cechComplexFunctor U).obj P) ≅
      (cechComplexFunctor U).obj (P ⋙ G) := by
  refine HomologicalComplex.Hom.isoOfComponents (cechMapProductIso U P G) ?_
  intro i j hij
  obtain rfl : i + 1 = j := hij
  apply Stacks.CategoryTheory.CechComplex.hom_ext
  intro y
  change ((cechMapProductIso U P G i).hom ≫ ((cechComplexFunctor U).obj (P ⋙ G)).d i (i + 1)) ≫
      π U (P ⋙ G) (i + 1) y =
    (G.map (((cechComplexFunctor U).obj P).d i (i + 1)) ≫ (cechMapProductIso U P G (i + 1)).hom) ≫
      π U (P ⋙ G) (i + 1) y
  rw [Category.assoc, Category.assoc, cechMapProductIso_hom_comp_π, ← G.map_comp, d_comp_π, d_comp_π]
  simp only [Preadditive.comp_sum, Preadditive.comp_zsmul, ← Category.assoc,
    cechMapProductIso_hom_comp_π, Functor.comp_map, G.map_sum, G.map_zsmul, G.map_comp]

/-- An exact additive functor preserving finite products carries Čech
homology to the homology of the changed Čech complex. -/
def mapFiniteCechHomologyIso [CategoryWithHomology A] [CategoryWithHomology B]
    [G.PreservesHomology] (n : ℕ) :
    ((cechComplexFunctor U).obj (P ⋙ G)).homology n ≅
      G.obj (((cechComplexFunctor U).obj P).homology n) := by
  let K := (cechComplexFunctor U).obj P
  let H := HomologicalComplex.homologyFunctor B (ComplexShape.up ℕ) n
  refine H.mapIso (mapFiniteCechComplexIso U P G).symm ≪≫ ?_
  exact (K.sc n).mapHomologyIso G

end QtSelection.Geometry.Cohomology
