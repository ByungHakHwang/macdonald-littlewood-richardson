import QtSelection.Geometry.Cohomology.FiniteCechFunctor
import QtSelection.Geometry.Cohomology.IncreasingCechFunctor

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.CategoryTheory.CechComplex

namespace QtSelection.Geometry.Cohomology.IncreasingCech

universe u v u₁ v₁ u₂ v₂ w

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [HasProducts.{w} A]
variable {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasProducts.{w} B]
variable {ι : Type w} [Finite ι] [Preorder ι] (U : ι → C) (P : Cᵒᵖ ⥤ A)
variable (G : A ⥤ B) [G.Additive] [PreservesFiniteProducts G]

/-- Applying the functor to an increasing Čech term agrees with changing the coefficients. -/
def increasingMapProductIso (n : ℕ) :
    G.obj (term U P n) ≅ term U (P ⋙ G) n :=
  PreservesProduct.iso G (fun x : Index ι n ↦ P.obj (op (inter U x.val)))

omit [G.Additive] [Preadditive A] [Preadditive B] in
@[reassoc]
theorem increasingMapProductIso_hom_projection (n : ℕ) (x : Index ι n) :
    (increasingMapProductIso U P G n).hom ≫ projection U (P ⋙ G) x =
      G.map (projection U P x) := piComparison_comp_π G _ x

/-- Degreewise product coefficients commute with the alternating differential. -/
theorem increasingMapProductIso_comm (n : ℕ) :
    (increasingMapProductIso U P G n).hom ≫ differential U (P ⋙ G) n =
      G.map (differential U P n) ≫ (increasingMapProductIso U P G (n + 1)).hom := by
  apply Pi.hom_ext
  intro x
  change (((increasingMapProductIso U P G n).hom ≫ differential U (P ⋙ G) n) ≫
    projection U (P ⋙ G) x) =
      ((G.map (differential U P n) ≫ (increasingMapProductIso U P G (n + 1)).hom) ≫
        projection U (P ⋙ G) x)
  rw [Category.assoc, Category.assoc, increasingMapProductIso_hom_projection, ← G.map_comp,
    differential_projection, differential_projection]
  simp only [Preadditive.comp_sum, Preadditive.comp_zsmul, ← Category.assoc,
    increasingMapProductIso_hom_projection, G.map_sum, G.map_zsmul, G.map_comp]
  rfl

/-- An additive functor preserving finite products commutes with the increasing Čech complex. -/
def mapFiniteIncreasingCechComplexIso :
    (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj (complex U P) ≅
      complex U (P ⋙ G) := by
  refine HomologicalComplex.Hom.isoOfComponents (increasingMapProductIso U P G) ?_
  intro i j hij
  obtain rfl : i + 1 = j := hij
  simpa only [complex, CochainComplex.of_d, Functor.mapHomologicalComplex_obj_d] using
    increasingMapProductIso_comm U P G i

/-- Homology of the increasing Čech complex commutes with exact coefficient change. -/
def mapFiniteIncreasingCechHomologyIso [CategoryWithHomology A] [CategoryWithHomology B]
    [G.PreservesHomology] (n : ℕ) :
    (complex U (P ⋙ G)).homology n ≅ G.obj ((complex U P).homology n) := by
  let K := complex U P
  let H := HomologicalComplex.homologyFunctor B (ComplexShape.up ℕ) n
  refine H.mapIso (mapFiniteIncreasingCechComplexIso U P G).symm ≪≫ ?_
  exact (K.sc n).mapHomologyIso G

end QtSelection.Geometry.Cohomology.IncreasingCech
