import QtSelection.Geometry.Replication.AffinePointGluing
import QtSelection.Geometry.MonomialChart.Atlas.Hilbert

/-!
# Morphisms specified by operations on affine families

Via affine representability, natural operations on the functors of embedded
affine families induce morphisms of the plane Hilbert schemes.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u

variable {S : Type u} [CommRing S] {n m l : ℕ} {X Y Z : Scheme.{u}}
variable {π : X ⟶ Spec (CommRingCat.of S)} {ρ : Y ⟶ Spec (CommRingCat.of S)}
variable {σ : Z ⟶ Spec (CommRingCat.of S)}

private abbrev familyPointTransform
    (i : affineFamilyFunctor S n ≅ affinePointFunctor π)
    (j : affineFamilyFunctor S m ≅ affinePointFunctor ρ)
    (η : affineFamilyFunctor S n ⟶ affineFamilyFunctor S m) :
    affinePointFunctor π ⟶ affinePointFunctor ρ :=
  i.inv ≫ η ≫ j.hom

private theorem familyPointTransform_apply
    (i : affineFamilyFunctor S n ≅ affinePointFunctor π)
    (j : affineFamilyFunctor S m ≅ affinePointFunctor ρ)
    (η : affineFamilyFunctor S n ⟶ affineFamilyFunctor S m) (A : CommAlgCat.{u} S)
    (F : (affineFamilyFunctor S n).obj A) :
    (i.hom.app A F).val ≫ affinePointTransformMorphism (familyPointTransform i j η) =
      (j.hom.app A (η.app A F)).val := by
  rw [comp_affinePointTransformMorphism _ _ (i.hom.app A F).property]
  change (j.hom.app A (η.app A (i.inv.app A (i.hom.app A F)))).val = _
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app i.hom_inv_id A) F
  change i.inv.app A (i.hom.app A F) = F at h
  rw [h]

private theorem familyPointTransform_id
    (i : affineFamilyFunctor S n ≅ affinePointFunctor π) :
    affinePointTransformMorphism (familyPointTransform i i (𝟙 (affineFamilyFunctor S n))) = 𝟙 X := by
  simp [familyPointTransform]

private theorem familyPointTransform_comp
    (i : affineFamilyFunctor S n ≅ affinePointFunctor π)
    (j : affineFamilyFunctor S m ≅ affinePointFunctor ρ)
    (k : affineFamilyFunctor S l ≅ affinePointFunctor σ)
    (η : affineFamilyFunctor S n ⟶ affineFamilyFunctor S m)
    (θ : affineFamilyFunctor S m ⟶ affineFamilyFunctor S l) :
    affinePointTransformMorphism (familyPointTransform i k (η ≫ θ)) =
      affinePointTransformMorphism (familyPointTransform i j η) ≫
        affinePointTransformMorphism (familyPointTransform j k θ) := by
  rw [← affinePointTransformMorphism_comp]
  congr 1
  simp [familyPointTransform, Category.assoc]

/-- A natural operation on affine families induces a morphism of Hilbert schemes. -/
def affineFamilyTransformMorphism (η : affineFamilyFunctor S n ⟶ affineFamilyFunctor S m) :
    hilbertScheme S n ⟶ hilbertScheme S m :=
  affinePointTransformMorphism
    (familyPointTransform (hilbertFamilyNaturalIso S n) (hilbertFamilyNaturalIso S m) η)

@[simp] theorem affineFamilyTransformMorphism_id :
    affineFamilyTransformMorphism (𝟙 (affineFamilyFunctor S n)) = 𝟙 (hilbertScheme S n) :=
  familyPointTransform_id _

/-- A natural operation on positive-length families as a morphism of Ferrers atlases. -/
def affineFamilyTransformFerrersMorphism (hn : 0 < n) (hm : 0 < m)
    (η : affineFamilyFunctor S n ⟶ affineFamilyFunctor S m) :
    ferrersScheme S hn ⟶ ferrersScheme S hm :=
  affinePointTransformMorphism
    (familyPointTransform (affineFamilyNaturalIso S hn) (affineFamilyNaturalIso S hm) η)

theorem affineFamilyTransformFerrersMorphism_over_base (hn : 0 < n) (hm : 0 < m)
    (η : affineFamilyFunctor S n ⟶ affineFamilyFunctor S m) :
    affineFamilyTransformFerrersMorphism hn hm η ≫ ferrersToBase S hm = ferrersToBase S hn :=
  affinePointTransformMorphism_over_base _

/-- Apply the map of Ferrers atlases to the classifying morphism of a family. -/
theorem affineFamilyTransformFerrersMorphism_apply (hn : 0 < n) (hm : 0 < m)
    (η : affineFamilyFunctor S n ⟶ affineFamilyFunctor S m)
    {A : Type u} [CommRing A] [Algebra S A] (F : AffineFamily PlaneVar A n) :
    familyToFerrers (S := S) hn F ≫ affineFamilyTransformFerrersMorphism hn hm η =
      familyToFerrers (S := S) hm (η.app (CommAlgCat.of S A) F) :=
  familyPointTransform_apply _ _ η (CommAlgCat.of S A) F

@[simp] theorem affineFamilyTransformFerrersMorphism_id (hn : 0 < n) :
    affineFamilyTransformFerrersMorphism hn hn (𝟙 (affineFamilyFunctor S n)) = 𝟙 (ferrersScheme S hn) :=
  familyPointTransform_id _

theorem affineFamilyTransformFerrersMorphism_comp (hn : 0 < n) (hm : 0 < m) (hl : 0 < l)
    (η : affineFamilyFunctor S n ⟶ affineFamilyFunctor S m)
    (θ : affineFamilyFunctor S m ⟶ affineFamilyFunctor S l) :
    affineFamilyTransformFerrersMorphism hn hl (η ≫ θ) =
      affineFamilyTransformFerrersMorphism hn hm η ≫ affineFamilyTransformFerrersMorphism hm hl θ :=
  familyPointTransform_comp _ _ _ η θ

end QtSelection.Geometry.MonomialChart.Atlas
