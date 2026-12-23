import QtSelection.Geometry.Replication.AffinePointGluing
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Base change of the Ferrers Hilbert scheme

For a commutative coefficient algebra `T` over `S`, the affine points of the
base change from `S` to `T` classify the same embedded families as the
Ferrers scheme over `T`. This identification glues to an isomorphism.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u

set_option backward.isDefEq.respectTransparency false

variable (S T : Type u) [CommRing S] [CommRing T] [Algebra S T] {n : ℕ} (hn : 0 < n)

/-- The coefficient base change of the Ferrers scheme, as a scheme over `Spec T`. -/
abbrev ferrersSchemeBaseChange : Scheme.{u} :=
  pullback (ferrersToBase S hn) (Spec.algebraMap S T)

variable {A : Type u} [CommRing A] [Algebra T A]

private abbrev coefficientAlgebra (A : Type u) [CommRing A] [Algebra T A] : Algebra S A :=
  ((algebraMap T A).comp (algebraMap S T)).toAlgebra

private theorem coefficientAlgebra_spec :
    let _ : Algebra S A := coefficientAlgebra S T A
    Spec.algebraMap S A = Spec.algebraMap T A ≫ Spec.algebraMap S T := by
  change Spec.map (CommRingCat.ofHom ((algebraMap T A).comp (algebraMap S T))) = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp]

private abbrev baseChangeAffinePoint (A : Type u) [CommRing A] [Algebra T A] :=
  {f : Spec (CommRingCat.of A) ⟶ ferrersSchemeBaseChange S T hn //
    f ≫ pullback.snd (ferrersToBase S hn) (Spec.algebraMap S T) = Spec.algebraMap T A}

private def affineFamilyToBaseChange (F : AffineFamily PlaneVar A n) :
    baseChangeAffinePoint S T hn A := by
  let _ : Algebra S A := coefficientAlgebra S T A
  exact ⟨pullback.lift (familyToFerrers (S := S) hn F) (Spec.algebraMap T A)
      ((familyToFerrers_over_base hn F).trans (coefficientAlgebra_spec (A := A) S T)),
    pullback.lift_snd _ _ _⟩

private def baseChangeToAffineFamily (f : baseChangeAffinePoint S T hn A) :
    AffineFamily PlaneVar A n := by
  let _ : Algebra S A := coefficientAlgebra S T A
  refine (affineFamilyEquiv (S := S) hn).symm ⟨f.val ≫ pullback.fst _ _, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, f.property]
  exact (coefficientAlgebra_spec (A := A) S T).symm

private theorem affineFamilyToBaseChange_fst (F : AffineFamily PlaneVar A n) :
    let _ : Algebra S A := coefficientAlgebra S T A
    (affineFamilyToBaseChange S T hn F).val ≫ pullback.fst _ _ = familyToFerrers (S := S) hn F :=
  pullback.lift_fst _ _ _

private theorem baseChangeToAffineFamily_fst (f : baseChangeAffinePoint S T hn A) :
    let _ : Algebra S A := coefficientAlgebra S T A
    familyToFerrers (S := S) hn (baseChangeToAffineFamily S T hn f) = f.val ≫ pullback.fst _ _ := by
  let _ : Algebra S A := coefficientAlgebra S T A
  exact congrArg Subtype.val ((affineFamilyEquiv (S := S) hn).apply_symm_apply _)

private def affineFamilyBaseChangeEquiv :
    AffineFamily PlaneVar A n ≃ baseChangeAffinePoint S T hn A where
  toFun := affineFamilyToBaseChange S T hn
  invFun := baseChangeToAffineFamily S T hn
  left_inv F := by
    let _ : Algebra S A := coefficientAlgebra S T A
    apply familyToFerrers_injective (S := S) hn
    exact (baseChangeToAffineFamily_fst S T hn _).trans (affineFamilyToBaseChange_fst S T hn F)
  right_inv f := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact (affineFamilyToBaseChange_fst S T hn _).trans (baseChangeToAffineFamily_fst S T hn f)
    · exact (affineFamilyToBaseChange S T hn (baseChangeToAffineFamily S T hn f)).property.trans
        f.property.symm

private def baseChangeFamilyNaturalIso : affineFamilyFunctor T n ≅
    affinePointFunctor (pullback.snd (ferrersToBase S hn) (Spec.algebraMap S T)) :=
  NatIso.ofComponents (fun A ↦ equivEquivIso (affineFamilyBaseChangeEquiv S T hn (A := A))) (by
    intro A B f
    apply ConcreteCategory.hom_ext
    intro F
    let _ : Algebra S A := coefficientAlgebra S T A
    let _ : Algebra S B := coefficientAlgebra S T B
    let fS : A →ₐ[S] B :=
      { __ := f.hom.toRingHom
        commutes' s := f.hom.commutes (algebraMap S T s) }
    apply Subtype.ext
    change (affineFamilyToBaseChange S T hn (F.baseChange f.hom.toRingHom)).val =
      Spec.map (CommRingCat.ofHom f.hom.toRingHom) ≫ (affineFamilyToBaseChange S T hn F).val
    apply pullback.hom_ext
    · rw [Category.assoc, affineFamilyToBaseChange_fst, affineFamilyToBaseChange_fst]
      exact familyToFerrers_natural hn F fS
    · rw [Category.assoc, (affineFamilyToBaseChange S T hn F).property,
        (affineFamilyToBaseChange S T hn (F.baseChange f.hom.toRingHom)).property]
      exact (spec_algHom_comp_algebraMap f.hom).symm)

private def baseChangeAffinePointIso : affinePointFunctor (ferrersToBase T hn) ≅
    affinePointFunctor (pullback.snd (ferrersToBase S hn) (Spec.algebraMap S T)) :=
  (affineFamilyNaturalIso T hn).symm ≪≫ baseChangeFamilyNaturalIso S T hn

/-- The Ferrers scheme over `T` is the coefficient base change of the scheme over `S`. -/
def ferrersSchemeBaseChangeIso : ferrersScheme T hn ≅ ferrersSchemeBaseChange S T hn where
  hom := affinePointTransformMorphism (baseChangeAffinePointIso S T hn).hom
  inv := affinePointTransformMorphism (baseChangeAffinePointIso S T hn).inv
  hom_inv_id := by
    rw [← affinePointTransformMorphism_comp, Iso.hom_inv_id, affinePointTransformMorphism_id]
  inv_hom_id := by
    rw [← affinePointTransformMorphism_comp, Iso.inv_hom_id, affinePointTransformMorphism_id]

/-- The isomorphism preserves the structural morphism to the new coefficient base. -/
@[reassoc (attr := simp)]
theorem ferrersSchemeBaseChangeIso_hom_snd :
    (ferrersSchemeBaseChangeIso S T hn).hom ≫ pullback.snd _ _ = ferrersToBase T hn :=
  affinePointTransformMorphism_over_base _

private theorem familyToFerrers_comp_ferrersSchemeBaseChangeIso (F : AffineFamily PlaneVar A n) :
    familyToFerrers (S := T) hn F ≫ (ferrersSchemeBaseChangeIso S T hn).hom =
      (affineFamilyToBaseChange S T hn F).val := by
  change familyToFerrers (S := T) hn F ≫ affinePointTransformMorphism (baseChangeAffinePointIso S T hn).hom = _
  rw [comp_affinePointTransformMorphism _ _ (familyToFerrers_over_base hn F)]
  let i := affineFamilyNaturalIso T hn
  let a := CommAlgCat.of T A
  change (affineFamilyToBaseChange S T hn (i.inv.app a (i.hom.app a F))).val = _
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app i.hom_inv_id a) F
  change i.inv.app a (i.hom.app a F) = F at h
  rw [h]

/-- On a classifying point, projection to the original scheme forgets the enlarged coefficient base. -/
@[reassoc]
theorem familyToFerrers_comp_ferrersSchemeBaseChangeIso_hom_fst
    [Algebra S A] [IsScalarTower S T A] (F : AffineFamily PlaneVar A n) :
    familyToFerrers (S := T) hn F ≫ (ferrersSchemeBaseChangeIso S T hn).hom ≫ pullback.fst _ _ =
      familyToFerrers (S := S) hn F := by
  rw [← Category.assoc, familyToFerrers_comp_ferrersSchemeBaseChangeIso]
  have h := affineFamilyToBaseChange_fst S T hn F
  refine h.trans ?_
  have e : coefficientAlgebra S T A = (inferInstance : Algebra S A) :=
    Algebra.algebra_ext _ _ fun s ↦ (IsScalarTower.algebraMap_apply S T A s).symm
  exact congrArg (fun alg ↦ @familyToFerrers S A _ _ alg n hn F) e

/-- The projection from the Ferrers scheme over the new coefficients to the original scheme. -/
def ferrersCoefficientMap : ferrersScheme T hn ⟶ ferrersScheme S hn :=
  (ferrersSchemeBaseChangeIso S T hn).hom ≫ pullback.fst _ _

@[reassoc]
theorem ferrersCoefficientMap_over_base :
    ferrersCoefficientMap S T hn ≫ ferrersToBase S hn =
      ferrersToBase T hn ≫ Spec.algebraMap S T := by
  rw [ferrersCoefficientMap, Category.assoc, pullback.condition, ← Category.assoc,
    ferrersSchemeBaseChangeIso_hom_snd]

/-- The coefficient projection and the structural map form a pullback square. -/
theorem isPullback_ferrersCoefficientMap :
    IsPullback (ferrersCoefficientMap S T hn) (ferrersToBase T hn)
      (ferrersToBase S hn) (Spec.algebraMap S T) :=
  IsPullback.of_iso_pullback ⟨ferrersCoefficientMap_over_base S T hn⟩
    (ferrersSchemeBaseChangeIso S T hn) rfl (ferrersSchemeBaseChangeIso_hom_snd S T hn)

/-- The coefficient projection classifies the same family over the original base. -/
@[reassoc]
theorem familyToFerrers_comp_ferrersCoefficientMap [Algebra S A] [IsScalarTower S T A]
    (F : AffineFamily PlaneVar A n) :
    familyToFerrers (S := T) hn F ≫ ferrersCoefficientMap S T hn = familyToFerrers (S := S) hn F :=
  familyToFerrers_comp_ferrersSchemeBaseChangeIso_hom_fst S T hn F

end QtSelection.Geometry.MonomialChart.Atlas
