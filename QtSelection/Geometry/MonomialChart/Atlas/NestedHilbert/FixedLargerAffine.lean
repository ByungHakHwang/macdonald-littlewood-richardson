import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedResidualLinear
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AffinePair

/-!
# Affine points of the nested scheme over a fixed larger family
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily QuadraticChart

universe u

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
set_option hygiene false
local notation "N" => nestedHilbertScheme S n (n + 1)
local notation "inc" => nestedHilbertInclusion S n (n + 1)
local notation "GT" => G.baseChange (algebraMap A T)
set_option hygiene true

variable (S A : Type u) [CommRing S] [CommRing A] [Algebra S A] {n : ℕ}

private abbrev largerFamilyClass {R : Type u} [CommRing R] [Algebra S R] {m : ℕ}
    (F : AffineFamily PlaneVar R m) : Spec (CommRingCat.of R) ⟶ hilbertScheme S m :=
  ((hilbertFamilyNaturalIso S m).hom.app (CommAlgCat.of S R) F).val

private theorem largerFamilyClass_baseChange {R T : Type u} [CommRing R] [CommRing T]
    [Algebra S R] [Algebra S T] {m : ℕ} (F : AffineFamily PlaneVar R m) (f : R →ₐ[S] T) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ largerFamilyClass S F =
      largerFamilyClass S (F.baseChange f.toRingHom) := by
  apply familyOfAffineHilbertPoint_injective_of_overBase
  · have hF := ((hilbertFamilyNaturalIso S m).hom.app (CommAlgCat.of S R) F).property
    have hG := ((hilbertFamilyNaturalIso S m).hom.app (CommAlgCat.of S T) (F.baseChange f.toRingHom)).property
    change largerFamilyClass S F ≫ hilbertToBase S m = Spec.algebraMap S R at hF
    change largerFamilyClass S (F.baseChange f.toRingHom) ≫ hilbertToBase S m = Spec.algebraMap S T at hG
    rw [Category.assoc, hF, hG, spec_algHom_comp_algebraMap]
  · rw [familyOfAffineHilbertPoint_baseChange,
      familyOfAffineHilbertPoint_eq_of_classifying S m _ F rfl,
      familyOfAffineHilbertPoint_eq_of_classifying S m _ (F.baseChange f.toRingHom) rfl]

variable (G : AffineFamily PlaneVar A (n + 1))

local notation "f" => nestedHilbertSecondProjection S n (n + 1)
local notation "x" => largerFamilyClass S G

/-- The nested incidence over a specified larger family, with its residual
point allowed to vary. -/
abbrev fixedLargerNested : Scheme.{u} := pullback x f

abbrev fixedLargerNestedToBase : fixedLargerNested S A G ⟶ Spec (CommRingCat.of A) := pullback.fst x f

abbrev fixedLargerNestedToNested : fixedLargerNested S A G ⟶ N := pullback.snd x f

variable (T : Type u) [CommRing T] [Algebra S T] [Algebra A T] [IsScalarTower S A T]

local notation "Y" => fixedLargerNested S A G
local notation "b" => fixedLargerNestedToBase S A G
local notation "j" => fixedLargerNestedToNested S A G

/-- Morphisms to the pullback over the test algebra's structure map. -/
abbrev FixedLargerNestedPoint :=
  {z : Spec (CommRingCat.of T) ⟶ Y // z ≫ b = Spec.algebraMap A T}

/-- Embedded length-`n` members contained in the given larger family. -/
abbrev FixedLargerNestedSubfamily := {F : AffineFamily PlaneVar T n // (GT).ideal ≤ F.ideal}

private theorem fixedLargerPoint_comp_second (z : FixedLargerNestedPoint S A G T) :
    z.val ≫ j ≫ f = largerFamilyClass S (GT) := by
  rw [← pullback.condition, ← Category.assoc, z.property]
  exact largerFamilyClass_baseChange S G (IsScalarTower.toAlgHom S A T)

private theorem fixedLargerPoint_comp_base (z : FixedLargerNestedPoint S A G T) :
    (z.val ≫ j) ≫ nestedHilbertToBase S n (n + 1) = Spec.algebraMap S T := by
  rw [nestedHilbertToBase_eq_second]
  change (z.val ≫ j) ≫ f ≫ hilbertToBase S (n + 1) = _
  calc
    _ = (z.val ≫ j ≫ f) ≫ hilbertToBase S (n + 1) := by simp only [Category.assoc]
    _ = largerFamilyClass S (GT) ≫ hilbertToBase S (n + 1) :=
      congrArg (· ≫ hilbertToBase S (n + 1)) (fixedLargerPoint_comp_second S A G T z)
    _ = _ := ((hilbertFamilyNaturalIso S (n + 1)).hom.app (CommAlgCat.of S T) (GT)).property

private def fixedLargerPointToSubfamily (z : FixedLargerNestedPoint S A G T) :
    FixedLargerNestedSubfamily A G T := by
  let Z := z.val ≫ j
  let F := nestedHilbertFirstFamily S n (n + 1) (Z ≫ inc)
  have hG : nestedHilbertSecondFamily S n (n + 1) (Z ≫ inc) = GT := by
    unfold nestedHilbertSecondFamily
    rw [Category.assoc, ← nestedHilbertSecondProjection, show Z ≫ f = largerFamilyClass S (GT) from fixedLargerPoint_comp_second S A G T z]
    exact familyOfAffineHilbertPoint_eq_of_classifying S _ _ (GT) rfl
  exact ⟨F, hG ▸ nestedHilbert_affinePoint_containment S n Z⟩

private def fixedLargerSubfamilyToPoint (F : FixedLargerNestedSubfamily A G T) :
    FixedLargerNestedPoint S A G T := by
  let Z := nestedHilbertClassifying (S := S) F.val (GT) F.property
  have h : Spec.algebraMap A T ≫ x = Z ≫ f := by
    exact (largerFamilyClass_baseChange S G (IsScalarTower.toAlgHom S A T)).trans
      (nestedHilbertClassifying_snd (S := S) F.val (GT) F.property).symm
  exact ⟨pullback.lift (Spec.algebraMap A T) Z h, pullback.lift_fst _ _ _⟩

/-- The actual fixed-larger incidence represents embedded smaller families. -/
def fixedLargerNestedPointEquivSubfamily :
    FixedLargerNestedPoint S A G T ≃ FixedLargerNestedSubfamily A G T where
  toFun := fixedLargerPointToSubfamily S A G T
  invFun := fixedLargerSubfamilyToPoint S A G T
  left_inv z := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact (fixedLargerSubfamilyToPoint S A G T _).property.trans z.property.symm
    · change pullback.lift _ _ _ ≫ j = z.val ≫ j
      rw [pullback.lift_snd]
      apply nestedHilbert_affinePoint_ext
      · rw [nestedHilbertClassifying_overBase, fixedLargerPoint_comp_base S A G T z]
      · rw [nestedHilbertClassifying_firstFamily]
        rfl
      · rw [nestedHilbertClassifying_secondFamily]
        unfold nestedHilbertSecondFamily
        rw [Category.assoc, ← nestedHilbertSecondProjection, Category.assoc,
          fixedLargerPoint_comp_second S A G T z]
        exact (familyOfAffineHilbertPoint_eq_of_classifying S _ _ (GT) rfl).symm
  right_inv F := by
    apply Subtype.ext
    change nestedHilbertFirstFamily _ _ _ ((pullback.lift _ _ _ ≫ j) ≫ inc) = _
    rw [pullback.lift_snd, nestedHilbertClassifying_firstFamily]

/-- Composition with an affine test morphism makes the same coefficient
change in the enclosed smaller family. -/
theorem fixedLargerNestedPointEquivSubfamily_baseChange_val
    {U : Type u} [CommRing U] [Algebra S U] [Algebra A U] [IsScalarTower S A U]
    (g : T →ₐ[A] U) (z : FixedLargerNestedPoint S A G T) :
    let z' : FixedLargerNestedPoint S A G U := ⟨Spec.map (CommRingCat.ofHom g.toRingHom) ≫ z.val, by
      rw [Category.assoc, z.property, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      exact congrArg (fun r : A →+* U ↦ Spec.map (CommRingCat.ofHom r)) (AlgHom.comp_algebraMap g)⟩
    ((fixedLargerNestedPointEquivSubfamily S A G U) z').val =
      (((fixedLargerNestedPointEquivSubfamily S A G T) z).val).baseChange g.toRingHom := by
  dsimp only
  change nestedHilbertFirstFamily S n (n + 1)
      (((Spec.map (CommRingCat.ofHom g.toRingHom) ≫ z.val) ≫ j) ≫ inc) = _
  simp only [Category.assoc]
  exact nestedHilbertFirstFamily_baseChange S n (n + 1) ((z.val ≫ j) ≫ inc) g.toRingHom

end QtSelection.Geometry.MonomialChart.Atlas
