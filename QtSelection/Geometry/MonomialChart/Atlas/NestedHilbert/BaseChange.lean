import QtSelection.Geometry.MonomialChart.Atlas.BaseChange
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AffinePair
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualPoint

/-!
# Base change of the nested Hilbert scheme

The closed incidence over a new coefficient algebra classifies the same
contained pairs as the base change of the incidence over the original base.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u

set_option backward.isDefEq.respectTransparency false

variable (S T : Type u) [CommRing S] [CommRing T] [Algebra S T] (n m : ℕ)

local notation "B" => Spec.algebraMap S T
local notation "N₀" => nestedHilbertScheme S n m
local notation "N₁" => nestedHilbertScheme T n m
local notation "p₀" => nestedHilbertToBase S n m
local notation "p₁" => nestedHilbertToBase T n m
local notation "I₀" => nestedHilbertInclusion S n m
local notation "I₁" => nestedHilbertInclusion T n m

/-- The coefficient base change of the closed nested incidence. -/
abbrev nestedHilbertBaseChange : Scheme.{u} := pullback (p₀) B

local notation "Nᵦ" => nestedHilbertBaseChange S T n m
local notation "fᵦ" => pullback.fst (p₀) B
local notation "sᵦ" => pullback.snd (p₀) B

private theorem nestedPair_containment {U R : Type u} [CommRing U] [CommRing R]
    (f : Spec (CommRingCat.of R) ⟶ nestedHilbertScheme U n m) :
    (nestedHilbertSecondFamily U n m (f ≫ nestedHilbertInclusion U n m)).ideal ≤
      (nestedHilbertFirstFamily U n m (f ≫ nestedHilbertInclusion U n m)).ideal := by
  apply (nestedHilbertIdeal_le_ker_iff_contains U n m _).mp
  rw [← nestedHilbertInclusion_ker]
  exact f.le_ker_comp _

variable {R : Type u} [CommRing R] [Algebra T R]

private abbrev compositeAlgebra : Algebra S R :=
  ((algebraMap T R).comp (algebraMap S T)).toAlgebra

private theorem compositeAlgebra_spec :
    let _ : Algebra S R := compositeAlgebra S T
    Spec.algebraMap S R = Spec.algebraMap T R ≫ B := by
  change Spec.map (CommRingCat.ofHom ((algebraMap T R).comp (algebraMap S T))) = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp]

private abbrev baseChangedPoint (R : Type u) [CommRing R] [Algebra T R] :=
  {f : Spec (CommRingCat.of R) ⟶ Nᵦ // f ≫ sᵦ = Spec.algebraMap T R}

private def liftContainedPair (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) (h : G.ideal ≤ F.ideal) :
    baseChangedPoint S T n m R := by
  let _ : Algebra S R := compositeAlgebra S T
  refine ⟨pullback.lift (nestedHilbertClassifying (S := S) F G h) (Spec.algebraMap T R) ?_,
    pullback.lift_snd _ _ _⟩
  exact (nestedHilbertClassifying_overBase F G h).trans (compositeAlgebra_spec (R := R) S T)

private theorem liftContainedPair_fst (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) (h : G.ideal ≤ F.ideal) :
    let _ : Algebra S R := compositeAlgebra S T
    (liftContainedPair S T n m F G h).val ≫ fᵦ =
      nestedHilbertClassifying (S := S) F G h :=
  pullback.lift_fst _ _ _

private abbrev originalPoint (R : Type u) [CommRing R] [Algebra T R] :=
  {f : Spec (CommRingCat.of R) ⟶ N₁ // f ≫ p₁ = Spec.algebraMap T R}

private def forwardPoint (f : originalPoint T n m R) : baseChangedPoint S T n m R :=
  liftContainedPair S T n m
    (nestedHilbertFirstFamily T n m (f.val ≫ I₁))
    (nestedHilbertSecondFamily T n m (f.val ≫ I₁))
    (nestedPair_containment n m f.val)

private def backwardPoint (f : baseChangedPoint S T n m R) : originalPoint T n m R :=
  ⟨nestedHilbertClassifying (S := T)
    (nestedHilbertFirstFamily S n m ((f.val ≫ fᵦ) ≫ I₀))
    (nestedHilbertSecondFamily S n m ((f.val ≫ fᵦ) ≫ I₀))
    (nestedPair_containment n m (f.val ≫ fᵦ)),
    nestedHilbertClassifying_overBase _ _ _⟩

private def pointEquiv : originalPoint T n m R ≃ baseChangedPoint S T n m R where
  toFun := forwardPoint S T n m
  invFun := backwardPoint S T n m
  left_inv f := by
    let _ : Algebra S R := compositeAlgebra S T
    apply Subtype.ext
    apply nestedHilbert_affinePoint_ext
    · exact (backwardPoint S T n m (forwardPoint S T n m f)).property.trans f.property.symm
    · unfold backwardPoint forwardPoint
      dsimp only
      rw [nestedHilbertClassifying_firstFamily, liftContainedPair_fst,
        nestedHilbertClassifying_firstFamily]
    · unfold backwardPoint forwardPoint
      dsimp only
      rw [nestedHilbertClassifying_secondFamily, liftContainedPair_fst,
        nestedHilbertClassifying_secondFamily]
  right_inv f := by
    let _ : Algebra S R := compositeAlgebra S T
    apply Subtype.ext
    apply pullback.hom_ext
    · unfold forwardPoint backwardPoint
      dsimp only
      rw [liftContainedPair_fst]
      have hf : (f.val ≫ fᵦ) ≫ p₀ = Spec.algebraMap S R := by
        rw [Category.assoc, pullback.condition, ← Category.assoc, f.property]
        exact (compositeAlgebra_spec (R := R) S T).symm
      apply nestedHilbert_affinePoint_ext
      · rw [nestedHilbertClassifying_overBase, hf]
      · rw [nestedHilbertClassifying_firstFamily, nestedHilbertClassifying_firstFamily]
      · rw [nestedHilbertClassifying_secondFamily, nestedHilbertClassifying_secondFamily]
    · exact (forwardPoint S T n m (backwardPoint S T n m f)).property.trans f.property.symm

private def pointNaturalIso : affinePointFunctor (p₁) ≅ affinePointFunctor (sᵦ) :=
  NatIso.ofComponents (fun R ↦ equivEquivIso (pointEquiv S T n m (R := R))) (by
    intro R A a
    apply ConcreteCategory.hom_ext
    intro f
    let _ : Algebra S R := compositeAlgebra S T
    let _ : Algebra S A := compositeAlgebra S T
    let aS : R →ₐ[S] A :=
      { __ := a.hom.toRingHom
        commutes' s := a.hom.commutes (algebraMap S T s) }
    apply Subtype.ext
    change (forwardPoint S T n m ⟨Spec.map (CommRingCat.ofHom a.hom.toRingHom) ≫ f.val, _⟩).val =
      Spec.map (CommRingCat.ofHom a.hom.toRingHom) ≫ (forwardPoint S T n m f).val
    apply pullback.hom_ext
    · simp only [Category.assoc, forwardPoint, liftContainedPair_fst]
      rw [nestedHilbertClassifying_baseChange _ _ _ aS]
      apply nestedHilbert_affinePoint_ext
      · rw [nestedHilbertClassifying_overBase, nestedHilbertClassifying_overBase]
      · rw [nestedHilbertClassifying_firstFamily, nestedHilbertClassifying_firstFamily]
        exact nestedHilbertFirstFamily_baseChange T n m (f.val ≫ I₁) a.hom.toRingHom
      · rw [nestedHilbertClassifying_secondFamily, nestedHilbertClassifying_secondFamily]
        exact nestedHilbertSecondFamily_baseChange T n m (f.val ≫ I₁) a.hom.toRingHom
    · rw [Category.assoc, (forwardPoint S T n m f).property,
        (forwardPoint S T n m ⟨_, _⟩).property]
      exact (spec_algHom_comp_algebraMap a.hom).symm)

/-- The nested Hilbert scheme over the new ring is the base change of the
original closed incidence. -/
def nestedHilbertBaseChangeIso : N₁ ≅ Nᵦ where
  hom := affinePointTransformMorphism (pointNaturalIso S T n m).hom
  inv := affinePointTransformMorphism (pointNaturalIso S T n m).inv
  hom_inv_id := by
    rw [← affinePointTransformMorphism_comp, Iso.hom_inv_id, affinePointTransformMorphism_id]
  inv_hom_id := by
    rw [← affinePointTransformMorphism_comp, Iso.inv_hom_id, affinePointTransformMorphism_id]

@[reassoc (attr := simp)]
theorem nestedHilbertBaseChangeIso_hom_snd :
    (nestedHilbertBaseChangeIso S T n m).hom ≫ sᵦ = p₁ :=
  affinePointTransformMorphism_over_base _

/-- The coefficient projection from the new nested Hilbert scheme to the
original one. -/
def nestedHilbertCoefficientMap : N₁ ⟶ N₀ :=
  (nestedHilbertBaseChangeIso S T n m).hom ≫ fᵦ

@[reassoc]
theorem nestedHilbertCoefficientMap_overBase :
    nestedHilbertCoefficientMap S T n m ≫ p₀ = p₁ ≫ B := by
  rw [nestedHilbertCoefficientMap, Category.assoc, pullback.condition, ← Category.assoc,
    nestedHilbertBaseChangeIso_hom_snd]

/-- The coefficient projection and the structural map form a pullback square. -/
theorem isPullback_nestedHilbertCoefficientMap :
    IsPullback (nestedHilbertCoefficientMap S T n m) (p₁) (p₀) B :=
  IsPullback.of_iso_pullback ⟨nestedHilbertCoefficientMap_overBase S T n m⟩
    (nestedHilbertBaseChangeIso S T n m) rfl (nestedHilbertBaseChangeIso_hom_snd S T n m)


/-- Over an affine test algebra, the coefficient map classifies the original
pair with its coefficients viewed over the smaller base. -/
theorem comp_nestedHilbertCoefficientMap [Algebra S R] [IsScalarTower S T R]
    (f : Spec (CommRingCat.of R) ⟶ N₁) (hf : f ≫ p₁ = Spec.algebraMap T R) :
    f ≫ nestedHilbertCoefficientMap S T n m =
      nestedHilbertClassifying (S := S)
        (nestedHilbertFirstFamily T n m (f ≫ I₁))
        (nestedHilbertSecondFamily T n m (f ≫ I₁))
        (nestedPair_containment n m f) := by
  change f ≫ affinePointTransformMorphism (pointNaturalIso S T n m).hom ≫ fᵦ = _
  rw [← Category.assoc, comp_affinePointTransformMorphism _ f hf]
  let F := nestedHilbertFirstFamily T n m (f ≫ I₁)
  let G := nestedHilbertSecondFamily T n m (f ≫ I₁)
  change (liftContainedPair S T n m F G (nestedPair_containment n m f)).val ≫ fᵦ = _
  refine (liftContainedPair_fst S T n m F G _).trans ?_
  have hAlg : compositeAlgebra S T = (inferInstance : Algebra S R) :=
    Algebra.algebra_ext _ _ fun s ↦ (IsScalarTower.algebraMap_apply S T R s).symm
  exact congrArg (fun alg ↦ @nestedHilbertClassifying S R _ _ n m alg F G (nestedPair_containment n m f)) hAlg

/-- The coefficient map sends a contained pair to its classifying morphism
over the original base. -/
@[reassoc]
theorem nestedHilbertClassifying_comp_coefficientMap [Algebra S R] [IsScalarTower S T R]
    (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m) (h : G.ideal ≤ F.ideal) :
    nestedHilbertClassifying (S := T) F G h ≫ nestedHilbertCoefficientMap S T n m =
      nestedHilbertClassifying (S := S) F G h := by
  rw [comp_nestedHilbertCoefficientMap S T n m _ (nestedHilbertClassifying_overBase F G h)]
  apply nestedHilbert_affinePoint_ext
  · rw [nestedHilbertClassifying_overBase, nestedHilbertClassifying_overBase]
  · simp only [nestedHilbertClassifying_firstFamily]
  · simp only [nestedHilbertClassifying_secondFamily]

private theorem familyClasses_comp_ferrersCoefficientMap [Algebra S R] [IsScalarTower S T R]
    (j : ℕ) (F : AffineFamily PlaneVar R (j + 1)) :
    ((hilbertFamilyNaturalIso T (j + 1)).hom.app (CommAlgCat.of T R) F).val ≫
      ferrersCoefficientMap S T (Nat.succ_pos j) =
      ((hilbertFamilyNaturalIso S (j + 1)).hom.app (CommAlgCat.of S R) F).val :=
  familyToFerrers_comp_ferrersCoefficientMap S T _ F

/-- The first positive-length Hilbert projection commutes with changing
the coefficient algebra. -/
@[reassoc]
theorem nestedHilbertCoefficientMap_fst :
    nestedHilbertCoefficientMap S T (n + 1) m ≫ nestedHilbertInclusion S (n + 1) m ≫
      pullback.fst (hilbertToBase S (n + 1)) (hilbertToBase S m) =
    nestedHilbertInclusion T (n + 1) m ≫ pullback.fst (hilbertToBase T (n + 1)) (hilbertToBase T m) ≫
      ferrersCoefficientMap S T (Nat.succ_pos n) := by
  apply schemeHom_ext_of_affine
  intro A a
  let _ : Algebra T A := affinePointAlgebra (a ≫ nestedHilbertToBase T (n + 1) m)
  let _ : Algebra S A := compositeAlgebra S T
  let _ : IsScalarTower S T A := IsScalarTower.of_algebraMap_eq' rfl
  have ha : a ≫ nestedHilbertToBase T (n + 1) m = Spec.algebraMap T A :=
    (affinePointAlgebra_map _).symm
  let f := a ≫ nestedHilbertInclusion T (n + 1) m ≫ pullback.fst (hilbertToBase T (n + 1)) (hilbertToBase T m)
  have hf : f ≫ hilbertToBase T (n + 1) = Spec.algebraMap T A := by
    simpa only [f, Category.assoc, nestedHilbertToBase] using ha
  rw [← Category.assoc a, comp_nestedHilbertCoefficientMap S T (n + 1) m a ha,
    nestedHilbertClassifying_fst, ← familyClasses_comp_ferrersCoefficientMap S T n]
  simpa only [f, Category.assoc, nestedHilbertFirstFamily] using
    congrArg (· ≫ ferrersCoefficientMap S T (Nat.succ_pos n))
      (familyOfAffineHilbertPoint_classifies T (n + 1) f hf)

/-- The second positive-length Hilbert projection commutes with changing
the coefficient algebra. -/
@[reassoc]
theorem nestedHilbertCoefficientMap_snd :
    nestedHilbertCoefficientMap S T n (m + 1) ≫ nestedHilbertInclusion S n (m + 1) ≫
      pullback.snd (hilbertToBase S n) (hilbertToBase S (m + 1)) =
    nestedHilbertInclusion T n (m + 1) ≫ pullback.snd (hilbertToBase T n) (hilbertToBase T (m + 1)) ≫
      ferrersCoefficientMap S T (Nat.succ_pos m) := by
  apply schemeHom_ext_of_affine
  intro A a
  let _ : Algebra T A := affinePointAlgebra (a ≫ nestedHilbertToBase T n (m + 1))
  let _ : Algebra S A := compositeAlgebra S T
  let _ : IsScalarTower S T A := IsScalarTower.of_algebraMap_eq' rfl
  have ha : a ≫ nestedHilbertToBase T n (m + 1) = Spec.algebraMap T A :=
    (affinePointAlgebra_map _).symm
  let f := a ≫ nestedHilbertInclusion T n (m + 1) ≫ pullback.snd (hilbertToBase T n) (hilbertToBase T (m + 1))
  have hf : f ≫ hilbertToBase T (m + 1) = Spec.algebraMap T A := by
    simpa only [f, Category.assoc, nestedHilbertToBase_eq_second] using ha
  rw [← Category.assoc a, comp_nestedHilbertCoefficientMap S T n (m + 1) a ha,
    nestedHilbertClassifying_snd, ← familyClasses_comp_ferrersCoefficientMap S T m]
  simpa only [f, Category.assoc, nestedHilbertSecondFamily] using
    congrArg (· ≫ ferrersCoefficientMap S T (Nat.succ_pos m))
      (familyOfAffineHilbertPoint_classifies T (m + 1) f hf)

end QtSelection.Geometry.MonomialChart.Atlas
