import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedLargerAffine

/-!
# Base change of the fixed larger incidence

Extending a fixed larger family and then forming its nested incidence
gives the pullback of the original incidence. This applies to every
coefficient extension, including a prime localization of a Ferrers ring.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart

universe u


variable (S A T : Type u) [CommRing S] [CommRing A] [CommRing T]
  [Algebra S A] [Algebra S T] [Algebra A T] [IsScalarTower S A T]
  {n : ℕ} (G : AffineFamily PlaneVar A (n + 1))

local notation "GT" => G.baseChange (algebraMap A T)
local notation "p" => fixedLargerNestedToBase S A G
local notation "q" => fixedLargerNestedToBase S T GT
local notation "j" => fixedLargerNestedToNested S A G
local notation "k" => fixedLargerNestedToNested S T GT
local notation "a" => Spec.algebraMap A T
local notation "f" => nestedHilbertSecondProjection S n (n + 1)

private abbrev largerClassifying : Spec (CommRingCat.of A) ⟶ hilbertScheme S (n + 1) :=
  ((hilbertFamilyNaturalIso S (n + 1)).hom.app (CommAlgCat.of S A) G).val

private theorem largerClassifying_baseChange :
    largerClassifying S T GT = a ≫ largerClassifying S A G := by
  exact familyToFerrers_natural (Nat.succ_pos n) G (IsScalarTower.toAlgHom S A T)

private abbrev fixedLargerNested_isPullback :
    IsPullback p j (largerClassifying S A G) f :=
  IsPullback.of_hasPullback _ _

private theorem fixedLargerNested_baseChange_outer :
    IsPullback k q f (a ≫ largerClassifying S A G) := by
  have h := (fixedLargerNested_isPullback S T GT).flip
  change IsPullback k q f (largerClassifying S T GT) at h
  rw [largerClassifying_baseChange S A T G] at h
  exact h

/-- The change of coefficients on the fixed-larger incidence. -/
def fixedLargerNestedBaseChangeMap : fixedLargerNested S T GT ⟶ fixedLargerNested S A G :=
  (fixedLargerNested_isPullback S A G).flip.lift k (q ≫ a)
    (by rw [Category.assoc]; exact (fixedLargerNested_baseChange_outer S A T G).w)

@[reassoc (attr := simp)]
theorem fixedLargerNestedBaseChangeMap_toNested :
    fixedLargerNestedBaseChangeMap S A T G ≫ j = k :=
  IsPullback.lift_fst _ _ _ _

@[reassoc (attr := simp)]
theorem fixedLargerNestedBaseChangeMap_toBase :
    fixedLargerNestedBaseChangeMap S A T G ≫ p = q ≫ a :=
  IsPullback.lift_snd _ _ _ _

/-- The square for coefficient extension of the actual incidence is cartesian. -/
theorem fixedLargerNestedBaseChange_isPullback :
    IsPullback q (fixedLargerNestedBaseChangeMap S A T G) a p := by
  apply IsPullback.flip
  apply IsPullback.of_right _ (fixedLargerNestedBaseChangeMap_toBase S A T G)
    (fixedLargerNested_isPullback S A G).flip
  rw [fixedLargerNestedBaseChangeMap_toNested]
  exact fixedLargerNested_baseChange_outer S A T G

/-- Identification with the scheme-theoretic pullback over the coefficient ring. -/
def fixedLargerNestedBaseChangeIso :
    fixedLargerNested S T GT ≅ pullback a p :=
  (fixedLargerNestedBaseChange_isPullback S A T G).isoPullback

@[reassoc (attr := simp)]
theorem fixedLargerNestedBaseChangeIso_hom_fst :
    (fixedLargerNestedBaseChangeIso S A T G).hom ≫ pullback.fst a p = q :=
  IsPullback.isoPullback_hom_fst _

@[reassoc (attr := simp)]
theorem fixedLargerNestedBaseChangeIso_hom_snd :
    (fixedLargerNestedBaseChangeIso S A T G).hom ≫ pullback.snd a p =
      fixedLargerNestedBaseChangeMap S A T G :=
  IsPullback.isoPullback_hom_snd _

end QtSelection.Geometry.MonomialChart.Atlas
