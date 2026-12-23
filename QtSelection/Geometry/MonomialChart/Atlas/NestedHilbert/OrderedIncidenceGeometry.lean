import QtSelection.Geometry.ClosedGeometricLift
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedIncidenceField

/-!
# Creating ordered nested flags from geometric containment
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u


variable (S : Type u) [CommRing S] [Algebra ℚ S] (k : ℕ)

local notation "h₁" => Nat.succ_pos k
local notation "h₂" => Nat.succ_pos (k + 1)
local notation "X₁" => isospectralHilbertScheme S h₁
local notation "X₂" => isospectralHilbertScheme S h₂
local notation "ord₁" => isospectralToOrderedPoints S h₁
local notation "ord₂" => isospectralToOrderedPoints S h₂
local notation "Y" => orderedNestedFirstScheme S k
local notation "q₁" => isospectralToHilbert S h₁
local notation "q₂" => isospectralToHilbert S h₂
local notation "pre" => orderedFirstBlockMap S (k + 1) 1
local notation "sml" => orderedNestedFirstToSmall S k
local notation "big" => orderedNestedFirstToLarge S k

@[reassoc]
theorem orderedNestedFirstToLarge_prefix : big ≫ ord₂ ≫ pre = sml ≫ ord₁ :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pre) (orderedNestedFirstToLarge_toOrdered S k)).trans
      (orderedNestedFirstFullOrder_first S k))

/-- The two ordered members of a geometric flag have nested embedded ideals. -/
theorem orderedNestedFirst_geometric_containment {L : Type u} [Field L]
    (z : Spec (CommRingCat.of L) ⟶ Y) :
    (familyOfAffineHilbertPoint S ((k + 1) + 1) ((z ≫ big) ≫ q₂)).ideal ≤
      (familyOfAffineHilbertPoint S (k + 1) ((z ≫ sml) ≫ q₁)).ideal := by
  let t := z ≫ orderedNestedFirstToNested S k
  have h := nestedHilbert_affinePoint_containment S (k + 1) t
  have h₁' : (z ≫ sml) ≫ q₁ =
      t ≫ nestedHilbertFirstProjection S (k + 1) ((k + 1) + 1) :=
    (Category.assoc _ _ _).trans
      ((congrArg (z ≫ ·) (orderedNestedFirst_toHilbert S k).symm).trans (Category.assoc _ _ _).symm)
  have h₂' : (z ≫ big) ≫ q₂ =
      t ≫ nestedHilbertSecondProjection S (k + 1) ((k + 1) + 1) :=
    (Category.assoc _ _ _).trans
      ((congrArg (z ≫ ·) (orderedNestedFirstToLarge_toHilbert S k)).trans (Category.assoc _ _ _).symm)
  rw [h₁', h₂']
  simpa only [nestedHilbertFirstFamily, nestedHilbertSecondFamily, nestedHilbertFirstProjection,
    nestedHilbertSecondProjection, Category.assoc] using h

/-- A pair of ordered families on a reduced scheme is an ordered flag if
the labels agree through the shorter length and the geometric ideals
have the required inclusion. -/
def orderedNestedFirstGeometricLift
    {T : Scheme.{u}} [IsReduced T] (f : T ⟶ X₁) (g : T ⟶ X₂)
    (hBase : f ≫ isospectralToBase S h₁ = g ≫ isospectralToBase S h₂)
    (hPre : f ≫ ord₁ = g ≫ ord₂ ≫ pre)
    (hContains : ∀ x : T,
      (familyOfAffineHilbertPoint S ((k + 1) + 1) ((geometricResiduePoint T x ≫ g) ≫ q₂)).ideal ≤
        (familyOfAffineHilbertPoint S (k + 1) ((geometricResiduePoint T x ≫ f) ≫ q₁)).ideal) : T ⟶ Y :=
  liftClosedOfGeometricPoints (orderedNestedIncidenceMap S k) (pullback.lift f g hBase) (by
    intro x
    let z := geometricResiduePoint T x
    obtain ⟨a, ha, hb⟩ := exists_orderedNestedFirst_fieldPoint S k
      (z ≫ f) (z ≫ g)
      (by simpa only [Category.assoc] using congrArg (z ≫ ·) hBase)
      (by simpa only [Category.assoc] using congrArg (z ≫ ·) hPre)
      (hContains x)
    refine ⟨a, ?_⟩
    apply pullback.hom_ext
    · simpa only [Category.assoc, orderedNestedIncidenceMap_fst, pullback.lift_fst] using ha
    · simpa only [Category.assoc, orderedNestedIncidenceMap_snd, pullback.lift_snd] using hb)

private theorem orderedNestedFirstGeometricLift_comp
    {T : Scheme.{u}} [IsReduced T] (f : T ⟶ X₁) (g : T ⟶ X₂)
    (hBase : f ≫ isospectralToBase S h₁ = g ≫ isospectralToBase S h₂)
    (hPre : f ≫ ord₁ = g ≫ ord₂ ≫ pre)
    (hContains : ∀ x : T,
      (familyOfAffineHilbertPoint S ((k + 1) + 1) ((geometricResiduePoint T x ≫ g) ≫ q₂)).ideal ≤
        (familyOfAffineHilbertPoint S (k + 1) ((geometricResiduePoint T x ≫ f) ≫ q₁)).ideal) :
    orderedNestedFirstGeometricLift S k f g hBase hPre hContains ≫ orderedNestedIncidenceMap S k =
      pullback.lift f g hBase :=
  liftClosedOfGeometricPoints_comp _ _ _

@[reassoc (attr := simp)]
theorem orderedNestedFirstGeometricLift_toSmall
    {T : Scheme.{u}} [IsReduced T] (f : T ⟶ X₁) (g : T ⟶ X₂)
    (hBase : f ≫ isospectralToBase S h₁ = g ≫ isospectralToBase S h₂)
    (hPre : f ≫ ord₁ = g ≫ ord₂ ≫ pre)
    (hContains : ∀ x : T,
      (familyOfAffineHilbertPoint S ((k + 1) + 1) ((geometricResiduePoint T x ≫ g) ≫ q₂)).ideal ≤
        (familyOfAffineHilbertPoint S (k + 1) ((geometricResiduePoint T x ≫ f) ≫ q₁)).ideal) :
    orderedNestedFirstGeometricLift S k f g hBase hPre hContains ≫ sml = f := by
  have h := orderedNestedFirstGeometricLift_comp S k f g hBase hPre hContains
  simpa only [Category.assoc, orderedNestedIncidenceMap_fst, pullback.lift_fst] using
    congrArg (· ≫ pullback.fst _ _) h

@[reassoc (attr := simp)]
theorem orderedNestedFirstGeometricLift_toLarge
    {T : Scheme.{u}} [IsReduced T] (f : T ⟶ X₁) (g : T ⟶ X₂)
    (hBase : f ≫ isospectralToBase S h₁ = g ≫ isospectralToBase S h₂)
    (hPre : f ≫ ord₁ = g ≫ ord₂ ≫ pre)
    (hContains : ∀ x : T,
      (familyOfAffineHilbertPoint S ((k + 1) + 1) ((geometricResiduePoint T x ≫ g) ≫ q₂)).ideal ≤
        (familyOfAffineHilbertPoint S (k + 1) ((geometricResiduePoint T x ≫ f) ≫ q₁)).ideal) :
    orderedNestedFirstGeometricLift S k f g hBase hPre hContains ≫ big = g := by
  have h := orderedNestedFirstGeometricLift_comp S k f g hBase hPre hContains
  simpa only [Category.assoc, orderedNestedIncidenceMap_snd, pullback.lift_snd] using
    congrArg (· ≫ pullback.snd _ _) h

end QtSelection.Geometry.MonomialChart.Atlas
