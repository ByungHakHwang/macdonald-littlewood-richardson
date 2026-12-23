import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedResidualCoefficientPoint
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.BaseChangeResidual
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedPresentations

/-!
# Geometric fibres of Haiman's ordered nested projection
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u


variable (S T : Type u) [CommRing S] [CommRing T] [Algebra S T] (n : ℕ)

local notation "α(" R ")" => nestedHilbertLargerResidualMap R n
local notation "β" => nestedHilbertCoefficientMap S T n (n + 1)
local notation "γ" => nestedResidualAmbientCoefficientMap S T n
local notation "e(" R ")" => nestedHilbertResidualAmbientIsoPlane R n

@[reassoc]
theorem nestedHilbertLargerResidualMap_comp_coefficient :
    α(T) ≫ γ = β ≫ α(S) := by
  apply pullback.hom_ext
  · calc
      (α(T) ≫ γ) ≫ pullback.fst _ _ = (α(T) ≫ pullback.fst _ _) ≫
          ferrersCoefficientMap S T (Nat.succ_pos n) :=
        (Category.assoc _ _ _).trans
          ((congrArg (α(T) ≫ ·) (nestedResidualAmbientCoefficientMap_fst S T n)).trans
            (Category.assoc _ _ _).symm)
      _ = nestedHilbertSecondProjection T n (n + 1) ≫ ferrersCoefficientMap S T (Nat.succ_pos n) :=
        congrArg (· ≫ ferrersCoefficientMap S T (Nat.succ_pos n))
          (pullback.lift_fst _ _ _)
      _ = (β ≫ α(S)) ≫ pullback.fst _ _ :=
        ((Category.assoc _ _ _).trans
          ((congrArg (β ≫ ·) (pullback.lift_fst _ _ _)).trans
            (nestedHilbertCoefficientMap_snd S T n n))).symm
  · calc
      (α(T) ≫ γ) ≫ pullback.snd _ _ = (α(T) ≫ pullback.snd _ _) ≫
          ferrersCoefficientMap S T Nat.one_pos :=
        (Category.assoc _ _ _).trans
          ((congrArg (α(T) ≫ ·) (nestedResidualAmbientCoefficientMap_snd S T n)).trans
            (Category.assoc _ _ _).symm)
      _ = nestedHilbertResidualToHilbert T n ≫ ferrersCoefficientMap S T Nat.one_pos :=
        congrArg (· ≫ ferrersCoefficientMap S T Nat.one_pos) (pullback.lift_snd _ _ _)
      _ = (β ≫ α(S)) ≫ pullback.snd _ _ :=
        ((Category.assoc _ _ _).trans
          ((congrArg (β ≫ ·) (pullback.lift_snd _ _ _)).trans
            (nestedHilbertCoefficientMap_residualToHilbert S T n))).symm

private theorem nestedHilbertLargerResidualMap_overBase
    (R : Type u) [CommRing R] :
    α(R) ≫ nestedResidualAmbientToBase n R = nestedHilbertToBase R n (n + 1) := by
  rw [nestedResidualAmbientToBase, ← Category.assoc, nestedHilbertLargerResidualMap, pullback.lift_fst,
    nestedHilbertToBase_eq_second]
  exact Category.assoc _ _ _

/-- The map retaining the containing family and residual plane point
commutes with coefficient base change. -/
theorem isPullback_nestedHilbertLargerResidualMap_coefficient :
    IsPullback (α(T)) β γ (α(S)) := by
  have h := (isPullback_nestedHilbertCoefficientMap S T n (n + 1)).flip
  rw [← nestedHilbertLargerResidualMap_overBase n T,
    ← nestedHilbertLargerResidualMap_overBase n S] at h
  exact h.of_right (nestedHilbertLargerResidualMap_comp_coefficient S T n)
    (isPullback_nestedResidualAmbientCoefficientMap S T n).flip

private theorem congrHom_compMono_hom_comp {A B C D Z : Scheme.{u}} {f : A ⟶ D} {g : B ⟶ D}
    (P : A ⟶ C) (a : B ⟶ C) (i : C ⟶ D) [Mono i] (hf : f = P ≫ i) (hg : g = a ≫ i)
    (t : pullback P a ⟶ Z) (q : Z ⟶ A) (ht : t ≫ q = pullback.fst P a) :
    ((pullback.congrHom hf hg).hom ≫ (IsLimit.conePointUniqueUpToIso (pullback.isLimit _ _)
      (pullbackIsPullbackOfCompMono P a i)).hom ≫ t) ≫ q = pullback.fst f g := by
  subst hf hg
  have h : (IsLimit.conePointUniqueUpToIso (pullback.isLimit (P ≫ i) (a ≫ i))
      (pullbackIsPullbackOfCompMono P a i)).hom ≫ pullback.fst P a = pullback.fst (P ≫ i) (a ≫ i) :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.left
  rw [Category.assoc, Category.assoc, ht, h]
  simp [pullback.congrHom]

/-- Base change identifies the ordinary part of an ordered geometric fibre
with the nested residual fibre with the specified containing ideal and point. -/
def orderedNestedOrdinaryFixedCoefficientFiberIso [Algebra ℚ S]
    (G : AffineFamily PlaneVar T (n + 1)) (c : PlaneVar → T)
    (x : Spec (CommRingCat.of T) ⟶ isospectralHilbertScheme S (Nat.succ_pos n))
    (h : x ≫ isospectralToResidualAmbient S n = fixedNestedResidualTarget G c ≫ γ ≫ (e(S)).hom) :
    pullback (x ≫ isospectralToResidualAmbient S n) (nestedHilbertToPlaneResidualAmbient S n) ≅
      fixedNestedResidualFiber G c := by
  let P := fixedNestedResidualTarget G c ≫ γ
  have hP : x ≫ isospectralToResidualAmbient S n = P ≫ (e(S)).hom := h.trans (Category.assoc _ _ _).symm
  let j := (IsPullback.of_hasPullback (fixedNestedResidualTarget G c) (α(T))).paste_vert
    (isPullback_nestedHilbertLargerResidualMap_coefficient S T n)
  exact pullback.congrHom hP (nestedHilbertLargerResidualMap_comp_residualAmbientIsoPlane S n).symm ≪≫
    IsLimit.conePointUniqueUpToIso (pullback.isLimit _ _)
      (pullbackIsPullbackOfCompMono P (α(S)) (e(S)).hom) ≪≫ j.isoPullback.symm

/-- The ordinary fibre comparison is a morphism over the base of the family. -/
theorem orderedNestedOrdinaryFixedCoefficientFiberIso_hom_comp_toBase [Algebra ℚ S]
    (G : AffineFamily PlaneVar T (n + 1)) (c : PlaneVar → T)
    (x : Spec (CommRingCat.of T) ⟶ isospectralHilbertScheme S (Nat.succ_pos n))
    (h : x ≫ isospectralToResidualAmbient S n = fixedNestedResidualTarget G c ≫ γ ≫ (e(S)).hom) :
    (orderedNestedOrdinaryFixedCoefficientFiberIso S T n G c x h).hom ≫
      fixedNestedResidualFiberToBase G c =
        pullback.fst (x ≫ isospectralToResidualAmbient S n) (nestedHilbertToPlaneResidualAmbient S n) :=
  congrHom_compMono_hom_comp (fixedNestedResidualTarget G c ≫ γ) (α(S)) (e(S)).hom
    (h.trans (Category.assoc _ _ _).symm)
    (nestedHilbertLargerResidualMap_comp_residualAmbientIsoPlane S n).symm _ _
    ((IsPullback.of_hasPullback (fixedNestedResidualTarget G c) (α(T))).paste_vert
      (isPullback_nestedHilbertLargerResidualMap_coefficient S T n)).isoPullback_inv_fst

variable {T}

/-- The fibre of the actual Haiman projection is the fibre of the equivalent
larger-order presentation. -/
def orderedNestedFirstFiberIsoResidual [Algebra ℚ S] (k : ℕ) {W : Scheme.{u}}
    (x : W ⟶ isospectralHilbertScheme S (Nat.succ_pos (k + 1))) :
    pullback x (orderedNestedFirstToLarge S k) ≅ pullback x (orderedNestedResidualProjection S (k + 1)) :=
  asIso (pullback.map x (orderedNestedFirstToLarge S k) x (orderedNestedResidualProjection S (k + 1))
    (𝟙 _) (orderedNestedPresentationsIso S k).hom (𝟙 _)
    (by simp) (by rw [orderedNestedPresentationsIso_hom_toLarge, Category.comp_id]))

end QtSelection.Geometry.MonomialChart.Atlas
