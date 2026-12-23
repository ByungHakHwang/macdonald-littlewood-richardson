import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedResidualCoefficientPoint

/-!
# Larger family and last label of an affine ordered point
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u


variable (S : Type u) [CommRing S] [Algebra ℚ S]
variable {R : Type u} [CommRing R] [Algebra S R]
variable (n : ℕ)

local notation "hn" => Nat.succ_pos n
local notation "Xn" => isospectralHilbertScheme S hn
local notation "ord" => isospectralToOrderedPoints S hn
local notation "specR" => Spec (CommRingCat.of R)
local notation "Fst(" A ")" => pullback.fst (hilbertToBase A (n + 1)) (hilbertToBase A 1)
local notation "Snd(" A ")" => pullback.snd (hilbertToBase A (n + 1)) (hilbertToBase A 1)
local notation "e" => nestedHilbertResidualAmbientIsoPlane S n

/-- The containing family and last residual point of any affine ordered
point over the coefficient ring, including nonreduced test rings. -/
theorem exists_fixedNestedResidualTarget_of_isospectralAffinePoint (x : specR ⟶ Xn)
    (hBase : x ≫ isospectralToBase S hn = Spec.algebraMap S R) :
    ∃ c : PlaneVar → R, x ≫ isospectralToResidualAmbient S n =
      fixedNestedResidualTarget (familyOfAffineHilbertPoint S (n + 1)
        (x ≫ isospectralToHilbert S hn)) c ≫
        nestedResidualAmbientCoefficientMap S R n ≫ (e).hom := by
  let G := familyOfAffineHilbertPoint S (n + 1) (x ≫ isospectralToHilbert S hn)
  let p := (x ≫ ord) ≫ orderedLastPointMap S n
  have hp : p ≫ Spec.algebraMap S (MvPolynomial PlaneVar S) = Spec.algebraMap S R := by
    dsimp only [p]
    rw [Category.assoc, orderedLastPointMap_overBase S n]
    exact (Category.assoc x _ _).trans
      ((congrArg (x ≫ ·) (isospectralToOrderedPoints_comp_toBase S hn)).trans hBase)
  let g : MvPolynomial PlaneVar S →+* R := (Spec.preimage p).hom
  have hg : g.comp (algebraMap S (MvPolynomial PlaneVar S)) = algebraMap S R := by
    have hMap : Spec.map (CommRingCat.ofHom g) = p := Spec.map_preimage p
    rw [← hMap] at hp
    change Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom (algebraMap S (MvPolynomial PlaneVar S))) =
      Spec.map (CommRingCat.ofHom (algebraMap S R)) at hp
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at hp
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hp)
  let gp : MvPolynomial PlaneVar S →ₐ[S] R :=
    { __ := g, commutes' := fun r ↦ DFunLike.congr_fun hg r }
  let c : PlaneVar → R := fun i ↦ gp (X i)
  have hEval : aeval c = gp := by
    apply algHom_ext
    intro i
    exact aeval_X c i
  have hpoint : p = Spec.map (CommRingCat.ofHom (aeval (R := S) c).toRingHom) := by
    rw [hEval]
    exact (Spec.map_preimage p).symm
  have hFirst : fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap S R n ≫ Fst(S) =
      familyToFerrers (S := S) hn G := by
    rw [nestedResidualAmbientCoefficientMap_fst, ← Category.assoc, fixedNestedResidualTarget,
      pullback.lift_fst]
    exact familyToFerrers_comp_ferrersCoefficientMap S R hn G
  have hSecond : fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap S R n ≫ Snd(S) ≫
      (ferrersSchemeLengthOneIsoPlane S).hom = p := by
    rw [hpoint, ← Category.assoc (nestedResidualAmbientCoefficientMap S R n),
      nestedResidualAmbientCoefficientMap_snd, ← Category.assoc (fixedNestedResidualTarget G c),
      ← Category.assoc (fixedNestedResidualTarget G c), fixedNestedResidualTarget, pullback.lift_snd,
      Category.assoc]
    exact (familyToFerrers_comp_ferrersCoefficientMap_assoc S R Nat.one_pos (AffineFamily.ofPoint c) _).trans
      (familyToFerrers_ofPoint_comp_lengthOneIsoPlane S c)
  refine ⟨c, ?_⟩
  change x ≫ isospectralToResidualAmbient S n =
    fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap S R n ≫ (e).hom
  apply pullback.hom_ext
  · calc
      (x ≫ isospectralToResidualAmbient S n) ≫ pullback.fst _ _ = x ≫ isospectralToHilbert S hn :=
        (Category.assoc _ _ _).trans (congrArg (x ≫ ·) (isospectralToResidualAmbient_fst S n))
      _ = familyToFerrers (S := S) hn G :=
        (familyOfAffineHilbertPoint_classifies S (n + 1) (x ≫ isospectralToHilbert S hn)
          ((Category.assoc _ _ _).trans hBase)).symm
      _ = fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap S R n ≫ Fst(S) :=
        hFirst.symm
      _ = (fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap S R n ≫ (e).hom) ≫
          pullback.fst _ _ :=
        (congrArg (fun f ↦ fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap S R n ≫ f)
          (nestedHilbertResidualAmbientIsoPlane_hom_fst S n)).symm.trans (by simp only [Category.assoc])
  · calc
      (x ≫ isospectralToResidualAmbient S n) ≫ pullback.snd _ _ = p :=
        (Category.assoc _ _ _).trans
          ((congrArg (x ≫ ·) (isospectralToResidualAmbient_snd S n)).trans (Category.assoc _ _ _).symm)
      _ = _ := by
        rw [Category.assoc, Category.assoc, nestedHilbertResidualAmbientIsoPlane_hom_snd]
        exact hSecond.symm

end QtSelection.Geometry.MonomialChart.Atlas
