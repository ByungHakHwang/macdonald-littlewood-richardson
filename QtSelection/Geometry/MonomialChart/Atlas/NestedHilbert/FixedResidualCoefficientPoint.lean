import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualAmbientBaseChange
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedFixedResidualFiber
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedResidualCompatibility

/-!
# The fixed family and last point of an ordered geometric point
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u


variable (S : Type u) [CommRing S]
variable {K : Type u} [Field K] [Algebra S K]
variable (n : ℕ)

local notation "hn" => Nat.succ_pos n
local notation "X" => isospectralHilbertScheme S hn
local notation "ord" => isospectralToOrderedPoints S hn
local notation "specK" => Spec (CommRingCat.of K)
local notation "Fst(" R ")" => pullback.fst (hilbertToBase R (n + 1)) (hilbertToBase R 1)
local notation "Snd(" R ")" => pullback.snd (hilbertToBase R (n + 1)) (hilbertToBase R 1)
local notation "e" => nestedHilbertResidualAmbientIsoPlane S n

/-- Forgetting a fixed residual point after changing coefficients retains
its original containing affine family. -/
theorem fixedNestedResidualTarget_coefficient_fst
    (G : AffineFamily PlaneVar K (n + 1)) (c : PlaneVar → K) :
    fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap S K n ≫ Fst(S) =
      familyToFerrers (S := S) hn G := by
  rw [nestedResidualAmbientCoefficientMap_fst, ← Category.assoc, fixedNestedResidualTarget, pullback.lift_fst]
  exact familyToFerrers_comp_ferrersCoefficientMap S K hn G

private theorem fixedNestedResidualTarget_coefficient_snd_plane
    (G : AffineFamily PlaneVar K (n + 1)) (c : PlaneVar → K) :
    fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap S K n ≫ Snd(S) ≫
      (ferrersSchemeLengthOneIsoPlane S).hom =
      Spec.map (CommRingCat.ofHom (aeval (R := S) c).toRingHom) := by
  rw [← Category.assoc (nestedResidualAmbientCoefficientMap S K n),
    nestedResidualAmbientCoefficientMap_snd, ← Category.assoc (fixedNestedResidualTarget G c),
    ← Category.assoc (fixedNestedResidualTarget G c), fixedNestedResidualTarget, pullback.lift_snd,
    Category.assoc]
  exact (familyToFerrers_comp_ferrersCoefficientMap_assoc S K Nat.one_pos (AffineFamily.ofPoint c) _).trans
    (familyToFerrers_ofPoint_comp_lengthOneIsoPlane S c)

variable [Algebra ℚ S]

/-- Every geometric point of the actual larger ordered scheme gives the
coefficient projection of a fixed containing-family and residual-point target. -/
theorem exists_fixedNestedResidualTarget_of_isospectralPoint (x : specK ⟶ X)
    (hBase : x ≫ isospectralToBase S hn = Spec.algebraMap S K) :
    ∃ (G : AffineFamily PlaneVar K (n + 1)) (c : PlaneVar → K),
      x ≫ isospectralToResidualAmbient S n =
        fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap S K n ≫ (e).hom := by
  let G := familyOfAffineHilbertPoint S (n + 1) (x ≫ isospectralToHilbert S hn)
  have ho : (x ≫ ord) ≫ orderedPointToBase S (n + 1) = Spec.algebraMap S K :=
    (Category.assoc x _ _).trans
      ((congrArg (x ≫ ·) (isospectralToOrderedPoints_comp_toBase S hn)).trans hBase)
  obtain ⟨pts, hpts⟩ := exists_orderedPointOf_eq_of_over_base S (x ≫ ord) ho
  let c (v : PlaneVar) : K := match v with
    | .x => (pts ⟨Fin.last n⟩).1
    | .y => (pts ⟨Fin.last n⟩).2
  refine ⟨G, c, ?_⟩
  apply pullback.hom_ext
  · calc
      (x ≫ isospectralToResidualAmbient S n) ≫ pullback.fst _ _ = x ≫ isospectralToHilbert S hn :=
        (Category.assoc _ _ _).trans (congrArg (x ≫ ·) (isospectralToResidualAmbient_fst S n))
      _ = familyToFerrers (S := S) hn G :=
        (familyOfAffineHilbertPoint_classifies S (n + 1) (x ≫ isospectralToHilbert S hn)
          ((Category.assoc _ _ _).trans hBase)).symm
      _ = fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap S K n ≫ Fst(S) :=
        (fixedNestedResidualTarget_coefficient_fst S n G c).symm
      _ = (fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap S K n ≫ (e).hom) ≫
          pullback.fst _ _ :=
        (congrArg (fun f ↦ fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap S K n ≫ f)
          (nestedHilbertResidualAmbientIsoPlane_hom_fst S n)).symm.trans (by simp only [Category.assoc])
  · calc
      (x ≫ isospectralToResidualAmbient S n) ≫ pullback.snd _ _ = (x ≫ ord) ≫ orderedLastPointMap S n :=
        (Category.assoc _ _ _).trans
          ((congrArg (x ≫ ·) (isospectralToResidualAmbient_snd S n)).trans (Category.assoc _ _ _).symm)
      _ = Spec.map (CommRingCat.ofHom (aeval (R := S) c).toRingHom) :=
        (congrArg (· ≫ orderedLastPointMap S n) hpts).trans (orderedPointOf_comp_orderedLastPointMap S n pts)
      _ = fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap S K n ≫ Snd(S) ≫
          (ferrersSchemeLengthOneIsoPlane S).hom :=
        (fixedNestedResidualTarget_coefficient_snd_plane S n G c).symm
      _ = (fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap S K n ≫ (e).hom) ≫
          pullback.snd _ _ :=
        (congrArg (fun f ↦ fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap S K n ≫ f)
          (nestedHilbertResidualAmbientIsoPlane_hom_snd S n)).symm.trans (by simp only [Category.assoc])

end QtSelection.Geometry.MonomialChart.Atlas
