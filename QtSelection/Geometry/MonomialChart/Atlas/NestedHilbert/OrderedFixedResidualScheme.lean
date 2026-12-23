import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualFiberBaseChange
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedResidualChartMorphism

/-!
# Scheme-theoretic geometric fibres of the ordered nested projection

The ordinary fixed fibres are reduced. Each local stalk point factors
through a polynomial chart, so its local ring embeds into a reduced stalk.
Consequently the ordered reduction retains the full scheme-theoretic fibre.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily
open QuadraticChart (PlaneVar)

universe u

set_option backward.isDefEq.respectTransparency false

private theorem isIso_stalkClosedPointTo_fromSpecStalk (F : Scheme.{u}) (x : F) :
    IsIso (Scheme.stalkClosedPointTo (F.fromSpecStalk x)) := by
  rw [Scheme.stalkClosedPointTo_fromSpecStalk]
  infer_instance

/-- A fixed residual fibre over a field is reduced. -/
instance fixedNestedResidualFiber_isReduced {K : Type u} [Field K] {n : ℕ}
    (G : AffineFamily PlaneVar K (n + 1)) (c : PlaneVar → K) :
    IsReduced (fixedNestedResidualFiber G c) := by
  classical
  let F := fixedNestedResidualFiber G c
  let b := (Module.finBasis K (residualPointSocle G c)).reindex Equiv.ulift.{u}.symm
  have h (x : F) : _root_.IsReduced (F.presheaf.stalk x) := by
    let R := F.presheaf.stalk x
    let z := F.fromSpecStalk x
    let _ : Algebra K R := affinePointAlgebra (z ≫ fixedNestedResidualFiberToBase G c)
    have hz : z ≫ fixedNestedResidualFiberToBase G c = Spec.algebraMap K R :=
      (affinePointAlgebra_map (z ≫ fixedNestedResidualFiberToBase G c)).symm
    obtain ⟨i, hi⟩ := fixedNestedResidualFiber_exists_chart G c b R z hz
    obtain ⟨p, hp, _⟩ := (fixedNestedResidualFiberChartMap_existsUnique_factor G c b (R := R) i z hz).2 hi
    let j := fixedNestedResidualFiberChartMap G c b i
    let q := IsLocalRing.closedPoint R
    have hp' : p ≫ j = z := hp
    have hx : j (p q) = x :=
      (congrArg (fun m : Spec R ⟶ F ↦ m q) hp').trans (Scheme.fromSpecStalk_closedPoint (X := F))
    have hIso' : IsIso (Scheme.stalkClosedPointTo (p ≫ j)) :=
      (congrArg (fun m : Spec R ⟶ F ↦ IsIso (Scheme.stalkClosedPointTo m)) hp').mpr
        (isIso_stalkClosedPointTo_fromSpecStalk F x)
    have hIso : IsIso (j.stalkMap (p q) ≫ Scheme.stalkClosedPointTo p) :=
      (Scheme.stalkClosedPointTo_comp p j) ▸ hIso'
    have hInj : Function.Injective (j.stalkMap (p q)).hom := fun a a' hEq ↦
      (asIso (j.stalkMap (p q) ≫ Scheme.stalkClosedPointTo p)).commRingCatIsoToRingEquiv.injective
        (congrArg (Scheme.stalkClosedPointTo p).hom hEq)
    have hred : _root_.IsReduced (F.presheaf.stalk (j (p q))) :=
      isReduced_of_injective (j.stalkMap (p q)).hom hInj
    exact hx ▸ hred
  exact @isReduced_of_isReduced_stalk F h

/-- The actual fibre with specified containing ideal and last label, after
any extension of the coefficient base to a field. -/
def orderedNestedFirstFiberIso_fixedResidual
    (S : Type u) [CommRing S] [Algebra ℚ S] {K : Type u} [Field K] [Algebra S K] (k : ℕ)
    (x : Spec (CommRingCat.of K) ⟶ isospectralHilbertScheme S (Nat.succ_pos (k + 1)))
    (G : AffineFamily PlaneVar K (k + 2)) (c : PlaneVar → K)
    (h : x ≫ isospectralToResidualAmbient S (k + 1) =
      fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap S K (k + 1) ≫
        (nestedHilbertResidualAmbientIsoPlane S (k + 1)).hom) :
    pullback x (orderedNestedFirstToLarge S k) ≅ fixedNestedResidualFiber G c := by
  let j := orderedNestedOrdinaryFixedCoefficientFiberIso S K (k + 1) G c x h
  let : IsReduced (pullback (x ≫ isospectralToResidualAmbient S (k + 1))
      (nestedHilbertToPlaneResidualAmbient S (k + 1))) := isReduced_of_isOpenImmersion j.hom
  exact orderedNestedFirstFiberIsoResidual S k x ≪≫ orderedNestedResidualFiberIso S (k + 1) x ≪≫ j

/-- Every geometric fibre of Haiman's actual ordered nested projection is
the scheme classifying a split line in the socle at the last labelled point. -/
theorem exists_orderedNestedFirstFiberIso_fixedResidual
    (S : Type u) [CommRing S] [Algebra ℚ S] {K : Type u} [Field K] {k : ℕ}
    (x : Spec (CommRingCat.of K) ⟶ isospectralHilbertScheme S (Nat.succ_pos (k + 1))) :
    ∃ (G : AffineFamily PlaneVar K (k + 2)) (c : PlaneVar → K),
      Nonempty (pullback x (orderedNestedFirstToLarge S k) ≅ fixedNestedResidualFiber G c) := by
  let _ : Algebra S K := affinePointAlgebra (x ≫ isospectralToBase S (Nat.succ_pos (k + 1)))
  have hx : x ≫ isospectralToBase S (Nat.succ_pos (k + 1)) = Spec.algebraMap S K :=
    (affinePointAlgebra_map (x ≫ isospectralToBase S (Nat.succ_pos (k + 1)))).symm
  obtain ⟨G, c, h⟩ := exists_fixedNestedResidualTarget_of_isospectralPoint S (k + 1) x hx
  exact ⟨G, c, ⟨orderedNestedFirstFiberIso_fixedResidual S k x G c h⟩⟩

end QtSelection.Geometry.MonomialChart.Atlas
