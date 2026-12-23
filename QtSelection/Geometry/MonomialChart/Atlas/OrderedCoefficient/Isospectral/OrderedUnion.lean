import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedBlocks
import QtSelection.Geometry.MonomialChart.Atlas.CycleMultiplication

/-!
# Appending ordered points over the coefficient base

The concatenation morphism on ordered affine spaces commutes with the
multiplication morphism on characteristic coefficient spaces.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

section Points

variable (S : Type u) [CommRing S] {R : Type u} [CommRing R] [Algebra S R]
variable {n m : ℕ}

@[reassoc (attr := simp)]
theorem orderedPointOf_comp_toBase (p : OrderedLabel.{u} n → R × R) :
    orderedPointOf S p ≫ orderedPointToBase S n =
      Spec.map (CommRingCat.ofHom (algebraMap S R)) :=
  spec_algHom_comp_algebraMap (orderedPointEval S p)

private theorem cycleFormOfCoefficients_orderedPointForm
    (p : OrderedLabel.{u} n → R × R) :
    cycleFormOfCoefficients (fun a : CycleIndex.{u} n ↦ cycleCoefficient a (orderedPointForm p)) =
      orderedPointForm p := by
  rw [orderedPointForm_eq_diagonal]
  apply cycleFormOfCoefficients_form
  simp

/-- Multiplying the two characteristic forms on affine points appends their labels. -/
theorem pullback_lift_orderedPoints_comp_cycleMultiply (p : OrderedLabel.{u} n → R × R)
    (q : OrderedLabel.{u} m → R × R)
    (h : (orderedPointOf S p ≫ orderedCycleMap S n) ≫ cycleCoefficientToBase S n =
      (orderedPointOf S q ≫ orderedCycleMap S m) ≫ cycleCoefficientToBase S m) :
    pullback.lift (orderedPointOf S p ≫ orderedCycleMap S n)
        (orderedPointOf S q ≫ orderedCycleMap S m) h ≫ cycleMultiply S n m =
      orderedPointOf S (orderedAppend p q) ≫ orderedCycleMap S (n + m) := by
  simp only [orderedPointOf_comp_orderedCycleMap]
  rw [pullback_lift_comp_cycleMultiply, eval_cycleMultiplicationHom]
  simp only [MvPolynomial.aeval_X, cycleFormOfCoefficients_orderedPointForm,
    orderedPointForm_orderedAppend]

end Points

variable (S : Type u) [CommRing S] (n m : ℕ)

/-- Two ordered lists of points over the same base. -/
abbrev orderedPointPair : Scheme.{u} :=
  pullback (orderedPointToBase S n) (orderedPointToBase S m)

private abbrev OrderedPairRing := OrderedCoordinateRing S n ⊗[S] OrderedCoordinateRing S m

private abbrev orderedPointPairIso :
    orderedPointPair S n m ≅ Spec (CommRingCat.of (OrderedPairRing S n m)) :=
  pullbackSpecIso S (OrderedCoordinateRing S n) (OrderedCoordinateRing S m)

private def leftPairPoints (i : OrderedLabel.{u} n) : OrderedPairRing S n m × OrderedPairRing S n m :=
  let f : OrderedCoordinateRing S n →ₐ[S] OrderedPairRing S n m :=
    Algebra.TensorProduct.includeLeft
  (f (MvPolynomial.X (i, false)), f (MvPolynomial.X (i, true)))

private def rightPairPoints (i : OrderedLabel.{u} m) : OrderedPairRing S n m × OrderedPairRing S n m :=
  let g : OrderedCoordinateRing S m →ₐ[S] OrderedPairRing S n m :=
    Algebra.TensorProduct.includeRight
  (g (MvPolynomial.X (i, false)), g (MvPolynomial.X (i, true)))

private theorem orderedPointEval_leftPairPoints :
    orderedPointEval S (leftPairPoints S n m) = Algebra.TensorProduct.includeLeft := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, b⟩
  cases b <;> simp [orderedPointEval, leftPairPoints]

private theorem orderedPointEval_rightPairPoints :
    orderedPointEval S (rightPairPoints S n m) = Algebra.TensorProduct.includeRight := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, b⟩
  cases b <;> simp [orderedPointEval, rightPairPoints]

@[reassoc]
private theorem orderedPointPairIso_inv_fst :
    (orderedPointPairIso S n m).inv ≫ pullback.fst _ _ =
      orderedPointOf S (leftPairPoints S n m) := by
  unfold orderedPointOf
  rw [orderedPointEval_leftPairPoints]
  exact pullbackSpecIso_inv_fst S (OrderedCoordinateRing S n) (OrderedCoordinateRing S m)

@[reassoc]
private theorem orderedPointPairIso_inv_snd :
    (orderedPointPairIso S n m).inv ≫ pullback.snd _ _ =
      orderedPointOf S (rightPairPoints S n m) := by
  unfold orderedPointOf
  rw [orderedPointEval_rightPairPoints]
  exact pullbackSpecIso_inv_snd S (OrderedCoordinateRing S n) (OrderedCoordinateRing S m)

/-- Append the two ordered lists over the base. -/
def orderedAppendMap : orderedPointPair S n m ⟶ orderedPointSpace S (n + m) :=
  (orderedPointPairIso S n m).hom ≫
    orderedPointOf S (orderedAppend (leftPairPoints S n m) (rightPairPoints S n m))

/-- On affine points the concatenation morphism evaluates the appended tuple. -/
theorem pullback_lift_orderedPoints_comp_orderedAppendMap
    {R : Type u} [CommRing R] [Algebra S R]
    (p : OrderedLabel.{u} n → R × R) (q : OrderedLabel.{u} m → R × R)
    (h : orderedPointOf S p ≫ orderedPointToBase S n =
      orderedPointOf S q ≫ orderedPointToBase S m) :
    pullback.lift (orderedPointOf S p) (orderedPointOf S q) h ≫ orderedAppendMap S n m =
      orderedPointOf S (orderedAppend p q) := by
  let e := orderedPointPairIso S n m
  let f := Algebra.TensorProduct.productMap (orderedPointEval S p) (orderedPointEval S q)
  let a := Spec.map (CommRingCat.ofHom f.toRingHom)
  have hPair : pullback.lift (orderedPointOf S p) (orderedPointOf S q) h = a ≫ e.inv := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, orderedPointPairIso_inv_fst]
      unfold a orderedPointOf
      rw [orderedPointEval_leftPairPoints]
      exact ((spec_algHom_comp f Algebra.TensorProduct.includeLeft).trans
        (by rw [Algebra.TensorProduct.productMap_left])).symm
    · rw [pullback.lift_snd, Category.assoc, orderedPointPairIso_inv_snd]
      unfold a orderedPointOf
      rw [orderedPointEval_rightPairPoints]
      exact ((spec_algHom_comp f Algebra.TensorProduct.includeRight).trans
        (by rw [Algebra.TensorProduct.productMap_right])).symm
  have hEval : f.comp (orderedPointEval S (orderedAppend (leftPairPoints S n m) (rightPairPoints S n m))) =
      orderedPointEval S (orderedAppend p q) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨⟨k⟩, b⟩
    induction k using Fin.addCases with
    | left i => cases b <;> simp [f, orderedPointEval, orderedAppend, leftPairPoints]
    | right j => cases b <;> simp [f, orderedPointEval, orderedAppend, rightPairPoints]
  rw [hPair]
  change (a ≫ e.inv) ≫ e.hom ≫
    orderedPointOf S (orderedAppend (leftPairPoints S n m) (rightPairPoints S n m)) = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  unfold a orderedPointOf
  rw [spec_algHom_comp, hEval]

/-- Record each block's characteristic coefficients before taking their product. -/
def orderedInputCycles : orderedPointPair S n m ⟶
    pullback (cycleCoefficientToBase S n) (cycleCoefficientToBase S m) :=
  pullback.lift (pullback.fst _ _ ≫ orderedCycleMap S n)
    (pullback.snd _ _ ≫ orderedCycleMap S m) (by
      simp only [Category.assoc, orderedCycleMap_comp_toBase]
      exact pullback.condition)

@[reassoc (attr := simp)]
theorem orderedInputCycles_fst :
    orderedInputCycles S n m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ orderedCycleMap S n :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem orderedInputCycles_snd :
    orderedInputCycles S n m ≫ pullback.snd _ _ = pullback.snd _ _ ≫ orderedCycleMap S m :=
  pullback.lift_snd _ _ _

/-- After forgetting the labels, concatenation becomes multiplication of cycle forms. -/
@[reassoc]
theorem orderedAppendMap_comp_orderedCycleMap :
    orderedAppendMap S n m ≫ orderedCycleMap S (n + m) =
      orderedInputCycles S n m ≫ cycleMultiply S n m := by
  let e := orderedPointPairIso S n m
  let p := leftPairPoints S n m
  let q := rightPairPoints S n m
  have h : (orderedPointOf S p ≫ orderedCycleMap S n) ≫ cycleCoefficientToBase S n =
      (orderedPointOf S q ≫ orderedCycleMap S m) ≫ cycleCoefficientToBase S m := by
    simp only [Category.assoc, orderedCycleMap_comp_toBase, orderedPointOf_comp_toBase]
  have hPair : e.inv ≫ orderedInputCycles S n m =
      pullback.lift (orderedPointOf S p ≫ orderedCycleMap S n)
        (orderedPointOf S q ≫ orderedCycleMap S m) h := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, orderedInputCycles_fst, pullback.lift_fst] using
        orderedPointPairIso_inv_fst_assoc S n m (orderedCycleMap S n)
    · simpa only [Category.assoc, orderedInputCycles_snd, pullback.lift_snd] using
        orderedPointPairIso_inv_snd_assoc S n m (orderedCycleMap S m)
  apply (cancel_epi e.inv).mp
  rw [← Category.assoc e.inv (orderedInputCycles S n m), hPair,
    pullback_lift_orderedPoints_comp_cycleMultiply]
  change e.inv ≫ (e.hom ≫ orderedPointOf S (orderedAppend p q)) ≫
    orderedCycleMap S (n + m) = _
  simp [Category.assoc]

end QtSelection.Geometry.MonomialChart.Atlas
