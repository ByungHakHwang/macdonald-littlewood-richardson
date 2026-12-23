import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedUnion

/-!
# Splitting ordered coordinate lists

Concatenation identifies the relative product of the two ordered point
spaces with the ordered point space of their combined length. The
projections of the inverse select the specified labels in each block.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] (n m : ℕ)

/-- Extract the first block of labels of an ordered point. -/
def orderedFirstBlockMap : orderedPointSpace S (n + m) ⟶ orderedPointSpace S n :=
  orderedSelectMap S (fun i ↦ ⟨Fin.castAdd m i.down⟩)

/-- Extract the second block of labels of an ordered point. -/
def orderedSecondBlockMap : orderedPointSpace S (n + m) ⟶ orderedPointSpace S m :=
  orderedSelectMap S (fun j ↦ ⟨Fin.natAdd n j.down⟩)

private theorem orderedSelectMap_comp_toBase {a b : ℕ}
    (σ : OrderedLabel.{u} a → OrderedLabel.{u} b) :
    orderedSelectMap S σ ≫ orderedPointToBase S a = orderedPointToBase S b :=
  spec_algHom_comp_algebraMap (MvPolynomial.rename (R := S) fun i : OrderedLabel.{u} a × Bool ↦ (σ i.1, i.2))

@[reassoc (attr := simp)]
theorem orderedFirstBlockMap_comp_toBase :
    orderedFirstBlockMap S n m ≫ orderedPointToBase S n = orderedPointToBase S (n + m) :=
  orderedSelectMap_comp_toBase S _

@[reassoc (attr := simp)]
theorem orderedSecondBlockMap_comp_toBase :
    orderedSecondBlockMap S n m ≫ orderedPointToBase S m = orderedPointToBase S (n + m) :=
  orderedSelectMap_comp_toBase S _

@[reassoc (attr := simp)]
theorem orderedPointOf_comp_orderedFirstBlockMap {R : Type u} [CommRing R] [Algebra S R]
    (p : OrderedLabel.{u} (n + m) → R × R) :
    orderedPointOf S p ≫ orderedFirstBlockMap S n m =
      orderedPointOf S (fun i : OrderedLabel.{u} n ↦ p ⟨Fin.castAdd m i.down⟩) :=
  orderedPointOf_comp_orderedSelectMap S _ p

@[reassoc (attr := simp)]
theorem orderedPointOf_comp_orderedSecondBlockMap {R : Type u} [CommRing R] [Algebra S R]
    (p : OrderedLabel.{u} (n + m) → R × R) :
    orderedPointOf S p ≫ orderedSecondBlockMap S n m =
      orderedPointOf S (fun j : OrderedLabel.{u} m ↦ p ⟨Fin.natAdd n j.down⟩) :=
  orderedPointOf_comp_orderedSelectMap S _ p

/-- Selecting both blocks gives a map to their relative product. -/
def orderedBlockSplitMap : orderedPointSpace S (n + m) ⟶ orderedPointPair S n m :=
  pullback.lift (orderedFirstBlockMap S n m) (orderedSecondBlockMap S n m) (by simp)

@[reassoc (attr := simp)]
theorem orderedBlockSplitMap_fst :
    orderedBlockSplitMap S n m ≫ pullback.fst _ _ = orderedFirstBlockMap S n m :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem orderedBlockSplitMap_snd :
    orderedBlockSplitMap S n m ≫ pullback.snd _ _ = orderedSecondBlockMap S n m :=
  pullback.lift_snd _ _ _

private def universalOrderedCoordinates (r : ℕ) (i : OrderedLabel.{u} r) :
    OrderedCoordinateRing S r × OrderedCoordinateRing S r :=
  (MvPolynomial.X (i, false), MvPolynomial.X (i, true))

private theorem orderedPointOf_universalOrderedCoordinates (r : ℕ) :
    orderedPointOf S (universalOrderedCoordinates S r) = 𝟙 (orderedPointSpace S r) := by
  have h : orderedPointEval S (universalOrderedCoordinates S r) =
      AlgHom.id S (OrderedCoordinateRing S r) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    cases j <;> simp [orderedPointEval, universalOrderedCoordinates]
  unfold orderedPointOf
  rw [h]
  exact Scheme.Spec.map_id _

/-- Reassembling the selected blocks restores the original ordered point. -/
@[reassoc (attr := simp)]
theorem orderedBlockSplitMap_comp_orderedAppendMap :
    orderedBlockSplitMap S n m ≫ orderedAppendMap S n m = 𝟙 _ := by
  let r := universalOrderedCoordinates S (n + m)
  let p (i : OrderedLabel.{u} n) := r ⟨Fin.castAdd m i.down⟩
  let q (j : OrderedLabel.{u} m) := r ⟨Fin.natAdd n j.down⟩
  have h : orderedPointOf S p ≫ orderedPointToBase S n =
      orderedPointOf S q ≫ orderedPointToBase S m := by
    simp only [orderedPointOf_comp_toBase]
  have hSplit : orderedBlockSplitMap S n m = pullback.lift (orderedPointOf S p) (orderedPointOf S q) h := by
    apply pullback.hom_ext
    · rw [orderedBlockSplitMap_fst, pullback.lift_fst]
      simpa only [r, orderedPointOf_universalOrderedCoordinates, Category.id_comp] using
        orderedPointOf_comp_orderedFirstBlockMap S n m r
    · rw [orderedBlockSplitMap_snd, pullback.lift_snd]
      simpa only [r, orderedPointOf_universalOrderedCoordinates, Category.id_comp] using
        orderedPointOf_comp_orderedSecondBlockMap S n m r
  have hr : orderedAppend p q = r := by
    funext k
    rcases k with ⟨i⟩
    induction i using Fin.addCases with
    | left i => exact orderedAppend_castAdd p q ⟨i⟩
    | right j => exact orderedAppend_natAdd p q ⟨j⟩
  rw [hSplit, pullback_lift_orderedPoints_comp_orderedAppendMap, hr]
  exact orderedPointOf_universalOrderedCoordinates S (n + m)

private theorem orderedAppendMap_blockMaps :
    orderedAppendMap S n m ≫ orderedFirstBlockMap S n m = pullback.fst _ _ ∧
      orderedAppendMap S n m ≫ orderedSecondBlockMap S n m = pullback.snd _ _ := by
  let A := OrderedCoordinateRing S n
  let B := OrderedCoordinateRing S m
  let e : orderedPointPair S n m ≅ Spec (CommRingCat.of (A ⊗[S] B)) := pullbackSpecIso S A B
  let f : A →ₐ[S] A ⊗[S] B := Algebra.TensorProduct.includeLeft
  let g : B →ₐ[S] A ⊗[S] B := Algebra.TensorProduct.includeRight
  let p (i : OrderedLabel.{u} n) := (f (MvPolynomial.X (i, false)), f (MvPolynomial.X (i, true)))
  let q (j : OrderedLabel.{u} m) := (g (MvPolynomial.X (j, false)), g (MvPolynomial.X (j, true)))
  have hp : orderedPointEval S p = f := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    cases j <;> simp [orderedPointEval, p]
  have hq : orderedPointEval S q = g := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    cases j <;> simp [orderedPointEval, q]
  have hFst : e.inv ≫ pullback.fst _ _ = orderedPointOf S p := by
    unfold orderedPointOf
    rw [hp]
    exact pullbackSpecIso_inv_fst S A B
  have hSnd : e.inv ≫ pullback.snd _ _ = orderedPointOf S q := by
    unfold orderedPointOf
    rw [hq]
    exact pullbackSpecIso_inv_snd S A B
  have h : orderedPointOf S p ≫ orderedPointToBase S n =
      orderedPointOf S q ≫ orderedPointToBase S m := by
    simp only [orderedPointOf_comp_toBase]
  have hPair : e.inv = pullback.lift (orderedPointOf S p) (orderedPointOf S q) h := by
    apply pullback.hom_ext
    · simpa only [pullback.lift_fst] using hFst
    · simpa only [pullback.lift_snd] using hSnd
  have hApp : e.inv ≫ orderedAppendMap S n m = orderedPointOf S (orderedAppend p q) := by
    rw [hPair, pullback_lift_orderedPoints_comp_orderedAppendMap]
  constructor
  · apply (cancel_epi e.inv).mp
    rw [← Category.assoc, hApp, orderedPointOf_comp_orderedFirstBlockMap, hFst]
    simp only [orderedAppend_castAdd]
  · apply (cancel_epi e.inv).mp
    rw [← Category.assoc, hApp, orderedPointOf_comp_orderedSecondBlockMap, hSnd]
    simp only [orderedAppend_natAdd]

@[reassoc (attr := simp)]
theorem orderedAppendMap_comp_orderedFirstBlockMap :
    orderedAppendMap S n m ≫ orderedFirstBlockMap S n m = pullback.fst _ _ :=
  (orderedAppendMap_blockMaps S n m).1

@[reassoc (attr := simp)]
theorem orderedAppendMap_comp_orderedSecondBlockMap :
    orderedAppendMap S n m ≫ orderedSecondBlockMap S n m = pullback.snd _ _ :=
  (orderedAppendMap_blockMaps S n m).2

/-- Selecting the blocks from an appended point restores the original pair. -/
@[reassoc (attr := simp)]
theorem orderedAppendMap_comp_orderedBlockSplitMap :
    orderedAppendMap S n m ≫ orderedBlockSplitMap S n m = 𝟙 _ := by
  apply pullback.hom_ext <;> simp

/-- The ordered point space of the combined length is the product of the ordered blocks. -/
def orderedAppendIso : orderedPointPair S n m ≅ orderedPointSpace S (n + m) where
  hom := orderedAppendMap S n m
  inv := orderedBlockSplitMap S n m
  hom_inv_id := orderedAppendMap_comp_orderedBlockSplitMap S n m
  inv_hom_id := orderedBlockSplitMap_comp_orderedAppendMap S n m

instance orderedAppendMap_isIso : IsIso (orderedAppendMap S n m) :=
  (orderedAppendIso S n m).isIso_hom

end QtSelection.Geometry.MonomialChart.Atlas
