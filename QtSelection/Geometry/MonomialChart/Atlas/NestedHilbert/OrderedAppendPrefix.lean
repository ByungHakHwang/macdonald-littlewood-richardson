import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedSplit

/-!
# The prefix of concatenated ordered labels
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u


variable (S : Type u) [CommRing S]

private def selectLabels {a b : ℕ} (f : OrderedLabel.{u} a → OrderedLabel.{u} b) :
    orderedPointSpace S b ⟶ orderedPointSpace S a :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := S)
    (fun i : OrderedLabel.{u} a × Bool ↦ (f i.1, i.2))).toRingHom)

private theorem selectLabels_comp {a b c : ℕ}
    (f : OrderedLabel.{u} b → OrderedLabel.{u} c) (g : OrderedLabel.{u} a → OrderedLabel.{u} b) :
    selectLabels S f ≫ selectLabels S g = selectLabels S (f ∘ g) := by
  unfold selectLabels
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · rintro ⟨i, b⟩
    simp

variable (n m : ℕ)

local notation "f₁" => pullback.fst (orderedPointToBase S n) (orderedPointToBase S (m + 1))
local notation "f₂" => pullback.snd (orderedPointToBase S n) (orderedPointToBase S (m + 1))
local notation "drop" => orderedFirstBlockMap S m 1

/-- Keep the first block and omit the final member of the second block. -/
def orderedPairPrefix : orderedPointPair S n (m + 1) ⟶ orderedPointPair S n m :=
  pullback.lift f₁ (f₂ ≫ drop) (by
    rw [Category.assoc, orderedFirstBlockMap_comp_toBase, pullback.condition])

@[reassoc (attr := simp)]
theorem orderedPairPrefix_fst :
    orderedPairPrefix S n m ≫ pullback.fst _ _ = f₁ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem orderedPairPrefix_snd :
    orderedPairPrefix S n m ≫ pullback.snd _ _ = f₂ ≫ drop :=
  pullback.lift_snd _ _ _

private theorem orderedPrefix_comp_first :
    orderedFirstBlockMap S (n + m) 1 ≫ orderedFirstBlockMap S n m =
      orderedFirstBlockMap S n (m + 1) := by
  change selectLabels S (fun i : OrderedLabel.{u} (n + m) ↦ ⟨Fin.castAdd 1 i.down⟩) ≫
    selectLabels S (fun i : OrderedLabel.{u} n ↦ ⟨Fin.castAdd m i.down⟩) =
      selectLabels S (fun i : OrderedLabel.{u} n ↦ ⟨Fin.castAdd (m + 1) i.down⟩)
  rw [selectLabels_comp]
  congr 1

private theorem orderedPrefix_comp_second :
    orderedFirstBlockMap S (n + m) 1 ≫ orderedSecondBlockMap S n m =
      orderedSecondBlockMap S n (m + 1) ≫ drop := by
  change selectLabels S (fun i : OrderedLabel.{u} (n + m) ↦ ⟨Fin.castAdd 1 i.down⟩) ≫
    selectLabels S (fun j : OrderedLabel.{u} m ↦ ⟨Fin.natAdd n j.down⟩) =
      selectLabels S (fun j : OrderedLabel.{u} (m + 1) ↦ ⟨Fin.natAdd n j.down⟩) ≫
        selectLabels S (fun j : OrderedLabel.{u} m ↦ ⟨Fin.castAdd 1 j.down⟩)
  rw [selectLabels_comp, selectLabels_comp]
  congr 1

/-- Appending the shortened blocks gives exactly the prefix of the full
appended tuple. This is an equality of scheme morphisms. -/
theorem orderedAppendMap_comp_prefix :
    orderedAppendMap S n (m + 1) ≫ orderedFirstBlockMap S (n + m) 1 =
      orderedPairPrefix S n m ≫ orderedAppendMap S n m := by
  let : IsIso (orderedBlockSplitMap S n m) := (orderedAppendIso S n m).isIso_inv
  apply (cancel_mono (orderedBlockSplitMap S n m)).mp
  apply pullback.hom_ext
  · simp only [Category.assoc, orderedBlockSplitMap_fst, orderedPrefix_comp_first,
      orderedAppendMap_comp_orderedFirstBlockMap, orderedPairPrefix_fst]
  · simp only [Category.assoc, orderedBlockSplitMap_snd, orderedPrefix_comp_second,
      orderedAppendMap_comp_orderedSecondBlockMap_assoc, orderedAppendMap_comp_orderedSecondBlockMap,
      orderedPairPrefix_snd]

end QtSelection.Geometry.MonomialChart.Atlas
