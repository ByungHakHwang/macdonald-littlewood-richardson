import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalDiagonal
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalZeroFieldData

/-!
# Field points of the ordered nested vertical diagonal
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)
open CycleForm (planeFamilyForm)

universe u


variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)

local notation "h₁" => Nat.succ_pos k
local notation "h₂" => Nat.succ_pos (k + 1)
local notation "Y" => orderedNestedVerticalDiagonal K k
local notation "i" => orderedNestedVerticalDiagonalInclusion K k
local notation "o" => orderedNestedFirstFullOrder K k
local notation "δ" => orderedVerticalDiagonalInclusion K (k + 1)
local notation "H" => nestedHilbertAmbient K (k + 1) ((k + 1) + 1)
local notation "b₁" => hilbertToBase K (k + 1)
local notation "b₂" => hilbertToBase K ((k + 1) + 1)
local notation "π" => orderedNestedVerticalZeroAmbientToBase K k

abbrev orderedNestedVerticalDiagonalToAmbient : Y ⟶ H :=
  i ≫ orderedNestedFirstToAmbient K k

local notation "φ" => orderedNestedVerticalDiagonalToAmbient K k

instance orderedNestedVerticalDiagonalToAmbient_isFinite : IsFinite φ := inferInstance

private theorem orderedPointOf_verticalDiagonal {L : Type u} [Field L] [Algebra K L]
    (z : Spec (CommRingCat.of L) ⟶ Y) (r : OrderedLabel.{u} ((k + 1) + 1) → L × L)
    (hr : (z ≫ i) ≫ o = orderedPointOf K r) (j : Fin (k + 1)) :
    (r (ULift.up j.castSucc)).2 = (r (ULift.up (Fin.last (k + 1)))).2 := by
  let w := z ≫ pullback.snd (o) (δ)
  have h : w ≫ δ = orderedPointOf K r := by
    change (z ≫ pullback.snd o δ) ≫ δ = _
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    exact hr
  let I := orderedVerticalDiagonalIdeal K (k + 1)
  change w ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = orderedPointOf K r at h
  rw [← Spec.map_preimage w, ← Spec.map_comp, orderedPointOf] at h
  have hRing := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  let d := orderedVerticalDifference K (k + 1) j
  have hd : d ∈ I := Ideal.subset_span ⟨j, rfl⟩
  have hD := DFunLike.congr_fun hRing d
  change (Spec.preimage w).hom (Ideal.Quotient.mk I d) = orderedPointEval K r d at hD
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hd, map_zero] at hD
  exact sub_eq_zero.mp (by simpa [d, orderedVerticalDifference, orderedPointEval] using hD.symm)

/-- The field data of a diagonal point have a common vertical coordinate
throughout the two ordered support tuples. -/
theorem exists_orderedNestedVerticalDiagonal_fieldData {L : Type u} [Field L] [Algebra K L]
    (z : Spec (CommRingCat.of L) ⟶ Y) (hz : (z ≫ φ) ≫ π = Spec.algebraMap K L) :
    ∃ (F : AffineFamily PlaneVar L (k + 1)) (G : AffineFamily PlaneVar L ((k + 1) + 1))
      (p : OrderedLabel.{u} (k + 1) → L × L) (q : OrderedLabel.{u} 1 → L × L) (v : L),
      familyToFerrers (S := K) h₁ F = (z ≫ φ) ≫ pullback.fst b₁ b₂ ∧
      familyToFerrers (S := K) h₂ G = (z ≫ φ) ≫ pullback.snd b₁ b₂ ∧
      G.ideal ≤ F.ideal ∧ planeFamilyForm F = orderedPointForm p ∧
      planeFamilyForm G = orderedPointForm (orderedAppend p q) ∧
      (∀ j, (p j).2 = v) ∧ ∀ j, (q j).2 = v := by
  have ht : ((z ≫ i) ≫ orderedNestedFirstToAmbient K k) ≫ π = Spec.algebraMap K L := by
    simpa only [Category.assoc] using hz
  obtain ⟨F, G, p, q, hF, hG, hI, hForm₁, hForm₂, hOrder⟩ :=
    exists_orderedNestedFirst_fieldData K k (z ≫ i) ht
  let r : OrderedLabel.{u} ((k + 1) + 1) → L × L := orderedAppend (n := k + 1) (m := 1) p q
  refine ⟨F, G, p, q, (q (ULift.up 0)).2, by simpa only [Category.assoc] using hF,
    by simpa only [Category.assoc] using hG, hI, hForm₁, hForm₂, ?_, ?_⟩
  · intro j
    have h := orderedPointOf_verticalDiagonal K k z r hOrder j.down
    let last : OrderedLabel.{u} 1 := ULift.up 0
    change (r ⟨Fin.castAdd 1 j.down⟩).2 = (r ⟨Fin.natAdd (k + 1) last.down⟩).2 at h
    dsimp only [r] at h
    rwa [orderedAppend_castAdd p q j, orderedAppend_natAdd p q last] at h
  · intro j
    rw [Subsingleton.elim j (ULift.up 0)]

end QtSelection.Geometry.MonomialChart.Atlas
