import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalZero
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedIncidenceGeometry

/-!
# Field data of the vertical-zero ordered nested incidence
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
local notation "X" => orderedNestedVerticalZero K k
local notation "i" => orderedNestedVerticalZeroInclusion K k
local notation "a" => orderedNestedFirstToNested K k
local notation "g" => orderedNestedFirstToLarge K k
local notation "f" => orderedNestedFirstToSmall K k
local notation "o" => orderedNestedFirstFullOrder K k
local notation "H" => nestedHilbertAmbient K (k + 1) ((k + 1) + 1)
local notation "b₁" => hilbertToBase K (k + 1)
local notation "b₂" => hilbertToBase K ((k + 1) + 1)

/-- Forget the ordered labels and the incidence condition to retain the
two ordinary Hilbert points of an ordered nested flag. -/
abbrev orderedNestedFirstToAmbient : orderedNestedFirstScheme K k ⟶ H :=
  a ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1)

instance orderedNestedFirstToAmbient_isFinite : IsFinite (orderedNestedFirstToAmbient K k) := by
  change IsFinite ((schemeReductionι _ ≫ pullback.fst _ _) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1))
  infer_instance

/-- The finite map to the ordinary Hilbert pair, used to test geometric
points of the axis-zero locus by their two embedded families. -/
abbrev orderedNestedVerticalZeroToAmbient : X ⟶ H :=
  i ≫ orderedNestedFirstToAmbient K k

local notation "φ" => orderedNestedVerticalZeroToAmbient K k

instance orderedNestedVerticalZeroToAmbient_isFinite : IsFinite φ := inferInstance

/-- Structural morphism of the ordinary positive-length Hilbert pair. -/
abbrev orderedNestedVerticalZeroAmbientToBase : H ⟶ Spec (CommRingCat.of K) :=
  pullback.fst b₁ b₂ ≫ b₁

local notation "π" => orderedNestedVerticalZeroAmbientToBase K k

instance orderedNestedVerticalZeroAmbientToBase_locallyOfFiniteType : LocallyOfFiniteType π := by
  let : LocallyOfFiniteType b₁ := inferInstanceAs (LocallyOfFiniteType (ferrersToBase K h₁))
  let : LocallyOfFiniteType b₂ := inferInstanceAs (LocallyOfFiniteType (ferrersToBase K h₂))
  change LocallyOfFiniteType (pullback.fst b₁ b₂ ≫ b₁)
  infer_instance

private theorem orderedPointOf_axis_zero {L : Type u} [Field L] [Algebra K L]
    (z : Spec (CommRingCat.of L) ⟶ X) (r : OrderedLabel.{u} ((k + 1) + 1) → L × L)
    (hr : (z ≫ i) ≫ o = orderedPointOf K r) (j : OrderedLabel.{u} ((k + 1) + 1)) : (r j).2 = 0 := by
  let w := z ≫ orderedNestedVerticalZeroToAxis K k
  have h : w ≫ orderedAxisInclusion K (n := (k + 1) + 1) true = orderedPointOf K r := by
    rw [Category.assoc, ← orderedNestedVerticalZero_ordered K k, ← Category.assoc, hr]
  let J := orderedAxisIdeal (n := (k + 1) + 1) K true
  change w ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) = orderedPointOf K r at h
  rw [← Spec.map_preimage w, ← Spec.map_comp, orderedPointOf] at h
  have hv := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  have hX := DFunLike.congr_fun hv (MvPolynomial.X (j, true))
  have hj : MvPolynomial.X (j, true) ∈ J := Ideal.subset_span ⟨j, rfl⟩
  change (Spec.preimage w).hom (Ideal.Quotient.mk J (MvPolynomial.X (j, true))) =
    orderedPointEval K r (MvPolynomial.X (j, true)) at hX
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hj, map_zero] at hX
  simpa [orderedPointEval] using hX.symm

/-- A field point of the ordered nested scheme supplies actual nested
families and the two consecutive ordered support tuples. -/
theorem exists_orderedNestedFirst_fieldData {L : Type u} [Field L] [Algebra K L]
    (t : Spec (CommRingCat.of L) ⟶ orderedNestedFirstScheme K k)
    (hz : (t ≫ orderedNestedFirstToAmbient K k) ≫ π = Spec.algebraMap K L) :
    ∃ (F : AffineFamily PlaneVar L (k + 1)) (G : AffineFamily PlaneVar L ((k + 1) + 1))
      (p : OrderedLabel.{u} (k + 1) → L × L) (q : OrderedLabel.{u} 1 → L × L),
      familyToFerrers (S := K) h₁ F = (t ≫ orderedNestedFirstToAmbient K k) ≫ pullback.fst b₁ b₂ ∧
      familyToFerrers (S := K) h₂ G = (t ≫ orderedNestedFirstToAmbient K k) ≫ pullback.snd b₁ b₂ ∧
      G.ideal ≤ F.ideal ∧ planeFamilyForm F = orderedPointForm p ∧
      planeFamilyForm G = orderedPointForm (orderedAppend p q) ∧
      t ≫ o = orderedPointOf K (orderedAppend p q) := by
  let u := t ≫ f
  let v := t ≫ g
  let m := t ≫ orderedNestedFirstToAmbient K k
  let l := m ≫ pullback.fst b₁ b₂
  let r := m ≫ pullback.snd b₁ b₂
  have hl : l ≫ b₁ = Spec.algebraMap K L := (Category.assoc _ _ _).trans hz
  have hr : r ≫ b₂ = Spec.algebraMap K L := by
    have hCond : pullback.fst b₁ b₂ ≫ b₁ = pullback.snd b₁ b₂ ≫ b₂ := pullback.condition
    calc
      _ = m ≫ pullback.snd b₁ b₂ ≫ b₂ := Category.assoc _ _ _
      _ = _ := (congrArg (m ≫ ·) hCond.symm).trans hz
  have hLeft : u ≫ isospectralToHilbert K h₁ = l := by
    simp only [u, l, m, Category.assoc, ← orderedNestedFirst_toHilbert K k]
  have hRight : v ≫ isospectralToHilbert K h₂ = r := by
    simp only [v, r, m, Category.assoc, orderedNestedFirstToLarge_toHilbert K k,
      nestedHilbertSecondProjection]
  let F := familyOfAffineHilbertPoint K (k + 1) l
  let G := familyOfAffineHilbertPoint K ((k + 1) + 1) r
  have hF : familyToFerrers (S := K) h₁ F = l := familyOfAffineHilbertPoint_classifies K _ l hl
  have hG : familyToFerrers (S := K) h₂ G = r := familyOfAffineHilbertPoint_classifies K _ r hr
  have ho : (t ≫ o) ≫ orderedPointToBase K ((k + 1) + 1) = Spec.algebraMap K L := by
    have hv := (Category.assoc t g (isospectralToOrderedPoints K h₂)).trans
      (congrArg (t ≫ ·) (orderedNestedFirstToLarge_toOrdered K k))
    rw [← hv, Category.assoc, isospectralToOrderedPoints_comp_toBase K h₂]
    change v ≫ isospectralToHilbert K h₂ ≫ b₂ = _
    rw [← Category.assoc, hRight]
    exact hr
  obtain ⟨s, hs⟩ := exists_orderedPointOf_eq_of_over_base K (t ≫ o) ho
  let p (j : OrderedLabel.{u} (k + 1)) := s ⟨Fin.castAdd 1 j.down⟩
  let q (_ : OrderedLabel.{u} 1) := s ⟨Fin.last (k + 1)⟩
  have hp : u ≫ isospectralToOrderedPoints K h₁ = orderedPointOf K p := by
    calc
      _ = t ≫ o ≫ orderedFirstBlockMap K (k + 1) 1 := (Category.assoc _ _ _).trans
        (congrArg (t ≫ ·) (orderedNestedFirstFullOrder_first K k).symm)
      _ = _ := (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ orderedFirstBlockMap K (k + 1) 1) hs).trans
          (orderedPointOf_comp_orderedFirstBlockMap K (k + 1) 1 s))
  have hv : v ≫ isospectralToOrderedPoints K h₂ = orderedPointOf K s :=
    (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (orderedNestedFirstToLarge_toOrdered K k)).trans hs)
  have hI : G.ideal ≤ F.ideal := by
    have h := orderedNestedFirst_geometric_containment K k t
    change (familyOfAffineHilbertPoint K ((k + 1) + 1) (v ≫ isospectralToHilbert K h₂)).ideal ≤
      (familyOfAffineHilbertPoint K (k + 1) (u ≫ isospectralToHilbert K h₁)).ideal at h
    rw [hLeft, hRight] at h
    exact h
  have hForm₁ := (hasIsospectralLift_family_iff K h₁ F p).mp ⟨u, hLeft.trans hF.symm, hp⟩
  have hForm₂ := (hasIsospectralLift_family_iff K h₂ G s).mp ⟨v, hRight.trans hG.symm, hv⟩
  rw [← orderedAppend_prefix_final s] at hForm₂
  exact ⟨F, G, p, q, hF, hG, hI, hForm₁, hForm₂, by
    simpa only [p, q, orderedAppend_prefix_final] using hs⟩

/-- A field point of the closed axis-zero locus supplies actual nested
ideals and the two consecutive ordered support tuples on the axis. -/
theorem exists_orderedNestedVerticalZero_fieldData {L : Type u} [Field L] [Algebra K L]
    (z : Spec (CommRingCat.of L) ⟶ X)
    (hz : (z ≫ φ) ≫ π = Spec.algebraMap K L) :
    ∃ (F : AffineFamily PlaneVar L (k + 1)) (G : AffineFamily PlaneVar L ((k + 1) + 1))
      (p : OrderedLabel.{u} (k + 1) → L × L) (q : OrderedLabel.{u} 1 → L × L),
      familyToFerrers (S := K) h₁ F = (z ≫ φ) ≫ pullback.fst b₁ b₂ ∧
      familyToFerrers (S := K) h₂ G = (z ≫ φ) ≫ pullback.snd b₁ b₂ ∧
      G.ideal ≤ F.ideal ∧ planeFamilyForm F = orderedPointForm p ∧
      planeFamilyForm G = orderedPointForm (orderedAppend p q) ∧
      (∀ j, (p j).2 = 0) ∧ ∀ j, (q j).2 = 0 := by
  have ht : ((z ≫ i) ≫ orderedNestedFirstToAmbient K k) ≫ π = Spec.algebraMap K L := by
    simpa only [Category.assoc] using hz
  obtain ⟨F, G, p, q, hF, hG, hI, hForm₁, hForm₂, hOrder⟩ :=
    exists_orderedNestedFirst_fieldData K k (z ≫ i) ht
  let r : OrderedLabel.{u} ((k + 1) + 1) → L × L := orderedAppend (n := k + 1) (m := 1) p q
  refine ⟨F, G, p, q, by simpa only [Category.assoc] using hF,
    by simpa only [Category.assoc] using hG, hI, hForm₁, hForm₂, ?_, ?_⟩
  · intro j
    have h := orderedPointOf_axis_zero K k z r hOrder (ULift.up (Fin.castAdd 1 j.down))
    change (r ⟨Fin.castAdd 1 j.down⟩).2 = 0 at h
    dsimp only [r] at h
    rwa [orderedAppend_castAdd p q j] at h
  · intro j
    have h := orderedPointOf_axis_zero K k z r hOrder (ULift.up (Fin.natAdd (k + 1) j.down))
    change (r ⟨Fin.natAdd (k + 1) j.down⟩).2 = 0 at h
    dsimp only [r] at h
    rwa [orderedAppend_natAdd p q j] at h

end QtSelection.Geometry.MonomialChart.Atlas
