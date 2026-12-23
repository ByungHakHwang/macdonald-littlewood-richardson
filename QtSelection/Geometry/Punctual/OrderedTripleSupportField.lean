import QtSelection.Geometry.Punctual.SupportTripleField
import QtSelection.Geometry.Punctual.OrderedTripleFieldData
import QtSelection.Geometry.SupportPattern

/-!
# Parameter field of a point of the ordered union triple
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart CycleForm OrderedSupport

universe u

noncomputable section

variable {K L : Type u} [Field K] [CharZero K] [Field L] [Algebra K L] {n m : ℕ}

private def transferLength {a b : ℕ} (h : a = b) (F : AffineFamily PlaneVar L a) :
    AffineFamily PlaneVar L b := h ▸ F

private theorem transferLength_form {a b : ℕ} (h : a = b) (F : AffineFamily PlaneVar L a) :
    planeFamilyForm (transferLength h F) = planeFamilyForm F := by subst b; rfl

omit [CharZero K] in
private theorem transferLength_isDefinedOver {a b : ℕ} (h : a = b) (F : AffineFamily PlaneVar L a)
    (E : IntermediateField K L) : (transferLength h F).IsDefinedOver E ↔ F.IsDefinedOver E := by
  subst b
  rfl

private theorem orderedUnionTripleToAmbient_descends_of_families
    (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
    (z : Spec (CommRingCat.of L) ⟶ orderedUnionTriple K hn hm h)
    (F : AffineFamily PlaneVar L n) (G : AffineFamily PlaneVar L m)
    (H : AffineFamily PlaneVar L (n + m)) (E : IntermediateField K L)
    (hf : (z ≫ orderedUnionTripleToLeftInput K hn hm h) ≫ isospectralToHilbert K hn =
      familyToFerrers (S := K) hn F)
    (hg : (z ≫ orderedUnionTripleToRightInput K hn hm h) ≫ isospectralToHilbert K hm =
      familyToFerrers (S := K) hm G)
    (hh : (z ≫ orderedUnionTripleToOutput K hn hm h) ≫ isospectralToHilbert K h =
      familyToFerrers (S := K) h H)
    (hF : F.IsDefinedOver E) (hG : G.IsDefinedOver E) (hH : H.IsDefinedOver E) :
    ∃ y : Spec (CommRingCat.of E) ⟶ unionGraphAmbient K hn hm h,
      Spec.algebraMap E L ≫ y = z ≫ orderedUnionTripleToAmbient K hn hm h := by
  obtain ⟨F₀, hF₀⟩ := hF
  obtain ⟨G₀, hG₀⟩ := hG
  obtain ⟨H₀, hH₀⟩ := hH
  let l := familyToFerrers (S := K) hn F₀
  let r := familyToFerrers (S := K) hm G₀
  let o := familyToFerrers (S := K) h H₀
  have hL : l ≫ ferrersToBase K hn = Spec.algebraMap K E := familyToFerrers_over_base hn F₀
  have hR : r ≫ ferrersToBase K hm = Spec.algebraMap K E := familyToFerrers_over_base hm G₀
  have hO : o ≫ ferrersToBase K h = Spec.algebraMap K E := familyToFerrers_over_base h H₀
  let a := pullback.lift l r (hL.trans hR.symm)
  have ha : a ≫ inputPairToBase K hn hm = Spec.algebraMap K E := by
    unfold inputPairToBase
    rw [pullback.lift_fst_assoc, hL]
  let y := pullback.lift a o (ha.trans hO.symm)
  have hL' : Spec.algebraMap E L ≫ l = familyToFerrers (S := K) hn F := by
    have e := familyToFerrers_natural (S := K) hn F₀ E.val
    change familyToFerrers (S := K) hn (F₀.baseChange (algebraMap E L)) = Spec.algebraMap E L ≫ l at e
    rwa [hF₀, eq_comm] at e
  have hR' : Spec.algebraMap E L ≫ r = familyToFerrers (S := K) hm G := by
    have e := familyToFerrers_natural (S := K) hm G₀ E.val
    change familyToFerrers (S := K) hm (G₀.baseChange (algebraMap E L)) = Spec.algebraMap E L ≫ r at e
    rwa [hG₀, eq_comm] at e
  have hO' : Spec.algebraMap E L ≫ o = familyToFerrers (S := K) h H := by
    have e := familyToFerrers_natural (S := K) h H₀ E.val
    change familyToFerrers (S := K) h (H₀.baseChange (algebraMap E L)) = Spec.algebraMap E L ≫ o at e
    rwa [hH₀, eq_comm] at e
  refine ⟨y, ?_⟩
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [y, a, Category.assoc, pullback.lift_fst,
        orderedUnionTripleToAmbient_fst_assoc, isospectralPairToHilbert_fst]
      exact hL'.trans (by simpa only [orderedUnionTripleToLeftInput, Category.assoc] using hf.symm)
    · simp only [y, a, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd,
        orderedUnionTripleToAmbient_fst_assoc, isospectralPairToHilbert_snd]
      exact hR'.trans (by simpa only [orderedUnionTripleToRightInput, Category.assoc] using hg.symm)
  · calc
      _ = Spec.algebraMap E L ≫ o := by simp only [y, Category.assoc, pullback.lift_snd]
      _ = familyToFerrers (S := K) h H := hO'
      _ = (z ≫ orderedUnionTripleToOutput K hn hm h) ≫ isospectralToHilbert K h := hh.symm
      _ = _ := (Category.assoc ..).trans
        ((congrArg (z ≫ ·) (orderedUnionTripleToAmbient_snd K hn hm h).symm).trans
          (Category.assoc ..).symm)

/-- The Hilbert image of an ordered union triple point descends to a field
bounded by its exact support budget, retaining the ordered input labels. -/
theorem exists_orderedUnionTriple_fieldDescent [IsAlgClosed L] [DecidableEq L]
    (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
    (z : Spec (CommRingCat.of L) ⟶ orderedUnionTriple K hn hm h)
    (hz : z ≫ orderedUnionTripleToBase K hn hm h = Spec.algebraMap K L) :
    ∃ (E : IntermediateField K L) (y : Spec (CommRingCat.of E) ⟶ unionGraphAmbient K hn hm h)
      (p : OrderedLabel.{u} n → L × L) (q : OrderedLabel.{u} m → L × L),
      Algebra.trdeg K E ≤ dimensionBudget (orderedLeftMultiplicity p q) (orderedRightMultiplicity p q) ∧
      Spec.algebraMap E L ≫ y = z ≫ orderedUnionTripleToAmbient K hn hm h ∧
      (z ≫ orderedUnionTripleToLeftInput K hn hm h) ≫ isospectralToOrderedPoints K hn = orderedPointOf K p ∧
      (z ≫ orderedUnionTripleToRightInput K hn hm h) ≫ isospectralToOrderedPoints K hm = orderedPointOf K q := by
  classical
  let hInfinite : Infinite K := Infinite.of_injective (fun k : ℕ ↦ (k : K)) Nat.cast_injective
  let hCharZero : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨F, G, H, p, q, hF, hG, hH, hp, hq, _, hf, hg, hh⟩ :=
    exists_orderedUnionTripleFieldData K hn hm h z hz
  let u := orderedLeftMultiplicity p q
  let v := orderedRightMultiplicity p q
  let c (i : OrderedCenters p q) := i.val
  have hu : (∑ i, u i) = n := sum_orderedLeftMultiplicity p q
  have hv : (∑ i, v i) = m := sum_orderedRightMultiplicity p q
  have hw : (∑ i, (u i + v i)) = n + m := by rw [Finset.sum_add_distrib, hu, hv]
  let F' := transferLength hu.symm F
  let G' := transferLength hv.symm G
  let H' := transferLength hw.symm H
  have hf' : planeFamilyForm F' = cyclePolynomial (∑ i, Multiset.replicate (u i) (c i)) := by
    rw [transferLength_form, hf, orderedPointForm]
    exact congrArg cyclePolynomial (orderedCycle_eq_sum_replicate_left p q)
  have hg' : planeFamilyForm G' = cyclePolynomial (∑ i, Multiset.replicate (v i) (c i)) := by
    rw [transferLength_form, hg, orderedPointForm]
    exact congrArg cyclePolynomial (orderedCycle_eq_sum_replicate_right p q)
  have hh' : planeFamilyForm H' = cyclePolynomial (∑ i, Multiset.replicate (u i + v i) (c i)) := by
    rw [transferLength_form, hh, orderedPointForm]
    exact congrArg cyclePolynomial (orderedCycle_orderedAppend_eq_sum_replicate p q)
  obtain ⟨E, hD, hFE, hGE, hHE⟩ := exists_supportTriple_fieldOfDefinition (K := K) u v c
    Subtype.val_injective F' G' H' hf' hg' hh'
  obtain ⟨y, hy⟩ := orderedUnionTripleToAmbient_descends_of_families hn hm h z F G H E hF hG hH
    ((transferLength_isDefinedOver hu.symm F E).mp hFE)
    ((transferLength_isDefinedOver hv.symm G E).mp hGE)
    ((transferLength_isDefinedOver hw.symm H E).mp hHE)
  exact ⟨E, y, p, q, hD, hy, hp, hq⟩

end

end QtSelection.Geometry.MonomialChart.Atlas
