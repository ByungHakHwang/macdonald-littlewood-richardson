import QtSelection.Geometry.Punctual.FiniteBlocks
import QtSelection.Geometry.Punctual.TranslateFiber
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FieldBlocks

/-!
# Punctual factors of a field-valued plane Hilbert point
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open CycleForm Representable QuadraticChart

universe u v

variable (S : Type u) [CommRing S] [Algebra ℚ S]
variable {K : Type u} [Field K] [Algebra S K] {n : ℕ}

/-- The characteristic form identifies the actual Hilbert–Chow value with
the given ordered cycle after forgetting its labels. -/
theorem familyToFerrers_hilbertChow_eq_orderedPoint_of_form (hn : 0 < n)
    (F : AffineFamily PlaneVar K n) (p : OrderedLabel.{u} n → K × K)
    (hForm : planeFamilyForm F = orderedPointForm p) :
    familyToFerrers (S := S) hn F ≫ ferrersHilbertChow S hn =
      orderedPointOf S p ≫ orderedToSymmetricPointSpace S n := by
  have hLift := (hasIsospectralLift_family_iff S hn F p).mpr hForm
  have hCoeff := (hasIsospectralLift_iff_hasOrderedCoefficientLift S hn _ p).mp hLift
  have : IsClosedImmersion (symmetricCycleMap S n) := symmetricCycleMap_isClosedImmersion S n
  rw [← cancel_mono (symmetricCycleMap S n)]
  simpa only [Category.assoc, ferrersHilbertChow_comp_symmetricCycleMap,
    orderedToSymmetricPointSpace_comp_symmetricCycleMap] using
    (hasOrderedCoefficientLift_iff S hn _ p).mp hCoeff

variable {ι : Type v} [Fintype ι]

omit [Field K] in
private theorem orderedCycle_const_eq_replicate (r : ℕ) (c : K × K) :
    orderedCycle (fun _ : OrderedLabel.{u} r ↦ c) = Multiset.replicate r c := by
  simp [orderedCycle]

/-- Disjoint support centres with prescribed multiplicities give an embedded
decomposition. Each positive-length component is a field-valued point of
the actual punctual Hilbert–Chow fibre. -/
theorem exists_punctualBlockFamilies_of_planeFamilyForm (K : Type u) [Field K]
    [IsAlgClosed K] [CharZero K] (w : ι → ℕ)
    (c : ι → K × K) (hc : Function.Injective c)
    (F : AffineFamily PlaneVar K (∑ i, w i))
    (hForm : planeFamilyForm F = cyclePolynomial (∑ i, Multiset.replicate (w i) (c i))) :
    ∃ G : ∀ i, AffineFamily PlaneVar K (w i),
      (⨅ i, (G i).ideal) = F.ideal ∧
      Pairwise (fun i j ↦ IsCoprime (G i).ideal (G j).ideal) ∧
      ∀ i, planeFamilyForm (G i) = cyclePolynomial (Multiset.replicate (w i) (c i)) ∧
        ∀ hi : 0 < w i, ∃ z : Spec (CommRingCat.of K) ⟶ punctualHilbertAt K hi (c i),
          z ≫ pullback.fst _ _ = familyToFerrers (S := K) hi (G i) := by
  classical
  let D i := Multiset.replicate (w i) (c i)
  have hd (i : ι) : (D i).card = w i := Multiset.card_replicate _ _
  have hDisj : Pairwise fun i j ↦ Disjoint (D i) (D j) := by
    intro i j hij
    apply Multiset.disjoint_left.mpr
    intro p hi hj
    exact hij (hc ((Multiset.mem_replicate.mp hi).2.symm.trans (Multiset.mem_replicate.mp hj).2))
  obtain ⟨G, hInf, hG, hCop⟩ := exists_planeFamily_finite_blocks w D hd hDisj F hForm
  refine ⟨G, hInf, hCop, fun i ↦ ⟨hG i, fun hi ↦ ?_⟩⟩
  let p : OrderedLabel.{u} (w i) → K × K := fun _ ↦ c i
  have hP : planeFamilyForm (G i) = orderedPointForm p := by
    rw [orderedPointForm, orderedCycle_const_eq_replicate]
    exact hG i
  have hCompat : familyToFerrers (S := K) hi (G i) ≫ ferrersHilbertChow K hi =
      (𝟙 (Spec (CommRingCat.of K))) ≫ punctualCentre K (w i) (c i) := by
    rw [Category.id_comp]
    exact familyToFerrers_hilbertChow_eq_orderedPoint_of_form K hi (G i) p hP
  exact ⟨pullback.lift _ _ hCompat, pullback.lift_fst _ _ _⟩

end QtSelection.Geometry.MonomialChart.Atlas
