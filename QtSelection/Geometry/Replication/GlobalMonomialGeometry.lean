import QtSelection.Geometry.Character.MonomialMatchingGraphSupport
import QtSelection.Geometry.Replication.ConditionalSupport
import QtSelection.Geometry.Replication.EmptyInputGeometry
import QtSelection.LR.Horn.Spectra.TwoBlockHornComplete

/-!
# Support and smoothness of the monomial union graph in all lengths
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Replication

open Character HamiltonianFlow MonomialChart.Atlas QtSelection.Macdonald
open QuadraticChart (PlaneVar)
open QtSelection.LR.Horn


private theorem smoothLocus_eq_of_eq {X Y : Scheme} {f g : X ⟶ Y}
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g] (h : f = g) :
    f.smoothLocus = g.smoothLocus := by
  subst g
  rfl

private theorem graphConditions_of_iso {P X₁ X₂ Y₁ Y₂ S : Scheme}
    (e : X₁ ≅ X₂) (b : Y₁ ≅ Y₂) (f : X₁ ⟶ S) (g : X₂ ⟶ S)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g]
    (a : X₁ ⟶ Y₁) (c : X₂ ⟶ Y₂) (hBase : e.hom ≫ g = f) (hAmbient : e.hom ≫ c = a ≫ b.hom)
    (p : P ⟶ Y₁) (q : P ⟶ Y₂) (x : P) (hPoint : p ≫ b.hom = q) :
    (p x ∈ Set.range a ↔ q x ∈ Set.range c) ∧
      ((∃ z : P ⟶ X₁, z ≫ a = p ∧ z x ∈ f.smoothLocus) ↔
        ∃ z : P ⟶ X₂, z ≫ c = q ∧ z x ∈ g.smoothLocus) := by
  have hOpen : e.hom ⁻¹ᵁ g.smoothLocus = f.smoothLocus := by
    rw [Scheme.Hom.preimage_smoothLocus_eq]
    exact smoothLocus_eq_of_eq hBase
  refine ⟨?_, ?_⟩
  · have hA (z : X₁) : c (e.hom z) = b.hom (a z) := by
      simpa only [Scheme.Hom.comp_apply] using congrArg (fun t : X₁ ⟶ Y₂ ↦ t z) hAmbient
    have hP : b.hom (p x) = q x := by
      simpa only [Scheme.Hom.comp_apply] using congrArg (fun t : P ⟶ Y₂ ↦ t x) hPoint
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨e.hom z, (hA z).trans ((congrArg b.hom hz).trans hP)⟩
    · rintro ⟨z, hz⟩
      refine ⟨e.inv z, b.hom.isOpenEmbedding.injective ?_⟩
      have hInv : e.hom (e.inv z) = z := by
        change (e.inv ≫ e.hom) z = z
        rw [Iso.inv_hom_id]
        rfl
      rw [← hA, hP, hInv]
      exact hz
  · constructor
    · rintro ⟨z, hz, hSm⟩
      refine ⟨z ≫ e.hom, ?_, ?_⟩
      · rw [Category.assoc, hAmbient, ← Category.assoc, hz, hPoint]
      · change z x ∈ e.hom ⁻¹ᵁ g.smoothLocus
        rwa [hOpen]
    · rintro ⟨z, hz, hSm⟩
      let z' := z ≫ e.inv
      have hZ : z' ≫ e.hom = z := by simp [z', Category.assoc]
      refine ⟨z', (cancel_mono b.hom).mp ?_, ?_⟩
      · rw [Category.assoc, ← hAmbient, ← Category.assoc, hZ, hz, hPoint]
      · rw [← hOpen]
        change (z' ≫ e.hom) x ∈ g.smoothLocus
        rwa [hZ]

private theorem hilbertFamilyTriple_graphConditions {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (F : AffineFamily PlaneVar ℂ n) (G : AffineFamily PlaneVar ℂ m)
    (H : AffineFamily PlaneVar ℂ (n + m)) :
    let f := hilbertUnionGraphMap ℂ n m
    let p := hilbertFamilyTriple ℂ F G H
    let g := globalUnionGraphMap ℂ hn hm (Nat.add_pos_left hn m)
    let p' := familyTripleToFerrers (S := ℂ) hn hm F G H
    let x := IsLocalRing.closedPoint ℂ
    (p x ∈ closure (Set.range f) ↔ p' x ∈ closure (Set.range g)) ∧
    ((∃ z : Spec (CommRingCat.of ℂ) ⟶ f.image, z ≫ f.imageι = p ∧
        z x ∈ (hilbertUnionGraphClosureToBase ℂ n m).smoothLocus) ↔
      ∃ z : Spec (CommRingCat.of ℂ) ⟶ g.image, z ≫ g.imageι = p' ∧
        z x ∈ (globalUnionGraphClosureToBase ℂ hn hm (Nat.add_pos_left hn m)).smoothLocus) := by
  intro f p g p' x
  let hsum := Nat.add_pos_left hn m
  have hRangeF : Set.range f.imageι = closure (Set.range f) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker]
  have hRangeG : Set.range g.imageι = closure (Set.range g) :=
    range_globalUnionGraphClosure ℂ hn hm hsum
  rw [← hRangeF, ← hRangeG]
  exact graphConditions_of_iso
    (eqToIso (hilbertUnionGraphClosure_eq_global ℂ hn hm hsum))
    (eqToIso (hilbertTriple_eq_unionGraphAmbient ℂ hn hm hsum))
    (hilbertUnionGraphClosureToBase ℂ n m) (globalUnionGraphClosureToBase ℂ hn hm hsum)
    f.imageι g.imageι (hilbertUnionGraphClosure_compare_base ℂ hn hm hsum)
    (hilbertUnionGraphClosure_compare_ambient ℂ hn hm hsum)
    p p' x (hilbertFamilyTriple_comp_compare_ambient hn hm F G H)

/-- On the full Hilbert product, the closure and smooth locus of the
monomial union graph have the stated coefficient criteria in every length. -/
theorem monomialUnionGraph_geometry_of_isospectralFlat_and_punctualSocle
    (hFlat : ∀ (n : ℕ) (hn : 0 < n), Flat (isospectralToHilbert ℂ hn))
    (hSocle : punctualOrderedFiberSocleOne ℂ)
    (T : DiagramTriple) (h : T.output.card = T.left.card + T.right.card) :
    let f := hilbertUnionGraphMap ℂ T.left.card T.right.card
    let p := hilbertDiagramTriplePoint T h
    let q := p (IsLocalRing.closedPoint ℂ)
    let smooth := ∃ z : Spec (CommRingCat.of ℂ) ⟶ f.image,
      z ≫ f.imageι = p ∧
        z (IsLocalRing.closedPoint ℂ) ∈ (hilbertUnionGraphClosureToBase ℂ T.left.card T.right.card).smoothLocus
    (q ∈ closure (Set.range f) ↔ 0 < LR.coefficient T.left T.right T.output) ∧
    (q ∈ closure (Set.range f) ↔ stableStructureCoeff T.left T.right T.output ≠ 0) ∧
    (smooth ↔ LR.coefficient T.left T.right T.output = 1) := by
  by_cases hn : 0 < T.left.card
  · by_cases hm : 0 < T.right.card
    · let : Flat (isospectralToHilbert ℂ hn) := hFlat _ hn
      let : Flat (isospectralToHilbert ℂ hm) := hFlat _ hm
      let : Flat (isospectralToHilbert ℂ (Nat.add_pos_left hn T.right.card)) := hFlat _ _
      have hMembership := monomialGraphMembership_iff_lrCoefficient_pos hSocle T hn hm ⟨rfl, rfl, h⟩
        (ressayreSufficiency _ _)
      have hSupport := stableStructureCoeff_ne_zero_iff_lrCoefficient_pos hFlat hSocle ressayreSufficiency
        T.left T.right T.output
      have hSmooth := monomialGraphSmooth_iff_lrCoefficient_eq_one hSocle hFlat ressayreSufficiency T hn hm h
      obtain ⟨hPoint, hSmoothPoint⟩ := hilbertFamilyTriple_graphConditions hn hm
        (namedDiagramAffineFamily ℂ T.left) (namedDiagramAffineFamily ℂ T.right)
        (h ▸ namedDiagramAffineFamily ℂ T.output)
      exact ⟨hPoint.trans hMembership, hPoint.trans (hMembership.trans hSupport.symm), hSmoothPoint.trans hSmooth⟩
    · exact emptyInput_monomialGraph_geometry T h
        (Or.inr (eq_bot_of_card_eq_zero (Nat.eq_zero_of_not_pos hm)))
  · exact emptyInput_monomialGraph_geometry T h
      (Or.inl (eq_bot_of_card_eq_zero (Nat.eq_zero_of_not_pos hn)))

end QtSelection.Geometry.Replication
