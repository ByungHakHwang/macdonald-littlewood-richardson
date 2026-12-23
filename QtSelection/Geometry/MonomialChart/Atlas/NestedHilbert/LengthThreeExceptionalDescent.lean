import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.LengthThreeResidualSocle
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.SquaredPointCycle

/-!
# Fields of definition for the length-three exceptional families
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily CycleForm Punctual
open QuadraticChart (PlaneVar)

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

private theorem lengthThree_residualSocle_isDefinedOver {E : IntermediateField K L}
    (G : AffineFamily PlaneVar L 3) (c : PlaneVar → L)
    (hW : Module.finrank L (residualPointSocle G c) = 2)
    (hc : ∀ i, c i ∈ E) : G.IsDefinedOver E :=
  lengthThree_residualSocle_exists_baseChange_of_finrank_two G c (fun i ↦ ⟨c i, hc i⟩)
    (fun _ ↦ rfl) hW

private def centerParameterEval (c : PlaneVar → L) : MvPolynomial Bool K →ₐ[K] L :=
  MvPolynomial.aeval (fun i ↦ if i then c .y else c .x)

private theorem centerParameterEval_center_mem (c : PlaneVar → L) (E : IntermediateField K L)
    (h : Set.range (centerParameterEval (K := K) c) ⊆ E) (i : PlaneVar) : c i ∈ E := by
  cases i
  · apply h
    exact ⟨MvPolynomial.X false, MvPolynomial.aeval_X _ false⟩
  · apply h
    exact ⟨MvPolynomial.X true, MvPolynomial.aeval_X _ true⟩

/-- A length-three family with maximal residual socle is defined by its
two centre coordinates. -/
theorem exists_lengthThree_residualSocle_fieldOfDefinition
    (G : AffineFamily PlaneVar L 3) (c : PlaneVar → L)
    (hW : Module.finrank L (residualPointSocle G c) = 2) :
    ∃ E : IntermediateField K L, Algebra.trdeg K E ≤ 2 ∧ G.IsDefinedOver E := by
  let f := centerParameterEval (K := K) c
  let E := IntermediateField.adjoin K (Set.range f)
  have hDim : ringKrullDim (MvPolynomial Bool K) ≤ (2 : ℕ) := by
    simp [Nat.card_eq_fintype_card]
  have hE : Algebra.trdeg K E ≤ 2 := by
    simpa only [Nat.cast_ofNat] using trdeg_adjoin_range_le_of_ringKrullDim_le f hDim
  exact ⟨E, hE, lengthThree_residualSocle_isDefinedOver G c hW
    (centerParameterEval_center_mem c E (IntermediateField.subset_adjoin _ _))⟩

variable [Infinite K]

/-- A nested flag over a length-three family with maximal residual socle
descends to its two centre coordinates and one additional parameter. -/
theorem exists_lengthThree_residualFlag_fieldOfDefinition
    (F : AffineFamily PlaneVar L 2) (G : AffineFamily PlaneVar L 3)
    (c : PlaneVar → L) (hFG : G.ideal ≤ F.ideal)
    (hW : Module.finrank L (residualPointSocle G c) = 2) :
    ∃ E : IntermediateField K L, Algebra.trdeg K E ≤ 3 ∧
      F.IsDefinedOver E ∧ G.IsDefinedOver E := by
  let p := (c .x, c .y)
  have hp : planeTranslationValue p = c := by funext i; cases i <;> rfl
  have hF := planeFamilyForm_eq_replicate_of_pointIdeal_sq_le F p
    (by rw [hp]; exact (pointIdeal_sq_le_of_lengthThree_residualSocle_finrank_two G c hW).trans hFG)
  obtain ⟨B, hB, hDim, f, hf⟩ := exists_punctualCentre_parameterRing (K := K) F p hF
  let R : Bool → CommAlgCat.{u} K
    | false => CommAlgCat.of K (MvPolynomial Bool K)
    | true => B
  let g : ∀ i : Bool, R i →ₐ[K] L
    | false => centerParameterEval c
    | true => f
  let b (i : Bool) : ℕ := if i then 1 else 2
  let hType : ∀ i, Algebra.FiniteType K (R i) := by
    rintro (_ | _)
    · change Algebra.FiniteType K (MvPolynomial Bool K)
      infer_instance
    · exact hB
  have hB' (i : Bool) : ringKrullDim (R i) ≤ b i := by
    cases i
    · change ringKrullDim (MvPolynomial Bool K) ≤ (2 : ℕ)
      simp [Nat.card_eq_fintype_card]
    · exact hDim
  let T := ⋃ i ∈ (Finset.univ : Finset Bool), Set.range (g i)
  let E := IntermediateField.adjoin K T
  have hRange (i : Bool) : Set.range (g i) ⊆ E := by
    intro x hx
    exact IntermediateField.subset_adjoin K T
      (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_univ i, hx⟩⟩)
  have hE : Algebra.trdeg K E ≤ 3 := by
    have h := trdeg_adjoin_iUnion_finiteType_evaluations_le Finset.univ b g (fun i _ ↦ hB' i)
    simpa only [Fintype.sum_bool, b, Bool.false_eq_true, ite_false, ite_true, Nat.reduceAdd,
      Nat.cast_ofNat] using h
  have hc := centerParameterEval_center_mem c E (hRange false)
  exact ⟨E, hE, hf E (hRange true) (hc .x) (hc .y),
    lengthThree_residualSocle_isDefinedOver G c hW hc⟩

end QtSelection.Geometry.MonomialChart.Atlas
