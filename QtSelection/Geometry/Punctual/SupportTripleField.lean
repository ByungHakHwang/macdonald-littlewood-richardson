import QtSelection.Geometry.Punctual.SupportFieldDescent
import QtSelection.Geometry.Punctual.FieldSupportBlocks
import QtSelection.Geometry.Punctual.FiniteParameterFamily
import QtSelection.Geometry.OrderedSupportDimension

/-!
# Parameter bounds for three families with fixed support multiplicities
-/

open AlgebraicGeometry

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart CycleForm Punctual

universe u

variable {K L ι : Type u} [Field K] [Infinite K] [Field L] [CharZero L] [IsAlgClosed L]
variable [Algebra K L] [Fintype ι]

/-- The field of definition of three plane families with common support centres
has the dimension budget of the corresponding ordered support pattern. -/
theorem exists_supportTriple_fieldOfDefinition (u v : ι → ℕ) (c : ι → L × L)
    (hc : Function.Injective c)
    (F : AffineFamily PlaneVar L (∑ i, u i)) (G : AffineFamily PlaneVar L (∑ i, v i))
    (H : AffineFamily PlaneVar L (∑ i, (u i + v i)))
    (hF : planeFamilyForm F = cyclePolynomial (∑ i, Multiset.replicate (u i) (c i)))
    (hG : planeFamilyForm G = cyclePolynomial (∑ i, Multiset.replicate (v i) (c i)))
    (hH : planeFamilyForm H = cyclePolynomial (∑ i, Multiset.replicate (u i + v i) (c i))) :
    ∃ E : IntermediateField K L, Algebra.trdeg K E ≤ OrderedSupport.dimensionBudget u v ∧
      F.IsDefinedOver E ∧ G.IsDefinedOver E ∧ H.IsDefinedOver E := by
  classical
  obtain ⟨F₀, hFI, hFC, hFF⟩ := exists_punctualBlockFamilies_of_planeFamilyForm L u c hc F hF
  obtain ⟨G₀, hGI, hGC, hGG⟩ := exists_punctualBlockFamilies_of_planeFamilyForm L v c hc G hG
  obtain ⟨H₀, hHI, hHC, hHH⟩ := exists_punctualBlockFamilies_of_planeFamilyForm L
    (fun i ↦ u i + v i) c hc H hH
  choose R₁ hR₁ hD₁ f₁ hField₁ using fun i ↦
    exists_punctualCentre_parameterRing (K := K) (F₀ i) (c i) (hFF i).1
  choose R₂ hR₂ hD₂ f₂ hField₂ using fun i ↦
    exists_punctualCentre_parameterRing (K := K) (G₀ i) (c i) (hGG i).1
  choose R₃ hR₃ hD₃ f₃ hField₃ using fun i ↦
    exists_punctualCentre_parameterRing (K := K) (H₀ i) (c i) (hHH i).1
  let coordinate (p : ι × Bool) : L := if p.2 then (c p.1).2 else (c p.1).1
  let j₁ (i : ι) : Option ((ι ⊕ ι) ⊕ ι) := some (.inl (.inl i))
  let j₂ (i : ι) : Option ((ι ⊕ ι) ⊕ ι) := some (.inl (.inr i))
  let j₃ (i : ι) : Option ((ι ⊕ ι) ⊕ ι) := some (.inr i)
  let R : Option ((ι ⊕ ι) ⊕ ι) → CommAlgCat.{u} K
    | none => CommAlgCat.of K (MvPolynomial (ι × Bool) K)
    | some (.inl (.inl i)) => R₁ i
    | some (.inl (.inr i)) => R₂ i
    | some (.inr i) => R₃ i
  let f : ∀ j, R j →ₐ[K] L
    | none => MvPolynomial.aeval coordinate
    | some (.inl (.inl i)) => f₁ i
    | some (.inl (.inr i)) => f₂ i
    | some (.inr i) => f₃ i
  let b : Option ((ι ⊕ ι) ⊕ ι) → ℕ
    | none => 2 * Fintype.card ι
    | some (.inl (.inl i)) => u i - 1
    | some (.inl (.inr i)) => v i - 1
    | some (.inr i) => u i + v i - 1
  let hType : ∀ j, Algebra.FiniteType K (R j) := by
    rintro (- | (i | i) | i)
    · change Algebra.FiniteType K (MvPolynomial (ι × Bool) K)
      infer_instance
    · exact hR₁ i
    · exact hR₂ i
    · exact hR₃ i
  have hDim (j : Option ((ι ⊕ ι) ⊕ ι)) : ringKrullDim (R j) ≤ b j := by
    rcases j with _ | (i | i) | i
    · change ringKrullDim (MvPolynomial (ι × Bool) K) ≤ (2 * Fintype.card ι : ℕ)
      simp [Nat.card_eq_fintype_card, Fintype.card_prod, Nat.mul_comm]
    · exact hD₁ i
    · exact hD₂ i
    · exact hD₃ i
  let T := ⋃ j ∈ (Finset.univ : Finset (Option ((ι ⊕ ι) ⊕ ι))), Set.range (f j)
  let E := IntermediateField.adjoin K T
  have hf (j : Option ((ι ⊕ ι) ⊕ ι)) : Set.range (f j) ⊆ E := by
    intro z hz
    exact IntermediateField.subset_adjoin K T
      (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨Finset.mem_univ j, hz⟩⟩)
  have hCentre (i : ι) : (c i).1 ∈ E ∧ (c i).2 ∈ E := by
    constructor
    · have h := hf none ⟨MvPolynomial.X (i, false), rfl⟩
      change MvPolynomial.aeval coordinate (MvPolynomial.X (i, false)) ∈ E at h
      simpa [coordinate] using h
    · have h := hf none ⟨MvPolynomial.X (i, true), rfl⟩
      change MvPolynomial.aeval coordinate (MvPolynomial.X (i, true)) ∈ E at h
      simpa [coordinate] using h
  have hBudget : Algebra.trdeg K E ≤ OrderedSupport.dimensionBudget u v := by
    have h := trdeg_adjoin_iUnion_finiteType_evaluations_le Finset.univ b f (fun j _ ↦ hDim j)
    change Algebra.trdeg K E ≤ (∑ j, b j : ℕ) at h
    simpa only [Fintype.sum_option, Fintype.sum_sum_type, b, OrderedSupport.dimensionBudget,
      Nat.add_assoc] using h
  have hEqF : AffineFamily.finiteDisjointUnion F₀ hFC = F := AffineFamily.ext hFI
  have hEqG : AffineFamily.finiteDisjointUnion G₀ hGC = G := AffineFamily.ext hGI
  have hEqH : AffineFamily.finiteDisjointUnion H₀ hHC = H := AffineFamily.ext hHI
  refine ⟨E, hBudget, ?_, ?_, ?_⟩
  · rw [← hEqF]
    exact AffineFamily.finiteDisjointUnion_isDefinedOver F₀ hFC E fun i ↦
      hField₁ i E (hf (j₁ i)) (hCentre i).1 (hCentre i).2
  · rw [← hEqG]
    exact AffineFamily.finiteDisjointUnion_isDefinedOver G₀ hGC E fun i ↦
      hField₂ i E (hf (j₂ i)) (hCentre i).1 (hCentre i).2
  · rw [← hEqH]
    exact AffineFamily.finiteDisjointUnion_isDefinedOver H₀ hHC E fun i ↦
      hField₃ i E (hf (j₃ i)) (hCentre i).1 (hCentre i).2

end QtSelection.Geometry.MonomialChart.Atlas
