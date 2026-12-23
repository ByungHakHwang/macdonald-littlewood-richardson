import QtSelection.Geometry.Polygraph.ArrangementHorizontalCoefficients
import QtSelection.Geometry.Polygraph.SectionDegreeSpan
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Degreewise coefficient spaces for polygraph arrangements
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

/-- Ordered assignment and horizontal exponent of one fixed degree. -/
abbrev HorizontalDegreePair (ι κ : Type*) (d : ℕ) := (κ → ι) × {e : ι →₀ ℕ // e.degree = d}

instance horizontalDegreePair_finite {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq ι] (d : ℕ) :
    Finite (HorizontalDegreePair ι κ d) := by
  let _ : Fintype {e : ι →₀ ℕ // e.degree = d} := Fintype.ofEquiv _ (horizontalExponentEquiv ι d).symm
  infer_instance

variable {ι κ : Type*} [DecidableEq ι]
variable (m : ℕ) (original : Finset ι) (added : Finset κ) (d : ℕ)

/-- Surviving monomials of the arrangement in degree `d`. -/
abbrev ArrangementDegreeIndex :=
  {i : HorizontalDegreePair ι κ d // m ≤ (original \ (i.2.val.support ∪ added.image i.1)).card}

/-- Monomials removed by the arrangement in degree `d`. -/
abbrev ExcludedArrangementDegreeIndex :=
  {i : HorizontalDegreePair ι κ d // (original \ (i.2.val.support ∪ added.image i.1)).card < m}

variable (K : Type*) [Field K]

local notation "V" => VerticalRing K ι
local notation "F" => FractionRing V
local notation "A" => CoordinateRing K ι κ
local notation "I" => ArrangementDegreeIndex m original added d
attribute [local instance] horizontalPolynomialVerticalAlgebra

/-- From the full degree space, keep the coefficients that survive in the arrangement. -/
def arrangementDegreeRestriction : SectionDegree K ι κ d →ₗ[F] (I → F) where
  toFun a i := ((a i.val.1 : homogeneousSubmodule ι F d) : MvPolynomial ι F).coeff i.val.2.val
  map_add' a b := by
    funext i
    exact map_add (lcoeff F _) _ _
  map_smul' c a := by
    funext i
    exact coeff_smul _ _ _

@[simp]
theorem arrangementDegreeRestriction_apply (a : SectionDegree K ι κ d) (i : I) :
    arrangementDegreeRestriction m original added d K a i =
      (a i.val.1).val.coeff i.val.2.val := rfl

/-- Evaluate the surviving degree-`d` horizontal coefficients of an actual polygraph function. -/
def arrangementDegreeEvaluation : A →ₗ[V] (I → F) where
  toFun a := arrangementDegreeRestriction m original added d K (sectionDegreeProjection K ι κ d a)
  map_add' a b := by
    rw [map_add, map_add]
  map_smul' c a := by
    rw [sectionDegreeProjection_smul, map_smul]
    funext i
    change (algebraMap V F c) * arrangementDegreeRestriction m original added d K
      (sectionDegreeProjection K ι κ d a) i = c • (arrangementDegreeRestriction m original added d K
        (sectionDegreeProjection K ι κ d a) i)
    rw [Algebra.smul_def]

@[simp]
theorem arrangementDegreeEvaluation_apply (a : A) (i : I) :
    arrangementDegreeEvaluation m original added d K a i =
      (evalHorizontalSections K ι κ a i.val.1).coeff i.val.2.val := by
  change (homogeneousComponent d (evalHorizontalSections K ι κ a i.val.1)).coeff i.val.2.val = _
  rw [coeff_homogeneousComponent, ite_eq_left i.val.2.property]

/-- The actual section degree projection is in the coefficient kernel when its
surviving coordinates are zero. -/
theorem sectionDegreeProjection_mem_arrangementDegreeKernel_iff (a : A) :
    sectionDegreeProjection K ι κ d a ∈ (arrangementDegreeRestriction m original added d K).ker ↔
      arrangementDegreeEvaluation m original added d K a = 0 := Iff.rfl

variable [Fintype ι] [Fintype κ]

/-- The section separator and a horizontal monomial span every surviving coefficient direction. -/
theorem span_arrangementDegreeEvaluation_eq_top :
    Submodule.span F (Set.range (arrangementDegreeEvaluation m original added d K)) = ⊤ := by
  classical
  let b := Pi.basisFun F I
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  let s := sectionSeparatorValue K ι κ i.val.1
  let a := sectionSeparator K ι κ i.val.1 * originalHorizontalMonomial K ι κ i.val.2.val
  have hEval : arrangementDegreeEvaluation m original added d K a = s • (b i) := by
    funext j
    rw [arrangementDegreeEvaluation_apply, show b i = Pi.single i 1 from Pi.basisFun_apply F I i]
    simp only [a, evalHorizontalSections_sectionSeparator_mul_monomial, Pi.smul_apply, smul_eq_mul]
    by_cases hij : j = i
    · subst j
      simp [s, coeff_C_mul]
    · rw [Pi.single_eq_of_ne hij, mul_zero]
      by_cases hf : j.val.1 = i.val.1
      · have he : i.val.2.val ≠ j.val.2.val := fun h ↦
          hij (Subtype.ext (Prod.ext hf (Subtype.ext h.symm)))
        simp [hf, coeff_C_mul, coeff_monomial, he]
      · simp [hf]
  rw [← inv_smul_smul₀ (sectionSeparatorValue_ne_zero K ι κ _) (b i), ← hEval]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- The coefficient restriction is surjective over the vertical fraction field. -/
theorem arrangementDegreeRestriction_surjective :
    Function.Surjective (arrangementDegreeRestriction m original added d K) := by
  rw [← LinearMap.range_eq_top]
  apply top_unique
  rw [← span_arrangementDegreeEvaluation_eq_top m original added d K]
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  exact ⟨sectionDegreeProjection K ι κ d a, rfl⟩

/-- The number of surviving coefficients is the dimension of the degree space they span. -/
theorem arrangementDegree_finrank : Module.finrank F (I → F) = Nat.card I := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  rw [Module.finrank_eq_card_basis (Pi.basisFun F I), Nat.card_eq_fintype_card]

/-- The kernel has one degree direction for each monomial excluded by the
arrangement's section conditions. -/
theorem arrangementDegreeKernel_finrank :
    Module.finrank F (arrangementDegreeRestriction m original added d K).ker =
      Nat.card (ExcludedArrangementDegreeIndex m original added d) := by
  classical
  let _ : Fintype {e : ι →₀ ℕ // e.degree = d} :=
    Fintype.ofEquiv _ (horizontalExponentEquiv ι d).symm
  let b := (Pi.basis (fun _ : κ → ι ↦ horizontalHomogeneousMonomialBasis K ι d)).reindex
    (Equiv.sigmaEquivProd _ _)
  let _ : Module.Finite F (SectionDegree K ι κ d) := Module.Finite.of_basis b
  have hFull : Module.finrank F (SectionDegree K ι κ d) = Nat.card (HorizontalDegreePair ι κ d) := by
    rw [Module.finrank_eq_card_basis b, Nat.card_eq_fintype_card]
  let e : ExcludedArrangementDegreeIndex m original added d ≃
      {i : HorizontalDegreePair ι κ d // ¬ m ≤ (original \ (i.2.val.support ∪ added.image i.1)).card} :=
    Equiv.subtypeEquivRight (fun _ ↦ not_le.symm)
  let e' : I ⊕ ExcludedArrangementDegreeIndex m original added d ≃ HorizontalDegreePair ι κ d :=
    (Equiv.sumCongr (Equiv.refl I) e).trans
      (Equiv.sumCompl (fun i : HorizontalDegreePair ι κ d ↦
        m ≤ (original \ (i.2.val.support ∪ added.image i.1)).card))
  have hSplit : Nat.card I + Nat.card (ExcludedArrangementDegreeIndex m original added d) =
      Nat.card (HorizontalDegreePair ι κ d) := by
    simpa only [Nat.card_sum] using Nat.card_congr e'
  have hRank := LinearMap.finrank_range_add_finrank_ker
    (K := F) («V» := SectionDegree K ι κ d) (V₂ := I → F)
    (arrangementDegreeRestriction m original added d K)
  rw [LinearMap.range_eq_top.mpr (arrangementDegreeRestriction_surjective m original added d K),
    finrank_top, arrangementDegree_finrank m original added d K, hFull, ← hSplit] at hRank
  exact Nat.add_left_cancel hRank

end QtSelection.Geometry.Polygraph
