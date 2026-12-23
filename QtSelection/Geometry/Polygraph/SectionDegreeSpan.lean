import QtSelection.Geometry.Polygraph.HorizontalPolynomialDegree
import QtSelection.Geometry.Polygraph.SectionSeparators

/-!
# Generic horizontal degree pieces are spanned by the actual polygraph
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*)

local notation "V" => VerticalRing K ι
local notation "F" => FractionRing V
local notation "A" => CoordinateRing K ι κ

attribute [local instance] horizontalPolynomialVerticalAlgebra

/-- Take the homogeneous part of each assignment-section evaluation. -/
def sectionDegreeProjection (d : ℕ) : A →+ SectionDegree K ι κ d where
  toFun a f := ⟨homogeneousComponent d (evalHorizontalSections K ι κ a f),
    homogeneousComponent_mem d _⟩
  map_zero' := by
    funext f
    apply Subtype.ext
    change homogeneousComponent d (evalHorizontalSections K ι κ (0 : A) f) = 0
    rw [map_zero, Pi.zero_apply, map_zero]
  map_add' a b := by
    funext f
    apply Subtype.ext
    change homogeneousComponent d (evalHorizontalSections K ι κ (a + b) f) =
      homogeneousComponent d (evalHorizontalSections K ι κ a f) +
        homogeneousComponent d (evalHorizontalSections K ι κ b f)
    rw [map_add, Pi.add_apply, map_add]

@[simp]
theorem sectionDegreeProjection_apply (d : ℕ) (a : A) (f : κ → ι) :
    (sectionDegreeProjection K ι κ d a f : MvPolynomial ι F) =
      homogeneousComponent d (evalHorizontalSections K ι κ a f) := rfl

theorem sectionDegreeProjection_smul (d : ℕ) (c : V) (a : A) :
    sectionDegreeProjection K ι κ d (c • a) =
      (algebraMap V F c) • sectionDegreeProjection K ι κ d a := by
  funext f
  apply Subtype.ext
  change homogeneousComponent d (evalHorizontalSections K ι κ (c • a) f) =
    (algebraMap V F c) • homogeneousComponent d (evalHorizontalSections K ι κ a f)
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, Pi.mul_apply, Algebra.smul_def (R := F)]
  exact homogeneousComponent_C_mul (evalHorizontalSections K ι κ a f) d (algebraMap V F c)

theorem sectionDegreeProjection_eq_zero_of_other_degree (d e : ℕ) (a : A)
    (ha : horizontalComponent K ι κ e a = a) (hde : d ≠ e) :
    sectionDegreeProjection K ι κ d a = 0 := by
  funext f
  apply Subtype.ext
  have hf : (evalHorizontalSections K ι κ a f).IsHomogeneous e := by
    rw [← ha, evalHorizontalSections_component]
    exact homogeneousComponent_isHomogeneous e _
  change homogeneousComponent d (evalHorizontalSections K ι κ a f) = 0
  exact hf.weightedHomogeneousComponent_ne d hde

variable [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Every monomial on a single section is the image of a polygraph function
after division by a nonzero vertical coefficient. -/
theorem span_sectionDegreeProjection_eq_top (d : ℕ) :
    Submodule.span F (Set.range (sectionDegreeProjection K ι κ d)) = ⊤ := by
  classical
  let B := Pi.basis (fun _ : κ → ι ↦ horizontalHomogeneousMonomialBasis K ι d)
  apply top_unique
  rw [← B.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨f, e⟩, rfl⟩
  let s := sectionSeparatorValue K ι κ f
  let a := sectionSeparator K ι κ f * originalHorizontalMonomial K ι κ e.val
  have hsa : sectionDegreeProjection K ι κ d a = s • B ⟨f, e⟩ := by
    funext g
    apply Subtype.ext
    rw [sectionDegreeProjection_apply]
    change homogeneousComponent d
      (evalHorizontalSections K ι κ
        (sectionSeparator K ι κ f * originalHorizontalMonomial K ι κ e.val) g) = _
    rw [evalHorizontalSections_sectionSeparator_mul_monomial]
    change _ = s • (((B ⟨f, e⟩) g : homogeneousSubmodule ι F d) : MvPolynomial ι F)
    rw [show B ⟨f, e⟩ = Pi.single f (horizontalHomogeneousMonomialBasis K ι d e) from
      Pi.basis_apply _ _]
    by_cases hg : g = f
    · subst g
      rw [ite_eq_left rfl, Pi.single_eq_same, horizontalHomogeneousMonomialBasis_apply,
        homogeneousComponent_of_mem ((isHomogeneous_monomial (1 : F) e.property).C_mul s),
        ite_eq_left rfl, Algebra.smul_def (R := F)]
      rfl
    · rw [ite_eq_right hg, map_zero, Pi.single_eq_of_ne hg]
      exact (smul_zero s).symm
  have hs : s ≠ 0 := sectionSeparatorValue_ne_zero K ι κ f
  rw [← inv_smul_smul₀ hs (B ⟨f, e⟩), ← hsa]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

end QtSelection.Geometry.Polygraph
