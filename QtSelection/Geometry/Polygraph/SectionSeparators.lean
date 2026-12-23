import QtSelection.Geometry.Polygraph.GradedNakayama
import QtSelection.Geometry.Polygraph.HorizontalSectionEvaluation

/-!
# Polynomials that separate distinct assignment sections
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*)

local notation "V" => VerticalRing K ι
local notation "F" => FractionRing V
local notation "A" => CoordinateRing K ι κ

attribute [local instance] horizontalPolynomialVerticalAlgebra

/-- The vertical coordinate of an added label. -/
def addedVerticalGenerator (j : κ) : A :=
  Ideal.Quotient.mk _ (X (.inr (j, true)))

@[simp]
theorem evalHorizontalSections_addedVerticalGenerator (j : κ) (f : κ → ι) :
    evalHorizontalSections K ι κ (addedVerticalGenerator K ι κ j) f =
      C (algebraMap V F (X (f j))) := by
  rw [evalHorizontalSections_apply, addedVerticalGenerator, restrict_mk,
    sectionEval_additional, orderedAsHorizontalPolynomial_vertical]

@[simp]
theorem evalHorizontalSections_verticalGenerator (i : ι) (f : κ → ι) :
    evalHorizontalSections K ι κ (verticalGenerator K ι κ i) f =
      C (algebraMap V F (X i)) := by
  rw [evalHorizontalSections_apply, verticalGenerator, restrict_mk,
    sectionEval_original, orderedAsHorizontalPolynomial_vertical]

variable [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- A product of vertical differences supported on a single section. -/
def sectionSeparator (f : κ → ι) : A :=
  ∏ j : κ, ∏ i ∈ Finset.univ.erase (f j),
    (addedVerticalGenerator K ι κ j - verticalGenerator K ι κ i)

/-- On the chosen section, the separator evaluates to this nonzero vertical coefficient. -/
def sectionSeparatorValue (f : κ → ι) : F :=
  ∏ j : κ, ∏ i ∈ Finset.univ.erase (f j),
    (algebraMap V F (X (f j)) - algebraMap V F (X i))

@[simp]
theorem evalHorizontalSections_sectionSeparator_self (f : κ → ι) :
    evalHorizontalSections K ι κ (sectionSeparator K ι κ f) f =
      C (sectionSeparatorValue K ι κ f) := by
  simp only [sectionSeparator, sectionSeparatorValue, map_prod, Finset.prod_apply, map_sub, Pi.sub_apply,
    evalHorizontalSections_addedVerticalGenerator, evalHorizontalSections_verticalGenerator]

theorem sectionSeparatorValue_ne_zero (f : κ → ι) : sectionSeparatorValue K ι κ f ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact sub_ne_zero.mpr ((IsFractionRing.injective V F).ne
    (X_injective.ne (Finset.mem_erase.mp hi).1.symm))

theorem evalHorizontalSections_sectionSeparator_of_ne {f g : κ → ι} (hfg : f ≠ g) :
    evalHorizontalSections K ι κ (sectionSeparator K ι κ f) g = 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, f j ≠ g j := Function.ne_iff.mp hfg
  simp only [sectionSeparator, map_prod, Finset.prod_apply, map_sub, Pi.sub_apply,
    evalHorizontalSections_addedVerticalGenerator, evalHorizontalSections_verticalGenerator]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩) ?_
  exact sub_self _

/-- The original horizontal monomial associated to an exponent vector. -/
def originalHorizontalMonomial (e : ι →₀ ℕ) : A :=
  originalCoordinates K ι κ (rename (fun i : ι ↦ (i, false)) (monomial e 1))

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
@[simp]
theorem evalHorizontalSections_originalHorizontalMonomial (e : ι →₀ ℕ) (f : κ → ι) :
    evalHorizontalSections K ι κ (originalHorizontalMonomial K ι κ e) f = monomial e 1 := by
  rw [evalHorizontalSections_apply, originalHorizontalMonomial]
  have h := DFunLike.congr_fun (restrict_originalCoordinates K ι κ f)
    (rename (fun i : ι ↦ (i, false)) (monomial e 1))
  change restrict K ι κ f
    (originalCoordinates K ι κ (rename (fun i : ι ↦ (i, false)) (monomial e 1))) = _ at h
  rw [h, AlgHom.id_apply]
  simp only [monomial_eq, map_one, map_prod, Finsupp.prod, map_pow, rename_X,
    orderedAsHorizontalPolynomial_horizontal, one_mul]

@[simp]
theorem evalHorizontalSections_sectionSeparator_mul_monomial
    (f : κ → ι) (e : ι →₀ ℕ) (g : κ → ι) :
    evalHorizontalSections K ι κ
      (sectionSeparator K ι κ f * originalHorizontalMonomial K ι κ e) g =
      if g = f then C (sectionSeparatorValue K ι κ f) * monomial e 1 else 0 := by
  classical
  rw [map_mul, Pi.mul_apply, evalHorizontalSections_originalHorizontalMonomial]
  by_cases hg : g = f
  · subst g
    rw [ite_eq_left rfl, evalHorizontalSections_sectionSeparator_self]
  · rw [ite_eq_right hg, evalHorizontalSections_sectionSeparator_of_ne K ι κ (Ne.symm hg),
      zero_mul]

end QtSelection.Geometry.Polygraph
