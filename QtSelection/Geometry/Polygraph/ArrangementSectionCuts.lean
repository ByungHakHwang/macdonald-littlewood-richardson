import QtSelection.Geometry.Polygraph.PolynomialCoordinateLattice
import QtSelection.Geometry.Polygraph.SectionSeparators

/-!
# The cut ideal in each individual assignment section
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*) [DecidableEq ι]

local notation "A" => CoordinateRing K ι κ
local notation "B" => OrderedRing K ι
local notation "V" => VerticalRing K ι

/-- The choices of horizontal coordinates appearing over a single assignment. -/
def AssignmentSectionCuts (m : ℕ) (original : Finset ι) (added : Finset κ) (f : κ → ι) :=
  {T : Finset ι // T ⊆ original ∧ Disjoint T (added.image f) ∧ m ≤ T.card}

/-- The ideal of the intersection of an arrangement with one ordered section,
using only the components originally assigned to that section. -/
def assignmentSectionCutIdeal (m : ℕ) (original : Finset ι) (added : Finset κ) (f : κ → ι) :
    Ideal B :=
  ⨅ T : AssignmentSectionCuts ι κ m original added f, orderedHorizontalIdeal K ι T.val

theorem mem_arrangementIdeal_iff_assignmentSectionCuts (m : ℕ) (original : Finset ι)
    (added : Finset κ) (a : A) :
    a ∈ arrangementIdeal K ι κ m original added ↔
      ∀ f, restrict K ι κ f a ∈ assignmentSectionCutIdeal K ι κ m original added f := by
  simp only [arrangementIdeal, assignmentSectionCutIdeal, Ideal.mem_iInf, ← ker_eraseHorizontal]
  constructor
  · intro h f T
    exact h ⟨(f, T.val), T.property⟩
  · intro h c
    exact h c.val.1 ⟨c.val.2, c.property⟩

/-- The sums of two arrangement cut ideals are radical in a single section. -/
theorem assignmentSectionCutIdeal_sup_isRadical (m₁ m₂ : ℕ)
    (original₁ original₂ : Finset ι) (added₁ added₂ : Finset κ) (f : κ → ι) :
    (assignmentSectionCutIdeal K ι κ m₁ original₁ added₁ f ⊔
      assignmentSectionCutIdeal K ι κ m₂ original₂ added₂ f).IsRadical := by
  rw [assignmentSectionCutIdeal, assignmentSectionCutIdeal,
    orderedHorizontalIdeal_iInf_sup_iInf]
  exact Ideal.isRadical_iInf _ (fun _ ↦ orderedHorizontalIdeal_isRadical K ι _)

variable [Fintype ι] [Fintype κ]

/-- The scalar by which the separator acts on its own section. -/
def orderedSectionSeparatorValue (f : κ → ι) : V :=
  ∏ j : κ, ∏ i ∈ Finset.univ.erase (f j), (X (f j) - X i)

theorem orderedSectionSeparatorValue_ne_zero (f : κ → ι) :
    orderedSectionSeparatorValue K ι κ f ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact sub_ne_zero.mpr (X_injective.ne (Finset.mem_erase.mp hi).1.symm)

/-- On every section, the separator is zero or its own vertical scalar. -/
theorem restrict_sectionSeparator (f g : κ → ι) :
    restrict K ι κ g (sectionSeparator K ι κ f) =
      if g = f then rename (fun i : ι ↦ (i, true)) (orderedSectionSeparatorValue K ι κ f) else 0 := by
  classical
  simp only [sectionSeparator, map_prod, map_sub, addedVerticalGenerator, verticalGenerator,
    restrict_mk, sectionEval_original, sectionEval_additional]
  by_cases hg : g = f
  · subst g
    simp [orderedSectionSeparatorValue]
  · rw [ite_eq_right hg]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hg
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) (sub_self _)

theorem sectionSeparator_mul_mem_arrangement (m : ℕ) (original : Finset ι)
    (added : Finset κ) (f : κ → ι) (b : B)
    (hb : b ∈ assignmentSectionCutIdeal K ι κ m original added f) :
    sectionSeparator K ι κ f * originalCoordinates K ι κ b ∈
      arrangementIdeal K ι κ m original added := by
  classical
  apply (mem_arrangementIdeal_iff_assignmentSectionCuts K ι κ m original added _).mpr
  intro g
  rw [map_mul, restrict_sectionSeparator K ι κ f g]
  by_cases hg : g = f
  · subst g
    rw [ite_eq_left rfl, show restrict K ι κ f (originalCoordinates K ι κ b) = b from
      DFunLike.congr_fun (restrict_originalCoordinates K ι κ f) b]
    exact Ideal.mul_mem_left _ _ hb
  · rw [ite_eq_right hg, zero_mul]
    exact Submodule.zero_mem _

end QtSelection.Geometry.Polygraph
