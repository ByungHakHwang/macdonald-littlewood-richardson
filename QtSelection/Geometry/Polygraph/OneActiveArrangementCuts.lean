import QtSelection.Geometry.Polygraph.OneActiveArrangement
import QtSelection.Geometry.Polygraph.ArrangementHorizontalCoefficients

/-!
# Section cuts on a partially separated polygraph component
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (α ι β κ : Type*)
  [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq κ]
variable (h : β → α)

local notation "A" => CoordinateRing K (α ⊕ ι) (β ⊕ κ)
local notation "F" => oneActiveFamily α ι β κ h
local notation "E" => oneActivePolynomialEquiv K α ι β κ h
local notation "O" => outsideOrderedPolynomialEquiv K α ι
local notation "q" => assignmentFamilyQuotientMap K (α ⊕ ι) (β ⊕ κ) F
local notation "extend" f:max => oneActiveExtendAssignment α ι β κ h f

/-- Outside variables erased by a horizontal cut. -/
def outsideHorizontalVariables (s : Finset α) : Finset (α × Bool) :=
  s.map ⟨fun i ↦ (i, false), fun _ _ he ↦ congrArg Prod.fst he⟩

omit [DecidableEq α] in
@[simp] theorem mem_outsideHorizontalVariables (s : Finset α) (i : α) (b : Bool) :
    (i, b) ∈ outsideHorizontalVariables α s ↔ i ∈ s ∧ b = false := by
  rw [outsideHorizontalVariables, Finset.mem_map]
  change (∃ j ∈ s, (j, false) = (i, b)) ↔ _
  constructor
  · rintro ⟨j, hj, he⟩
    cases he
    exact ⟨hj, rfl⟩
  · rintro ⟨hi, rfl⟩
    exact ⟨i, hi, rfl⟩

omit [DecidableEq β] [DecidableEq κ] in
/-- Under the ordered polynomial splitting, a general horizontal cut erases
outside variables and erases the remaining variables in the coefficients. -/
theorem outsideOrderedPolynomialEquiv_eraseHorizontal (s : Finset (α ⊕ ι))
    (p : OrderedRing K (α ⊕ ι)) :
    (O) (eraseHorizontal K (α ⊕ ι) s p) =
      eraseVariables (OrderedRing K ι) (outsideHorizontalVariables α s.toLeft)
        (MvPolynomial.map (eraseHorizontal K ι s.toRight).toRingHom ((O) p)) := by
  have he : (O).toAlgHom.comp (eraseHorizontal K (α ⊕ ι) s) =
      (((eraseVariables (OrderedRing K ι) (outsideHorizontalVariables α s.toLeft)).restrictScalars K).comp
        (mapAlgHom (eraseHorizontal K ι s.toRight))).comp (O).toAlgHom := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i | i, b⟩)
    · cases b
      · by_cases hi : Sum.inl i ∈ s <;> simp [hi, eraseVariables]
      · simp [eraseVariables]
    · cases b
      · by_cases hi : Sum.inr i ∈ s <;> simp [hi, eraseVariables]
      · simp [eraseVariables]
  exact DFunLike.congr_fun he p

omit [DecidableEq β] [DecidableEq κ] in
/-- Evaluate a split polynomial on a single assignment and then perform a
horizontal cut, coefficient by coefficient. -/
theorem oneActiveSectionCut_coeff (s : Finset (α ⊕ ι)) (f : κ → ι)
    (a : A) (d : (α × Bool) →₀ ℕ) :
    ((O) (eraseHorizontal K (α ⊕ ι) s
      (restrict K (α ⊕ ι) (β ⊕ κ) (extend f) a))).coeff d =
      if Disjoint (outsideHorizontalVariables α s.toLeft) d.support then
        eraseHorizontal K ι s.toRight (restrict K ι κ f (((E) ((q) a)).coeff d)) else 0 := by
  rw [← sectionEval_familyQuotient K α ι β κ h,
    outsideOrderedPolynomialEquiv_eraseHorizontal K α ι,
    outsideOrderedPolynomialEquiv_oneActiveSectionEval, eraseVariables_coeff, coeff_map, coeff_map]
  rfl

end QtSelection.Geometry.Polygraph
