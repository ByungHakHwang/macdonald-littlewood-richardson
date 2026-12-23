import QtSelection.Geometry.Polygraph.OneActiveArrangementCuts
import QtSelection.Geometry.Polygraph.PolynomialCoefficientLattice

/-!
# Haiman's equation (100) on a partially separated polygraph component
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (α ι β κ : Type*)
  [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq κ]
variable (h : β → α) (oldOutside : Finset β) (oldInside : Finset κ)

local notation "A" => CoordinateRing K (α ⊕ ι) (β ⊕ κ)
local notation "W" => CoordinateRing K ι κ
local notation "P" => MvPolynomial (α × Bool) W
local notation "F" => oneActiveFamily α ι β κ h
local notation "E" => oneActivePolynomialEquiv K α ι β κ h
local notation "O" => outsideOrderedPolynomialEquiv K α ι
local notation "q" => assignmentFamilyQuotientMap K (α ⊕ ι) (β ⊕ κ) F
local notation "π" => RingHom.comp (RingEquiv.toRingHom (AlgEquiv.toRingEquiv E)) (AlgHom.toRingHom q)
local notation "extend" f:max => oneActiveExtendAssignment α ι β κ h f
local notation "added" => oneActiveAddedLabels β κ oldOutside oldInside

/-- The permitted outside cuts depend only on the fixed assignment of outside additions. -/
def OneActiveOutsideCuts (original : Finset (α ⊕ ι)) :=
  {s : Finset α // s ⊆ original.toLeft ∧ Disjoint s (oldOutside.image h)}

local notation "slices" original:max => OneActiveOutsideCuts α ι β h oldOutside original

/-- The ideal in one partially separated component expressing Haiman's equation (100). -/
def oneActiveArrangementDecomposition (m : ℕ) (original : Finset (α ⊕ ι)) : Ideal P :=
  ⨅ s : slices original,
    polynomialVariableIdeal W (α × Bool) (outsideHorizontalVariables α s.val : Set (α × Bool)) ⊔
      (arrangementIdeal K ι κ (m - s.val.card) original.toRight oldInside).map (C : W →+* P)

private theorem mem_section_disjSum_iff (m : ℕ) (original : Finset (α ⊕ ι)) (f : κ → ι)
    (s : Finset α) (v : Finset ι) :
    (s.disjSum v ⊆ original ∧ Disjoint (s.disjSum v) ((added).image (extend f)) ∧
      m ≤ (s.disjSum v).card) ↔
      (s ⊆ original.toLeft ∧ Disjoint s (oldOutside.image h)) ∧
      (v ⊆ original.toRight ∧ Disjoint v (oldInside.image f) ∧ m - s.card ≤ v.card) := by
  have hDisjoint : Disjoint (s.disjSum v) ((added).image (extend f)) ↔
      Disjoint s (oldOutside.image h) ∧ Disjoint v (oldInside.image f) := by
    simp only [Finset.disjoint_left]
    constructor
    · intro ha
      exact ⟨fun i hi hm ↦ ha (Finset.inl_mem_disjSum.mpr hi)
          ((mem_image_outside_iff α ι β κ h oldOutside oldInside f i).mpr hm),
        fun i hi hm ↦ ha (Finset.inr_mem_disjSum.mpr hi)
          ((oneActiveAddedLabels_mem_image_inside α ι β κ h oldOutside oldInside f i).mpr hm)⟩
    · rintro ⟨hs, hv⟩ (i | i) hi hm
      · exact hs (Finset.inl_mem_disjSum.mp hi) ((mem_image_outside_iff α ι β κ h oldOutside oldInside f i).mp hm)
      · exact hv (Finset.inr_mem_disjSum.mp hi)
          ((oneActiveAddedLabels_mem_image_inside α ι β κ h oldOutside oldInside f i).mp hm)
  rw [Finset.disjSum_subset, hDisjoint, Finset.card_disjSum]
  constructor
  · rintro ⟨⟨hs, hv⟩, ⟨hsa, hva⟩, hm⟩
    exact ⟨⟨hs, hsa⟩, hv, hva, by omega⟩
  · rintro ⟨⟨hs, hsa⟩, hv, hva, hm⟩
    exact ⟨⟨hs, hv⟩, ⟨hsa, hva⟩, by omega⟩

omit [DecidableEq α] in
private theorem vars_disjoint_iff (s : Finset α) (d : (α × Bool) →₀ ℕ) :
    Disjoint (outsideHorizontalVariables α s) d.support ↔
      ∀ i ∈ outsideHorizontalVariables α s, d i = 0 := by
  simp only [Finset.disjoint_left, Finsupp.mem_support_iff, not_ne_iff]

private theorem mem_filtered_iff_decomposition (m : ℕ) (original : Finset (α ⊕ ι)) (a : A) :
    a ∈ filteredArrangementIdeal K (α ⊕ ι) (β ⊕ κ) m original added F ↔
      (π) a ∈ oneActiveArrangementDecomposition K α ι β κ h oldOutside oldInside m original := by
  rw [filteredArrangementIdeal, oneActiveArrangementDecomposition, Ideal.mem_iInf, Ideal.mem_iInf]
  simp only [mem_polynomialVariableIdeal_sup_coeff_iff, mem_arrangementIdeal_iff]
  constructor
  · intro ha s d hd c
    have hSection := (mem_section_disjSum_iff α ι β κ h oldOutside oldInside m original c.val.1
      s.val c.val.2).mpr ⟨s.property, c.property⟩
    let f := extend c.val.1
    let T := s.val.disjSum c.val.2
    let C₀ : ArrangementSection (α ⊕ ι) (β ⊕ κ) m original added := ⟨(f, T), hSection⟩
    have hEval : eraseHorizontal K (α ⊕ ι) T (restrict K (α ⊕ ι) (β ⊕ κ) f a) = 0 :=
      ha ⟨C₀, oneActiveExtendAssignment_mem α ι β κ h c.val.1⟩
    have hCoeff := oneActiveSectionCut_coeff K α ι β κ h T c.val.1 a d
    rw [← show f = extend c.val.1 from rfl, hEval, map_zero, AddMonoidAlgebra.coeff_zero,
      show T.toLeft = s.val from Finset.toLeft_disjSum, show T.toRight = c.val.2 from Finset.toRight_disjSum,
      ite_eq_left ((vars_disjoint_iff α s.val d).mpr hd)] at hCoeff
    exact hCoeff.symm
  · intro ha c
    obtain ⟨f, hf⟩ := exists_oneActiveExtendAssignment_eq α ι β κ h c.val.val.1 c.property
    let T := c.val.val.2
    have hSplit : T.toLeft.disjSum T.toRight = T := Finset.toLeft_disjSum_toRight
    have hValid : T.toLeft.disjSum T.toRight ⊆ original ∧
        Disjoint (T.toLeft.disjSum T.toRight) ((added).image (extend f)) ∧
        m ≤ (T.toLeft.disjSum T.toRight).card := by
      rw [hSplit, hf]
      exact c.val.property
    obtain ⟨hOutside, hInside⟩ := (mem_section_disjSum_iff α ι β κ h oldOutside oldInside
      m original f T.toLeft T.toRight).mp hValid
    let s : slices original := ⟨T.toLeft, hOutside⟩
    let c₀ : ArrangementSection ι κ (m - s.val.card) original.toRight oldInside :=
      ⟨(f, T.toRight), hInside⟩
    change eraseHorizontal K (α ⊕ ι) T (restrict K (α ⊕ ι) (β ⊕ κ) c.val.val.1 a) = 0
    rw [← hf]
    apply (O).injective
    rw [map_zero]
    apply MvPolynomial.ext
    intro d
    rw [AddMonoidAlgebra.coeff_zero, oneActiveSectionCut_coeff K α ι β κ h]
    by_cases hd : Disjoint (outsideHorizontalVariables α T.toLeft) d.support
    · rw [ite_eq_left hd]
      exact ha s d ((vars_disjoint_iff α s.val d).mp hd) c₀
    · rw [ite_eq_right hd]
      rfl

/-- The actual filtered arrangement ideal on a grouped component equals the
intersection of the outside and active cuts in Haiman's equation (100). -/
theorem map_oneActiveFilteredArrangement_eq_decomposition (m : ℕ) (original : Finset (α ⊕ ι)) :
    (filteredArrangementIdeal K (α ⊕ ι) (β ⊕ κ) m original added F).map π =
      oneActiveArrangementDecomposition K α ι β κ h oldOutside oldInside m original := by
  have he : filteredArrangementIdeal K (α ⊕ ι) (β ⊕ κ) m original added F =
      (oneActiveArrangementDecomposition K α ι β κ h oldOutside oldInside m original).comap π := by
    ext a
    exact mem_filtered_iff_decomposition K α ι β κ h oldOutside oldInside m original a
  rw [he, Ideal.map_comap_of_surjective]
  exact (E).surjective.comp (assignmentFamilyQuotientMap_surjective K (α ⊕ ι) (β ⊕ κ) F)

end QtSelection.Geometry.Polygraph
