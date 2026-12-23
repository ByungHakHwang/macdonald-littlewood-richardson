import QtSelection.Geometry.Polygraph.ArrangementSectionCuts

/-!
# Radicality of a saturated sum of arrangement ideals
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*)
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

local notation "A" => CoordinateRing K ι κ
local notation "B" => OrderedRing K ι
local notation "V" => VerticalRing K ι
local notation "E" f:max => restrict K ι κ f
local notation "vertical" => rename (R := K) (fun i : ι ↦ (i, true))

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private theorem restrict_smul_vertical (r : V) (x : A) (f : κ → ι) :
    (E f) (r • x) = vertical r * (E f) x := by
  rw [Algebra.smul_def, map_mul]
  congr 1
  exact DFunLike.congr_fun (restrict_originalCoordinates K ι κ f) (vertical r)

private theorem restrict_separator_sum (b : (κ → ι) → B) (g : κ → ι) :
    (E g) (∑ f : κ → ι,
      (∏ h ∈ Finset.univ.erase f, orderedSectionSeparatorValue K ι κ h) •
        (sectionSeparator K ι κ f * originalCoordinates K ι κ (b f))) =
      vertical (∏ f : κ → ι, orderedSectionSeparatorValue K ι κ f) * b g := by
  classical
  rw [map_sum, Finset.sum_eq_single g]
  · rw [restrict_smul_vertical, map_mul, restrict_sectionSeparator, ite_eq_left rfl,
      ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ g),
      show (E g) (originalCoordinates K ι κ (b g)) = b g from
        DFunLike.congr_fun (restrict_originalCoordinates K ι κ g) (b g)]
  · intro f _ hf
    rw [restrict_smul_vertical, map_mul, restrict_sectionSeparator, ite_eq_right hf.symm, zero_mul, mul_zero]
  · simp

variable (m₁ m₂ : ℕ) (original₁ original₂ : Finset ι) (added₁ added₂ : Finset κ)

local notation "I₁" => arrangementIdeal K ι κ m₁ original₁ added₁
local notation "I₂" => arrangementIdeal K ι κ m₂ original₂ added₂
local notation "C₁" f:max => assignmentSectionCutIdeal K ι κ m₁ original₁ added₁ f
local notation "C₂" f:max => assignmentSectionCutIdeal K ι κ m₂ original₂ added₂ f

/-- If all section restrictions are in the respective sums, a single nonzero
vertical scalar takes the polynomial into the global sum. -/
theorem exists_smul_mem_arrangementIdeal_sup_of_sections (a : A)
    (h : ∀ f, (E f) a ∈ C₁ f ⊔ C₂ f) :
    ∃ d : V, d ≠ 0 ∧ d • a ∈ (I₁) ⊔ (I₂) := by
  classical
  have hChoose (f : κ → ι) : ∃ b₁ ∈ C₁ f, ∃ b₂ ∈ C₂ f, b₁ + b₂ = (E f) a :=
    Submodule.mem_sup.mp (h f)
  choose b₁ hb₁ b₂ hb₂ hEq using hChoose
  let d := ∏ f : κ → ι, orderedSectionSeparatorValue K ι κ f
  let dAway (f : κ → ι) := ∏ h ∈ Finset.univ.erase f, orderedSectionSeparatorValue K ι κ h
  let liftCoeff (b : (κ → ι) → B) (f : κ → ι) :=
    dAway f • (sectionSeparator K ι κ f * originalCoordinates K ι κ (b f))
  have hLift (m : ℕ) (original : Finset ι) (added : Finset κ) (b : (κ → ι) → B)
      (hb : ∀ f, b f ∈ assignmentSectionCutIdeal K ι κ m original added f) :
      (∑ f, liftCoeff b f) ∈ arrangementIdeal K ι κ m original added := by
    apply Submodule.sum_mem
    intro f _
    exact Submodule.smul_mem ((arrangementIdeal K ι κ m original added).restrictScalars V) _
      (sectionSeparator_mul_mem_arrangement K ι κ m original added f (b f) (hb f))
  refine ⟨d, Finset.prod_ne_zero_iff.mpr (fun f _ ↦ orderedSectionSeparatorValue_ne_zero K ι κ f),
    Submodule.mem_sup.mpr ⟨_, hLift m₁ original₁ added₁ b₁ hb₁, _, hLift m₂ original₂ added₂ b₂ hb₂, ?_⟩⟩
  apply toSections_injective K ι κ
  funext g
  change (E g) ((∑ f, liftCoeff b₁ f) + (∑ f, liftCoeff b₂ f)) = (E g) (d • a)
  rw [map_add, restrict_separator_sum, restrict_separator_sum, restrict_smul_vertical K ι κ,
    ← mul_add, hEq]

/-- A sum of arrangement ideals is radical whenever it is saturated over the
vertical polynomial ring. -/
theorem arrangementIdeal_sup_isRadical_of_saturated
    (hSat : ∀ (d : V) (a : A), d ≠ 0 → d • a ∈ (I₁) ⊔ (I₂) → a ∈ (I₁) ⊔ (I₂)) :
    ((I₁) ⊔ (I₂)).IsRadical := by
  intro a ha
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp ha
  have hIn (f : κ → ι) : (E f) a ∈ C₁ f ⊔ C₂ f := by
    apply assignmentSectionCutIdeal_sup_isRadical K ι κ m₁ m₂ original₁ original₂ added₁ added₂ f
    apply Ideal.mem_radical_iff.mpr
    refine ⟨m, ?_⟩
    rw [← map_pow]
    obtain ⟨b₁, hb₁, b₂, hb₂, hEq⟩ := Submodule.mem_sup.mp hm
    refine Submodule.mem_sup.mpr ⟨(E f) b₁, ?_, (E f) b₂, ?_, ?_⟩
    · exact (mem_arrangementIdeal_iff_assignmentSectionCuts K ι κ m₁ original₁ added₁ _).mp hb₁ f
    · exact (mem_arrangementIdeal_iff_assignmentSectionCuts K ι κ m₂ original₂ added₂ _).mp hb₂ f
    · rw [← map_add, hEq]
  obtain ⟨d, hd, h⟩ := exists_smul_mem_arrangementIdeal_sup_of_sections K ι κ _ _ _ _ _ _ a hIn
  exact hSat d a hd h

end QtSelection.Geometry.Polygraph
