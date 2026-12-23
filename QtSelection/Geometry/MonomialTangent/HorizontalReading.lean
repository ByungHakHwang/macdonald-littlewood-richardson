import QtSelection.Geometry.MonomialTangent.Lower

/-!
# Horizontal transport of monomial row readings

Multiplying a tangent vector by a horizontal monomial lowers its shift.
Every reading whose new target is still standard keeps its coefficient.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialTangent

open MvPolynomial

variable (K : Type*) [CommRing K] (D : YoungDiagram)

local notation "A" => MvPolynomial (Fin 2) K
local notation "I" => diagramIdeal K D
local notation "x" => (X (0 : Fin 2) : A)

private theorem horizontal_smul_row_image (j m l : ℕ) {φ : I →ₗ[A] (A ⧸ I)}
    (hφ : φ ∈ lowerSector K D (j + m) l) (i : GeneratorRow D) :
    (x ^ m • φ) (rowGenerator K D i) =
      arrowValue K D j l (rowReading K D (j + m) l φ) i := by
  rw [LinearMap.smul_apply, lowerSector_image_eq_monomial K D (j + m) l hφ]
  exact horizontal_smul_arrowValue K D j l m _ (fun _ ↦ rowReading_of_not_eligible K D (j + m) l φ) i

/-- Horizontal multiplication by a power of the first coordinate changes the
lower shift from `j + m` to `j`. -/
theorem horizontal_smul_mem_lowerSector (j m l : ℕ) {φ : I →ₗ[A] (A ⧸ I)}
    (hφ : φ ∈ lowerSector K D (j + m) l) :
    x ^ m • φ ∈ lowerSector K D j l := by
  intro i c hc
  rw [horizontal_smul_row_image K D j m l hφ i, arrowValue, quotientCoefficients_monomial]
  rcases hc with hw | hc
  · have hz := rowReading_of_not_eligible K D (j + m) l φ
      (i := i.val) (fun h ↦ by
        have := h.1
        omega)
    simp [hz]
  · exact ite_eq_right (fun he ↦ hc ((cellExponent_injective he).symm))

/-- A row with a standard target after horizontal multiplication has the same
reading as before multiplication, including the case of a zero original reading. -/
theorem rowReading_horizontal_smul_of_eligible (j m l : ℕ)
    {φ : I →ₗ[A] (A ⧸ I)} (hφ : φ ∈ lowerSector K D (j + m) l)
    {i : ℕ} (hi : Eligible D j l i) :
    rowReading K D j l (x ^ m • φ) i = rowReading K D (j + m) l φ i := by
  rw [rowReading, dite_eq_left hi, horizontal_smul_row_image K D j m l hφ]
  exact arrowValue_at_target K D j l _ i hi

end QtSelection.Geometry.MonomialTangent
