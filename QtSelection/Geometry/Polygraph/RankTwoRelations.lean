import QtSelection.Geometry.Polygraph.RankTwoPolynomials
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The equations of the rank-two polygraph used in Haiman §4.6

The products and three-row determinants of Haiman's equation (95) vanish on every
assignment section. Setting the first horizontal coordinate and both original
vertical coordinates to zero gives the quadratic relations of Haiman's equation (96).
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph.RankTwo

open MvPolynomial
open scoped Matrix

variable (R : Type*) [CommRing R] (κ : Type*)

local notation "P" => AmbientRing R (Fin 2) κ

/-- One of the four products of coordinate differences for an additional point. -/
def relationProduct (i : κ) (c d : Bool) : P :=
  (X (.inr (i, c)) - X (.inl (0, c))) * (X (.inr (i, d)) - X (.inl (1, d)))

/-- The determinant from the two additional points and the first original point. -/
def relationDeterminant (i j : κ) : P :=
  Matrix.det !![a R i, b R i, 1; a R j, b R j, 1; x R κ 0, y R κ 0, 1]

theorem relationDeterminant_eq_cross (i j : κ) : relationDeterminant R κ i j =
    (a R i - x R κ 0) * (b R j - y R κ 0) -
      (a R j - x R κ 0) * (b R i - y R κ 0) := by
  simp [relationDeterminant, Matrix.det_fin_three]
  ring

/-- Each product in Haiman's equation (95) vanishes on every assignment section. -/
theorem sectionEval_relationProduct (i : κ) (c d : Bool) (f : κ → Fin 2) :
    sectionEval R (Fin 2) κ f (relationProduct R κ i c d) = 0 := by
  simp only [relationProduct, map_mul, map_sub, sectionEval_original, sectionEval_additional]
  rcases fin_two_cases (f i) with h | h <;> simp [h]

/-- Each determinant in Haiman's equation (95) vanishes on every assignment section. -/
theorem sectionEval_relationDeterminant (i j : κ) (f : κ → Fin 2) :
    sectionEval R (Fin 2) κ f (relationDeterminant R κ i j) = 0 := by
  simp only [relationDeterminant_eq_cross, map_mul, map_sub, a, b, x, y, sectionEval_original,
    sectionEval_additional]
  rcases fin_two_cases (f i) with hi | hi <;>
    rcases fin_two_cases (f j) with hj | hj <;> simp [hi, hj]

theorem relationProduct_mem_relations (i : κ) (c d : Bool) :
    relationProduct R κ i c d ∈ relations R (Fin 2) κ :=
  Ideal.mem_iInf.mpr fun f ↦ sectionEval_relationProduct R κ i c d f

theorem relationDeterminant_mem_relations (i j : κ) :
    relationDeterminant R κ i j ∈ relations R (Fin 2) κ :=
  Ideal.mem_iInf.mpr fun f ↦ sectionEval_relationDeterminant R κ i j f

/-- The ideal in Haiman's equation (96), including the three coordinates set to zero. -/
def specializationIdeal : Ideal P :=
  relations R (Fin 2) κ ⊔ Ideal.span ({x R κ 0, y R κ 0, y R κ 1} : Set P)

/-- The quotient appearing in the spanning argument for the rank-two polygraph. -/
abbrev Specialization := P ⧸ specializationIdeal R κ

/-- The quotient map for the specialization in Haiman's equation (96). -/
abbrev specialize : P →+* Specialization R κ := Ideal.Quotient.mk (specializationIdeal R κ)

private theorem mem_specializationIdeal_of_mem_relations {p : P}
    (h : p ∈ relations R (Fin 2) κ) : p ∈ specializationIdeal R κ :=
  (le_sup_left : relations R (Fin 2) κ ≤ specializationIdeal R κ) h

private theorem mem_specializationIdeal_of_coordinate {p : P}
    (h : p ∈ ({x R κ 0, y R κ 0, y R κ 1} : Set P)) : p ∈ specializationIdeal R κ :=
  (le_sup_right : Ideal.span ({x R κ 0, y R κ 0, y R κ 1} : Set P) ≤ specializationIdeal R κ)
    (Ideal.subset_span h)

@[simp]
theorem specialize_x_zero : specialize R κ (x R κ 0) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (mem_specializationIdeal_of_coordinate R κ (by simp))

@[simp]
theorem specialize_y (s : Fin 2) : specialize R κ (y R κ s) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply mem_specializationIdeal_of_coordinate
  fin_cases s <;> simp

private theorem specialize_relationProduct (i : κ) (c d : Bool) :
    specialize R κ (relationProduct R κ i c d) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr
    (mem_specializationIdeal_of_mem_relations R κ (relationProduct_mem_relations R κ i c d))

/-- The horizontal square relation in the quotient of Haiman's equation (96). -/
theorem specialize_a_sq (i : κ) :
    specialize R κ (a R i ^ 2 - a R i * x R κ 1) = 0 := by
  have h := specialize_relationProduct R κ i false false
  change specialize R κ ((a R i - x R κ 0) * (a R i - x R κ 1)) = 0 at h
  simp only [map_mul, map_sub, specialize_x_zero, sub_zero, mul_sub, ← pow_two] at h
  simpa only [map_sub, map_pow, map_mul] using h

/-- The two coordinates of a single additional point have zero product. -/
theorem specialize_a_mul_b (i : κ) : specialize R κ (a R i * b R i) = 0 := by
  have h := specialize_relationProduct R κ i false true
  change specialize R κ ((a R i - x R κ 0) * (b R i - y R κ 1)) = 0 at h
  simpa only [map_mul, map_sub, specialize_x_zero, specialize_y, sub_zero] using h

/-- The vertical square relation in the quotient of Haiman's equation (96). -/
theorem specialize_b_sq (i : κ) : specialize R κ (b R i ^ 2) = 0 := by
  have h := specialize_relationProduct R κ i true true
  change specialize R κ ((b R i - y R κ 0) * (b R i - y R κ 1)) = 0 at h
  simpa only [map_mul, map_sub, specialize_y, sub_zero, ← pow_two, map_pow] using h

/-- The remaining original variable annihilates each additional vertical coordinate. -/
theorem specialize_x_one_mul_b (i : κ) : specialize R κ (x R κ 1 * b R i) = 0 := by
  have h := specialize_relationProduct R κ i true false
  change specialize R κ ((b R i - y R κ 0) * (a R i - x R κ 1)) = 0 at h
  have hab := specialize_a_mul_b R κ i
  simp only [map_mul] at hab
  simp only [map_mul, map_sub, specialize_y, sub_zero, mul_sub,
    mul_comm (specialize R κ (b R i)), hab, zero_sub] at h
  simpa only [map_mul, neg_eq_zero] using h

/-- The two-point determinant becomes the cross-product relation of Haiman's equation (96). -/
theorem specialize_cross (i j : κ) :
    specialize R κ (a R j * b R i - a R i * b R j) = 0 := by
  have h : specialize R κ (relationDeterminant R κ i j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (mem_specializationIdeal_of_mem_relations R κ (relationDeterminant_mem_relations R κ i j))
  rw [relationDeterminant_eq_cross] at h
  simp only [map_mul, map_sub, specialize_x_zero, specialize_y, sub_zero] at h
  rw [map_sub, map_mul, map_mul]
  exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm

end QtSelection.Geometry.Polygraph.RankTwo
