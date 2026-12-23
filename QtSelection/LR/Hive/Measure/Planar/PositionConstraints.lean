import QtSelection.LR.Hive.Measure.RationalPlacement
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear position constraints for directed planar networks

The endpoints of each bounded edge must have the same line coordinate.
The transpose equations for the unconstrained vertices express equality of
their three signed directional fluxes.
-/

namespace QtSelection.LR.Hive.Measure

open Saturation Matrix
open scoped Matrix

/-- A finite network with free vertices and vertices whose positions are fixed. -/
structure PositionNetwork (U B E : Type*) where
  source : E → U ⊕ B
  target : E → U ⊕ B
  direction : E → EdgeOrientation

namespace PositionNetwork

variable {U B E : Type*}

open Classical in
private theorem linearFunctional_apply_eq_dotProduct [Fintype E]
    (φ : Module.Dual ℝ (E → ℝ)) (y : E → ℝ) :
    φ y = (fun e ↦ φ (Pi.single e 1)) ⬝ᵥ y := by
  classical
  let u : E → ℝ := fun e ↦ φ (Pi.single e 1)
  calc
    φ y = φ (∑ e, Pi.single e (y e)) := congrArg φ (Finset.univ_sum_single y).symm
    _ = ∑ e, u e * y e := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro e _
      have he : Pi.single e (y e) = y e • (Pi.single e 1 : E → ℝ) := by
        rw [← Pi.single_smul', smul_eq_mul, mul_one]
      rw [he, map_smul, smul_eq_mul, mul_comm]
    _ = _ := rfl

/-- An affine system is solvable exactly when its offset is annihilated
by all left-null vectors of the matrix. -/
theorem exists_mulVec_add_eq_zero_iff {I : Type*} [Fintype E] [Fintype I]
    (A : Matrix E I ℝ) (y : E → ℝ) :
    (∃ x, A *ᵥ x + y = 0) ↔ ∀ u : E → ℝ, u ᵥ* A = 0 → u ⬝ᵥ y = 0 := by
  classical
  constructor
  · rintro ⟨x, hx⟩ u hu
    have hDot := congrArg (fun z : E → ℝ ↦ u ⬝ᵥ z) hx
    simpa only [dotProduct_add, Matrix.dotProduct_mulVec, hu, zero_dotProduct, zero_add,
      dotProduct_zero] using hDot
  · intro h
    have hy : -y ∈ LinearMap.range A.mulVecLin := by
      apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
      intro φ hφ
      let u : E → ℝ := fun e ↦ φ (Pi.single e 1)
      have hLeft : u ᵥ* A = 0 := by
        funext i
        have hAnnih := (Submodule.mem_dualAnnihilator φ).mp hφ (A *ᵥ Pi.single i 1)
          ⟨Pi.single i 1, rfl⟩
        rw [linearFunctional_apply_eq_dotProduct, Matrix.dotProduct_mulVec, dotProduct_single_one] at hAnnih
        exact hAnnih
      rw [map_neg, linearFunctional_apply_eq_dotProduct, h u hLeft, neg_zero]
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, (eq_neg_iff_add_eq_zero).mp hx⟩

/-- Normal coordinates of the three families. The horizontal constraint
uses the negative of the usual level, so the three normals sum to zero. -/
def normal (d : EdgeOrientation) : Fin 2 → ℝ :=
  match d with
  | .vertical => ![1, 0]
  | .horizontal => ![0, -1]
  | .diagonal => ![-1, 1]

/-- The sign of an edge at a vertex is plus at its source and minus at its target. -/
noncomputable def signedIncidence (N : PositionNetwork U B E) (v : U ⊕ B) (e : E) : ℝ :=
  open Classical in
  (if N.source e = v then 1 else 0) - (if N.target e = v then 1 else 0)

/-- The part of the position matrix on free coordinates. -/
noncomputable def freeMatrix (N : PositionNetwork U B E) : Matrix E (U × Fin 2) ℝ :=
  fun e c ↦ N.signedIncidence (.inl c.1) e * normal (N.direction e) c.2

/-- The part of the position matrix on prescribed boundary coordinates. -/
noncomputable def boundaryMatrix (N : PositionNetwork U B E) : Matrix E (B × Fin 2) ℝ :=
  fun e c ↦ N.signedIncidence (.inr c.1) e * normal (N.direction e) c.2

section Multipliers

variable [Fintype E]

/-- The net multiplier flux in a direction at a vertex. -/
noncomputable def multiplierFlux (N : PositionNetwork U B E) (m : E → ℝ)
    (v : U ⊕ B) (d : EdgeOrientation) : ℝ :=
  ∑ e, if N.direction e = d then m e * N.signedIncidence v e else 0

open Classical in
/-- The weighted incidence agrees with the outgoing sum minus the incoming sum. -/
theorem multiplierFlux_eq_sums (N : PositionNetwork U B E) (m : E → ℝ)
    (v : U ⊕ B) (d : EdgeOrientation) :
    N.multiplierFlux m v d =
      (∑ e, if N.direction e = d ∧ N.source e = v then m e else 0) -
      (∑ e, if N.direction e = d ∧ N.target e = v then m e else 0) := by
  classical
  rw [multiplierFlux, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hd : N.direction e = d <;> by_cases hs : N.source e = v <;>
    by_cases ht : N.target e = v <;> simp [signedIncidence, hd, hs, ht]

/-- The first coordinate of the transpose is vertical flux minus diagonal flux. -/
theorem vecMul_freeMatrix_first (N : PositionNetwork U B E) (m : E → ℝ) (u : U) :
    (m ᵥ* N.freeMatrix) (u, 0) =
      N.multiplierFlux m (.inl u) .vertical - N.multiplierFlux m (.inl u) .diagonal := by
  rw [multiplierFlux, multiplierFlux, ← Finset.sum_sub_distrib]
  change (∑ e, m e * (N.signedIncidence (.inl u) e * normal (N.direction e) 0)) = _
  apply Finset.sum_congr rfl
  intro e _
  cases N.direction e <;> simp [normal]

/-- The second coordinate of the transpose is diagonal flux minus horizontal flux. -/
theorem vecMul_freeMatrix_second (N : PositionNetwork U B E) (m : E → ℝ) (u : U) :
    (m ᵥ* N.freeMatrix) (u, 1) =
      N.multiplierFlux m (.inl u) .diagonal - N.multiplierFlux m (.inl u) .horizontal := by
  rw [multiplierFlux, multiplierFlux, ← Finset.sum_sub_distrib]
  change (∑ e, m e * (N.signedIncidence (.inl u) e * normal (N.direction e) 1)) = _
  apply Finset.sum_congr rfl
  intro e _
  cases N.direction e <;> simp [normal]

/-- The left kernel of the free matrix is exactly pointwise directional
balance of edge multipliers at the free vertices. -/
theorem vecMul_freeMatrix_eq_zero_iff (N : PositionNetwork U B E) (m : E → ℝ) :
    m ᵥ* N.freeMatrix = 0 ↔ ∀ u : U,
      N.multiplierFlux m (.inl u) .vertical = N.multiplierFlux m (.inl u) .horizontal ∧
      N.multiplierFlux m (.inl u) .horizontal = N.multiplierFlux m (.inl u) .diagonal := by
  constructor
  · intro h u
    have hFirst := congrFun h (u, 0)
    have hSecond := congrFun h (u, 1)
    rw [N.vecMul_freeMatrix_first] at hFirst
    rw [N.vecMul_freeMatrix_second] at hSecond
    exact ⟨(sub_eq_zero.mp hFirst).trans (sub_eq_zero.mp hSecond), (sub_eq_zero.mp hSecond).symm⟩
  · intro h
    funext c
    obtain ⟨u, k⟩ := c
    obtain ⟨hV, hH⟩ := h u
    fin_cases k
    · change (m ᵥ* N.freeMatrix) (u, 0) = 0
      rw [N.vecMul_freeMatrix_first, hV, hH, sub_self]
    · change (m ᵥ* N.freeMatrix) (u, 1) = 0
      rw [N.vecMul_freeMatrix_second, hH, sub_self]


end Multipliers

/-- The sign convention for evaluating the three line coordinates. -/
def signedLineCoordinate (d : EdgeOrientation) (p : ℝ × ℝ) : ℝ :=
  if d = .horizontal then -lineCoordinate d p else lineCoordinate d p

theorem signedLineCoordinate_eq_normal (d : EdgeOrientation) (p : ℝ × ℝ) :
    signedLineCoordinate d p = normal d 0 * p.1 + normal d 1 * p.2 := by
  cases d <;> simp [signedLineCoordinate, lineCoordinate, normal, sub_eq_add_neg, add_comm]

theorem signedLineCoordinate_eq_iff (d : EdgeOrientation) (p q : ℝ × ℝ) :
    signedLineCoordinate d p = signedLineCoordinate d q ↔ lineCoordinate d p = lineCoordinate d q := by
  by_cases h : d = .horizontal <;> simp [signedLineCoordinate, h]

/-- Assemble the actual chart point at an original node from its two coordinates. -/
def positionAt (x : U × Fin 2 → ℝ) (b : B × Fin 2 → ℝ) : U ⊕ B → ℝ × ℝ
  | .inl u => (x (u, 0), x (u, 1))
  | .inr v => (b (v, 0), b (v, 1))

/-- A matrix row is exactly the difference of the signed line coordinates
of the two endpoints of that edge. -/
theorem mulVec_add_apply_eq_signedLineCoordinates [Fintype U] [Fintype B]
    (N : PositionNetwork U B E) (x : U × Fin 2 → ℝ) (b : B × Fin 2 → ℝ) (e : E) :
    (N.freeMatrix *ᵥ x + N.boundaryMatrix *ᵥ b) e =
       signedLineCoordinate (N.direction e) (positionAt x b (N.source e)) -
       signedLineCoordinate (N.direction e) (positionAt x b (N.target e)) := by
  classical
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, freeMatrix, boundaryMatrix, signedIncidence]
  simp_rw [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Fintype.sum_prod_type,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Fin.sum_univ_two]
  cases N.source e <;> cases N.target e <;>
    simp [positionAt, signedLineCoordinate_eq_normal] <;> ring

theorem matrix_eq_zero_iff_lineCoordinates [Fintype U] [Fintype B]
    (N : PositionNetwork U B E) (x : U × Fin 2 → ℝ) (b : B × Fin 2 → ℝ) :
    N.freeMatrix *ᵥ x + N.boundaryMatrix *ᵥ b = 0 ↔
      ∀ e, lineCoordinate (N.direction e) (positionAt x b (N.source e)) =
        lineCoordinate (N.direction e) (positionAt x b (N.target e)) := by
  rw [funext_iff]
  simp only [N.mulVec_add_apply_eq_signedLineCoordinates, Pi.zero_apply, sub_eq_zero,
    signedLineCoordinate_eq_iff]

end PositionNetwork

end QtSelection.LR.Hive.Measure
