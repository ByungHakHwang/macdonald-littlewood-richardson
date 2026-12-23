import QtSelection.Geometry.MonomialTangent.TraceBridgeDiagram

/-!
# Bidegrees of the matrix and ideal tangent descriptions

If the derivative of multiplication by each coordinate shifts standard
monomials by its coordinate degree plus a fixed bidegree, the induced
ideal homomorphism belongs to that homogeneous sector.
-/

noncomputable section

namespace QtSelection.Geometry.TraceBridge

open MvPolynomial Matrix MonomialTangent
open scoped Matrix
open QuadraticChart (Plane PlaneVar)

variable {K : Type*} [Field K] (μ : YoungDiagram)

local notation "C" => StandardCell μ
local notation "M" => Matrix C C K

/-- A matrix has a fixed coordinate shift on its nonzero entries. -/
def MatrixWeight (u v : ℤ) (D : M) : Prop :=
  ∀ i j : C, ¬ ((i.val.2 : ℤ) = (j.val.2 : ℤ) + u ∧
    (i.val.1 : ℤ) = (j.val.1 : ℤ) + v) → D i j = 0

/-- The exponent pair of the standard monomial attached to a cell. -/
def cellMatrixDegree (i : C) : ℤ × ℤ := (i.val.2, i.val.1)

theorem matrixWeight_iff_hasMatrixShift {u v : ℤ} {D : M} :
    MatrixWeight μ u v D ↔ SymplecticReduction.HasMatrixShift (cellMatrixDegree μ) (u, v) D := by
  constructor
  · intro h i j hij
    have hdeg : (i.val.2 : ℤ) = (j.val.2 : ℤ) + u ∧
        (i.val.1 : ℤ) = (j.val.1 : ℤ) + v := by
      by_contra he
      exact hij (h i j he)
    apply Prod.ext
    · change (i.val.2 : ℤ) - j.val.2 = u
      omega
    · change (i.val.1 : ℤ) - j.val.1 = v
      omega
  · intro h i j hij
    by_contra hne
    have hdeg := h i j hne
    have hx : (i.val.2 : ℤ) - j.val.2 = u := congrArg Prod.fst hdeg
    have hy : (i.val.1 : ℤ) - j.val.1 = v := congrArg Prod.snd hdeg
    exact hij ⟨by omega, by omega⟩

theorem matrixWeight_zero (u v : ℤ) : MatrixWeight μ u v (0 : M) := fun _ _ _ ↦ rfl

theorem matrixWeight_add {u v : ℤ} {D E : M} (hD : MatrixWeight μ u v D)
    (hE : MatrixWeight μ u v E) : MatrixWeight μ u v (D + E) := by
  intro i j h
  rw [Matrix.add_apply, hD i j h, hE i j h, add_zero]

theorem matrixWeight_mul {u v u' v' : ℤ} {D E : M} (hD : MatrixWeight μ u v D)
    (hE : MatrixWeight μ u' v' E) : MatrixWeight μ (u + u') (v + v') (D * E) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : (i.val.2 : ℤ) = (p.val.2 : ℤ) + u ∧ (i.val.1 : ℤ) = (p.val.1 : ℤ) + v
  · have hp' : ¬ ((p.val.2 : ℤ) = (j.val.2 : ℤ) + u' ∧
        (p.val.1 : ℤ) = (j.val.1 : ℤ) + v') := by
      intro he
      obtain ⟨hp₁, hp₂⟩ := hp
      obtain ⟨he₁, he₂⟩ := he
      exact h ⟨by omega, by omega⟩
    rw [hE p j hp', mul_zero]
  · rw [hD i p hp, zero_mul]

theorem matrixWeight_one : MatrixWeight μ 0 0 (1 : M) := by
  intro i j h
  apply Matrix.one_apply_ne
  rintro rfl
  exact h (by simp)

variable (K)

local notation "P" => diagramMatrixPoint K μ
local notation "I" => diagramIdeal K μ
local notation "A" => MvPolynomial (Fin 2) K
local notation "A'" => Plane (R := K)

theorem weight_P_x : MatrixWeight μ 1 0 (P).x := by
  intro i j h
  rw [diagramMatrixPoint_x_apply]
  apply ite_eq_right
  intro hij
  have hx := congrArg Prod.snd hij
  have hy := congrArg Prod.fst hij
  exact h ⟨by exact_mod_cast hx.symm, by simpa using congrArg (fun n : ℕ ↦ (n : ℤ)) hy.symm⟩

theorem weight_P_y : MatrixWeight μ 0 1 (P).y := by
  intro i j h
  rw [diagramMatrixPoint_y_apply]
  apply ite_eq_right
  intro hij
  have hx := congrArg Prod.snd hij
  have hy := congrArg Prod.fst hij
  exact h ⟨by simpa using congrArg (fun n : ℕ ↦ (n : ℤ)) hx.symm, by exact_mod_cast hy.symm⟩

variable {K}

private theorem derivativeWeight_mul {u v a b a' b' : ℤ} (d : M × M) (hd : closedPair P d)
    (f g : A') (hf : MatrixWeight μ a b (baseEval P f))
    (hg : MatrixWeight μ a' b' (baseEval P g))
    (df : MatrixWeight μ (a + u) (b + v) (matrixDerivative P d hd f))
    (dg : MatrixWeight μ (a' + u) (b' + v) (matrixDerivative P d hd g)) :
    MatrixWeight μ (a + a' + u) (b + b' + v) (matrixDerivative P d hd (f * g)) := by
  rw [matrixDerivative_mul]
  apply matrixWeight_add μ
  · simpa only [add_assoc] using matrixWeight_mul μ hf dg
  · have h := matrixWeight_mul μ df hg
    rwa [add_right_comm a u a', add_right_comm b v b'] at h

private theorem evaluation_weights_pow {u v a b : ℤ} (d : M × M) (hd : closedPair P d)
    (f : A') (hf : MatrixWeight μ a b (baseEval P f))
    (df : MatrixWeight μ (a + u) (b + v) (matrixDerivative P d hd f)) (n : ℕ) :
    MatrixWeight μ (n * a) (n * b) (baseEval P (f ^ n)) ∧
    MatrixWeight μ (n * a + u) (n * b + v) (matrixDerivative P d hd (f ^ n)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero, map_one, zero_add]
    refine ⟨matrixWeight_one μ, ?_⟩
    rw [← MvPolynomial.C_1, matrixDerivative_C]
    exact matrixWeight_zero μ u v
  | succ n ih =>
    rw [pow_succ]
    simp only [Nat.cast_succ, add_mul, one_mul]
    refine ⟨?_, derivativeWeight_mul μ d hd _ _ ih.1 hf ih.2 df⟩
    rw [map_mul]
    exact matrixWeight_mul μ ih.1 hf

private theorem derivative_weight_word {u v : ℤ} (d : M × M) (hd : closedPair P d)
    (hx : MatrixWeight μ (u + 1) v d.1) (hy : MatrixWeight μ u (v + 1) d.2) (a b : ℕ) :
    MatrixWeight μ (a + u) (b + v)
      (matrixDerivative P d hd (MonomialChart.word (R := K) (a, b))) := by
  have hx' : MatrixWeight μ 1 0 (baseEval P (X .x)) := by
    simpa only [baseEval_X_x] using weight_P_x (K := K) μ
  have hy' : MatrixWeight μ 0 1 (baseEval P (X .y)) := by
    simpa only [baseEval_X_y] using weight_P_y (K := K) μ
  have dx' : MatrixWeight μ (1 + u) (0 + v) (matrixDerivative P d hd (X .x)) := by
    simpa only [matrixDerivative_X_x, add_zero, zero_add, add_comm] using hx
  have dy' : MatrixWeight μ (0 + u) (1 + v) (matrixDerivative P d hd (X .y)) := by
    simpa only [matrixDerivative_X_y, add_zero, zero_add, add_comm] using hy
  have hxPow := evaluation_weights_pow μ d hd _ hx' dx' a
  have hyPow := evaluation_weights_pow μ d hd _ hy' dy' b
  simpa only [MonomialChart.word, mul_one, mul_zero, add_zero, zero_add] using
    derivativeWeight_mul μ d hd _ _ hxPow.1 hyPow.1 hxPow.2 hyPow.2

private theorem matrixWeight_mulVec_vector_zero {u v : ℤ} (D : M) (hD : MatrixWeight μ u v D)
    (i : C) (hi : ¬ ((i.val.2 : ℤ) = u ∧ (i.val.1 : ℤ) = v)) :
    (D *ᵥ (P).vector) i = 0 := by
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : (0, 0) = j.val
  · have hx := congrArg Prod.snd hj
    have hy := congrArg Prod.fst hj
    have h : ¬ ((i.val.2 : ℤ) = (j.val.2 : ℤ) + u ∧ (i.val.1 : ℤ) = (j.val.1 : ℤ) + v) := by
      simpa only [← hx, ← hy, Nat.cast_zero, zero_add] using hi
    rw [hD i j h, zero_mul]
  · rw [diagramMatrixPoint_vector_apply, ite_eq_right hj, mul_zero]

private theorem rename_rowGenerator (r : GeneratorRow μ) :
    diagramPlaneEquiv K (rowGenerator K μ r : A) =
      MonomialChart.word (R := K) (μ.rowLen r.val, r.val) := by
  change diagramPlaneEquiv K (rowPolynomial K (diagramRowLengths μ) r) = _
  simp only [rowPolynomial_eq_monomial, diagramPlaneEquiv_monomial, diagramRowLengths, Prod.swap]

private theorem sector_of_monomialTangentCoefficients {u v : ℤ}
    (φ : I →ₗ[A] A ⧸ I)
    (h : ∀ r c, ¬ DegreeTarget μ u v r c →
      monomialTangentCoefficients μ φ (rowGenerator K μ r) c = 0) :
    φ ∈ homogeneousSector K μ u v :=
  (mem_homogeneousSector K μ u v φ).mpr h

/-- A bidegree-supported matrix direction gives the corresponding
homogeneous sector in the actual ideal tangent Hom space. -/
theorem idealTangent_mem_homogeneousSector {u v : ℤ} (d : M × M) (hd : closedPair P d)
    (hx : MatrixWeight μ (u + 1) v d.1) (hy : MatrixWeight μ u (v + 1) d.2) :
    diagramIdealTangent K μ d hd ∈ homogeneousSector K μ u v := by
  apply sector_of_monomialTangentCoefficients μ
  intro r c hc
  rw [diagramMatrixTangent_coordinates, rename_rowGenerator]
  exact matrixWeight_mulVec_vector_zero μ _ (derivative_weight_word μ d hd hx hy _ _) c hc

theorem idealTangent_mem_homogeneousSector_of_hasMatrixWeight {u v : ℤ} (d : M × M)
    (hd : closedPair P d)
    (h : SymplecticReduction.HasMatrixWeight (cellMatrixDegree μ) (u, v) d) :
    diagramIdealTangent K μ d hd ∈ homogeneousSector K μ u v := by
  apply idealTangent_mem_homogeneousSector μ d hd
  · apply (matrixWeight_iff_hasMatrixShift μ).mpr
    simpa only [Prod.mk_add_mk, add_zero] using h.1
  · apply (matrixWeight_iff_hasMatrixShift μ).mpr
    simpa only [Prod.mk_add_mk, add_zero] using h.2

end QtSelection.Geometry.TraceBridge
