import QtSelection.Geometry.MonomialTangent.SymplecticReduction

/-!
# Solving the linearized commuting-matrix equations over a field

The image of the linearized commutator is the trace annihilator of the common
centralizer. A cyclic monomial basis gives the full list of trace tests.
-/

namespace QtSelection.Geometry.SymplecticReduction

open scoped Matrix

variable {K ι : Type*} [Field K] [Fintype ι]

local notation "M" => Matrix ι ι K

private def matrixTraceProduct : LinearMap.BilinForm K M where
  toFun H := (Matrix.traceLinearMap ι K K).comp (LinearMap.mulLeft K H)
  map_add' H H' := by
    ext C
    change ((H + H') * C).trace = (H * C).trace + (H' * C).trace
    rw [add_mul, Matrix.trace_add]
  map_smul' k H := by
    ext C
    change ((k • H) * C).trace = k • (H * C).trace
    rw [Matrix.smul_mul, Matrix.trace_smul]

private theorem matrixTraceProduct_nondegenerate :
    (matrixTraceProduct : LinearMap.BilinForm K M).Nondegenerate := by
  constructor
  · intro H h
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro C
    rw [zero_mul, Matrix.trace_zero]
    exact h C
  · intro C h
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro H
    rw [mul_zero, Matrix.trace_zero]
    exact h H

private theorem matrixTraceProduct_isSymm : (matrixTraceProduct : LinearMap.BilinForm K M).IsSymm :=
  ⟨Matrix.trace_mul_comm⟩

private theorem orthogonal_momentRange (X Y : M) :
    matrixTraceProduct.orthogonal (LinearMap.range (momentLinearization X Y)) =
      LinearMap.ker (matrixGauge X Y) := by
  ext H
  rw [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_ker]
  constructor
  · intro h
    apply traceForm_nondegenerate.1
    intro p
    rw [traceForm_matrixGauge, Matrix.trace_mul_comm H]
    exact h _ (LinearMap.mem_range_self _ _)
  · rintro h _ ⟨p, rfl⟩
    change ((momentLinearization X Y p) * H).trace = 0
    rw [Matrix.trace_mul_comm, ← traceForm_matrixGauge, h, map_zero, LinearMap.zero_apply]

/-- A matrix belongs to the image of the linearized commutator exactly when
it pairs to zero with the whole common centralizer under trace. -/
theorem mem_range_momentLinearization_iff (X Y C : M) :
    C ∈ LinearMap.range (momentLinearization X Y) ↔
      ∀ H ∈ LinearMap.ker (matrixGauge X Y), (H * C).trace = 0 := by
  have ht : matrixTraceProduct.orthogonal (LinearMap.ker (matrixGauge X Y)) =
      LinearMap.range (momentLinearization X Y) := by
    rw [← orthogonal_momentRange, LinearMap.BilinForm.orthogonal_orthogonal
      matrixTraceProduct_nondegenerate matrixTraceProduct_isSymm.isRefl]
  rw [← ht, LinearMap.BilinForm.mem_orthogonal_iff]
  rfl

variable [DecidableEq ι]

/-- The trace tests against a cyclic monomial basis suffice for solving the
linearized commutator. -/
theorem exists_momentCorrection_of_wordTraceZero (X Y C : M) (h : Commute X Y)
    (v : ι → K) (e : ι → ℕ × ℕ)
    (hBasis : ∀ i, (X ^ (e i).1 * Y ^ (e i).2) *ᵥ v = Pi.single i 1)
    (hTrace : ∀ i, ((X ^ (e i).1 * Y ^ (e i).2) * C).trace = 0) :
    ∃ p, momentLinearization X Y p = C := by
  apply (mem_range_momentLinearization_iff X Y C).mpr
  intro H hH
  let W (i : ι) := X ^ (e i).1 * Y ^ (e i).2
  let c := H *ᵥ v
  have hW (i : ι) : W i ∈ LinearMap.ker (matrixGauge X Y) := by
    rw [LinearMap.mem_ker, matrixGauge_apply]
    apply Prod.ext
    · exact sub_eq_zero.mpr (((Commute.refl X).pow_left _).mul_left (h.symm.pow_left _)).eq
    · exact sub_eq_zero.mpr (((h.pow_left _).mul_left ((Commute.refl Y).pow_left _))).eq
  let G := ∑ i, c i • W i
  have hG : G ∈ LinearMap.ker (matrixGauge X Y) :=
    (LinearMap.ker _).sum_mem (fun i _ ↦ (LinearMap.ker _).smul_mem (c i) (hW i))
  have he : H = G := by
    let hequiv := gaugeKerEvaluationEquiv X Y h v e hBasis
    have hEval : G *ᵥ v = c := by
      unfold G
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, W, hBasis]
      funext i
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    have hequiv_apply (Z : LinearMap.ker (matrixGauge X Y)) : hequiv Z = Z.val *ᵥ v := by
      simp only [hequiv, gaugeKerEvaluationEquiv]
      rfl
    have hh : hequiv ⟨H, hH⟩ = hequiv ⟨G, hG⟩ := by
      rw [hequiv_apply, hequiv_apply]
      exact hEval.symm
    exact congrArg Subtype.val (hequiv.injective hh)
  rw [he]
  change ((∑ i, c i • W i) * C).trace = 0
  simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul]
  exact Finset.sum_eq_zero (fun i _ ↦ by rw [show (W i * C).trace = 0 from hTrace i, smul_zero])

end QtSelection.Geometry.SymplecticReduction
