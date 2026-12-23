import QtSelection.LR.Horn.Spectra

/-!
# First-order changes of a sum under unitary conjugation

The real trace pairing identifies the obstruction to changing a Hermitian sum by
first-order conjugation with the common traceless Hermitian commutant of its summands.
-/

noncomputable section

open scoped Matrix ComplexOrder

namespace QtSelection.LR.Horn

variable {n : ℕ}

/-- The real vector space of complex Hermitian matrices of trace zero. -/
def tracelessHermitian (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  selfAdjoint.submodule ℝ _ ⊓
    LinearMap.ker (Complex.reCLM.toLinearMap.comp (Matrix.traceLinearMap (Fin n) ℝ ℂ))

theorem mem_tracelessHermitian {T : Matrix (Fin n) (Fin n) ℂ} :
    T ∈ tracelessHermitian n ↔ T.IsHermitian ∧ T.trace.re = 0 :=
  Iff.rfl

/-- The real trace of a Hermitian matrix determines its complex trace. -/
theorem trace_eq_ofReal_re_of_isHermitian {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsHermitian) : (T.trace.re : ℂ) = T.trace := by
  have hStar : star T.trace = T.trace := (Matrix.trace_conjTranspose T).symm.trans
    (congrArg Matrix.trace hT)
  exact Complex.conj_eq_iff_re.mp hStar

private theorem isHermitian_commutator {A X : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hX : Xᴴ = -X) : (X * A - A * X).IsHermitian := by
  change (X * A - A * X)ᴴ = _
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hX, hA.eq, Matrix.mul_neg, Matrix.neg_mul, neg_sub_neg]

private theorem trace_commutator (A X : Matrix (Fin n) (Fin n) ℂ) :
    (X * A - A * X).trace = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm X A, sub_self]

/-- The derivative of the conjugation orbit at the identity, as a real linear map. -/
def orbitTangent {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    skewAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) →ₗ[ℝ] tracelessHermitian n where
  toFun X := ⟨X.val * A - A * X.val,
    mem_tracelessHermitian.mpr
      ⟨isHermitian_commutator hA X.property, by rw [trace_commutator, Complex.zero_re]⟩⟩
  map_add' X Y := by
    apply Subtype.ext
    change (X.val + Y.val) * A - A * (X.val + Y.val) =
      (X.val * A - A * X.val) + (Y.val * A - A * Y.val)
    rw [Matrix.add_mul, Matrix.mul_add]
    abel
  map_smul' r X := by
    apply Subtype.ext
    change (r • X.val) * A - A * (r • X.val) = r • (X.val * A - A * X.val)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- The derivative of the sum of two independently conjugated matrices. -/
def sumOrbitTangent {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (skewAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ×
      skewAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) →ₗ[ℝ] tracelessHermitian n :=
  (orbitTangent hA).coprod (orbitTangent hB)

private theorem trace_commutator_pair (T X A : Matrix (Fin n) (Fin n) ℂ) :
    (T * (X * A - A * X)).trace = ((A * T - T * A) * X).trace := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_mul_cycle' T X A, Matrix.mul_assoc A T X, Matrix.mul_assoc T A X]

private theorem trace_pair_detects_commute {T A : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsHermitian) (hA : A.IsHermitian) :
    (∀ X : skewAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
      (T * (orbitTangent hA X).val).trace.re = 0) ↔ Commute T A := by
  constructor
  · intro h
    let C := A * T - T * A
    have hC : Cᴴ = -C := by
      dsimp only [C]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hT.eq, hA.eq, neg_sub]
    let X : skewAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) := ⟨Cᴴ, by
      change (Cᴴ)ᴴ = -Cᴴ
      rw [Matrix.conjTranspose_conjTranspose, hC, neg_neg]⟩
    have hZero := h X
    change (T * (X.val * A - A * X.val)).trace.re = 0 at hZero
    rw [trace_commutator_pair] at hZero
    change (C * Cᴴ).trace.re = 0 at hZero
    have hHer : (C * Cᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self _
    have hTrace : (C * Cᴴ).trace = 0 := by
      rw [← trace_eq_ofReal_re_of_isHermitian hHer, hZero, Complex.ofReal_zero]
    exact (sub_eq_zero.mp (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hTrace)).symm
  · intro h X
    change (T * (X.val * A - A * X.val)).trace.re = 0
    rw [trace_commutator_pair, h.eq, sub_self, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]

/-- The real trace annihilator of the infinitesimal sum is the common Hermitian commutant. -/
theorem sumOrbitTangent_pair_eq_zero_iff {T A B : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsHermitian) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (∀ X, (T * (sumOrbitTangent hA hB X).val).trace.re = 0) ↔
      Commute T A ∧ Commute T B := by
  rw [← trace_pair_detects_commute hT hA, ← trace_pair_detects_commute hT hB]
  constructor
  · intro h
    exact ⟨fun X ↦ by simpa [sumOrbitTangent] using h (X, 0),
      fun Y ↦ by simpa [sumOrbitTangent] using h (0, Y)⟩
  · rintro ⟨h1, h2⟩ ⟨X,Y⟩
    change (T * ((orbitTangent hA X).val + (orbitTangent hB Y).val)).trace.re = 0
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, h1, h2, add_zero]

/-- The real trace pairing with a Hermitian matrix is a real linear functional on the
traceless Hermitian space. -/
def traceFunctional (T : tracelessHermitian n) : Module.Dual ℝ (tracelessHermitian n) where
  toFun H := (T.val * H.val).trace.re
  map_add' H K := by
    change (T.val * (H.val + K.val)).trace.re = _
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  map_smul' r H := by
    change (T.val * (r • H.val)).trace.re = _
    rw [Matrix.mul_smul, Matrix.trace_smul]
    exact Complex.reCLM.map_smul r _

private def traceDualMap (n : ℕ) :
    tracelessHermitian n →ₗ[ℝ] Module.Dual ℝ (tracelessHermitian n) where
  toFun := traceFunctional
  map_add' T S := by
    ext H
    change ((T.val + S.val) * H.val).trace.re = (T.val * H.val).trace.re + (S.val * H.val).trace.re
    rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  map_smul' r T := by
    ext H
    change ((r • T.val) * H.val).trace.re = r • (T.val * H.val).trace.re
    rw [Matrix.smul_mul, Matrix.trace_smul]
    exact Complex.reCLM.map_smul r _

private theorem traceFunctional_self_eq_zero {T : tracelessHermitian n}
    (h : traceFunctional T T = 0) : T = 0 := by
  have hT := (mem_tracelessHermitian.mp T.property).1
  have hTrace : (T.val * T.val).trace = 0 := by
    rw [← trace_eq_ofReal_re_of_isHermitian (show (T.val * T.val).IsHermitian by
      change (T.val * T.val)ᴴ = _
      rw [Matrix.conjTranspose_mul, hT.eq])]
    change (traceFunctional T T : ℂ) = 0
    rw [h, Complex.ofReal_zero]
  apply Subtype.ext
  change T.val = 0
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  simpa only [hT.eq] using hTrace

private theorem traceDualMap_surjective (n : ℕ) : Function.Surjective (traceDualMap n) := by
  have hInj : Function.Injective (traceDualMap n) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro T hT
    rw [Submodule.mem_bot]
    apply traceFunctional_self_eq_zero
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hT) T
  exact (LinearEquiv.ofInjectiveOfFinrankEq (traceDualMap n) hInj
    Subspace.dual_finrank_eq.symm).surjective

/-- Commuting traceless Hermitian matrices are the only obstruction to arbitrary
trace-preserving first-order changes of the sum. -/
theorem sumOrbitTangent_surjective_iff {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Function.Surjective (sumOrbitTangent hA hB) ↔
      ∀ T : tracelessHermitian n, Commute T.val A → Commute T.val B → T = 0 := by
  constructor
  · intro h T hTA hTB
    obtain ⟨X, hX⟩ := h T
    apply traceFunctional_self_eq_zero
    change (T.val * T.val).trace.re = 0
    have hPair := (sumOrbitTangent_pair_eq_zero_iff
      (mem_tracelessHermitian.mp T.property).1 hA hB).mpr ⟨hTA, hTB⟩ X
    rwa [hX] at hPair
  · intro h
    apply LinearMap.range_eq_top.mp
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    apply le_antisymm _ bot_le
    intro f hf
    rw [Submodule.mem_bot]
    obtain ⟨T, rfl⟩ := traceDualMap_surjective n f
    have hPair : ∀ X, (T.val * (sumOrbitTangent hA hB X).val).trace.re = 0 :=
      fun X ↦ (Submodule.mem_dualAnnihilator _).mp hf _ ⟨X, rfl⟩
    obtain ⟨hTA, hTB⟩ := (sumOrbitTangent_pair_eq_zero_iff
      (mem_tracelessHermitian.mp T.property).1 hA hB).mp hPair
    change traceDualMap n T = 0
    rw [h T hTA hTB, map_zero]

end QtSelection.LR.Horn
