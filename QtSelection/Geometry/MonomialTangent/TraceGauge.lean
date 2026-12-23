import QtSelection.Geometry.MonomialTangent.SymplecticReduction

/-!
# Independence of the trace pairing from matrix bases

Constant conjugation preserves trace. Conjugation by a change of lifted
basis reducing to the identity adds an infinitesimal gauge direction.
-/

noncomputable section

namespace QtSelection.Geometry.SymplecticReduction

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι K
local notation "V" => Matrix ι ι K × Matrix ι ι K

/-- Conjugation by an invertible constant matrix. -/
def conjugateMatrix (g : Mˣ) (A : M) : M :=
  (g : M) * A * (↑g⁻¹ : M)

@[simp] theorem conjugateMatrix_mul (g : Mˣ) (A B : M) :
    conjugateMatrix g (A * B) = conjugateMatrix g A * conjugateMatrix g B := by
  simp only [conjugateMatrix, mul_assoc]
  rw [← mul_assoc (↑g⁻¹ : M) (↑g : M) (B * (↑g⁻¹ : M)), Units.inv_mul, one_mul]

@[simp] theorem conjugateMatrix_add (g : Mˣ) (A B : M) :
    conjugateMatrix g (A + B) = conjugateMatrix g A + conjugateMatrix g B := by
  simp only [conjugateMatrix, Matrix.mul_add, Matrix.add_mul]

@[simp] theorem conjugateMatrix_zero (g : Mˣ) : conjugateMatrix g (0 : M) = 0 := by
  simp [conjugateMatrix]

@[simp] theorem conjugateMatrix_sub (g : Mˣ) (A B : M) :
    conjugateMatrix g (A - B) = conjugateMatrix g A - conjugateMatrix g B := by
  simp only [conjugateMatrix, Matrix.mul_sub, Matrix.sub_mul]

@[simp] theorem trace_conjugateMatrix (g : Mˣ) (A : M) :
    (conjugateMatrix g A).trace = A.trace :=
  Matrix.trace_units_conj g A

/-- Simultaneous constant conjugation of both tangent directions preserves
their trace pairing. -/
theorem traceForm_conjugateMatrix (g : Mˣ) (p q : V) :
    traceForm (conjugateMatrix g p.1, conjugateMatrix g p.2)
      (conjugateMatrix g q.1, conjugateMatrix g q.2) = traceForm p q := by
  simp only [traceForm_apply, ← conjugateMatrix_mul, ← conjugateMatrix_sub, trace_conjugateMatrix]

theorem matrixJet_mul (X A Y B : M) :
    matrixJet X A * matrixJet Y B = matrixJet (X * Y) (X * B + A * Y) := by
  apply (Matrix.dualNumberEquiv (R := K) (n := ι)).injective
  rw [map_mul]
  rfl

theorem matrixJet_map_fst_snd (A : Matrix ι ι (DualNumber K)) :
    matrixJet (A.map TrivSqZeroExt.fst) (A.map TrivSqZeroExt.snd) = A :=
  (Matrix.dualNumberEquiv (R := K) (n := ι)).symm_apply_apply A

@[simp] theorem matrixJet_one_zero : matrixJet (1 : M) 0 = 1 := by
  apply (Matrix.dualNumberEquiv (R := K) (n := ι)).injective
  rw [map_one]
  rfl

/-- The first-order part of a letter after an infinitesimal basis change. -/
theorem matrixJet_infinitesimal_conjugation (X A H : M) :
    matrixJet 1 H * matrixJet X A * matrixJet 1 (-H) =
      matrixJet X (A + (H * X - X * H)) := by
  simp only [matrixJet_mul, one_mul, mul_one, mul_neg, sub_eq_add_neg]
  congr 1
  abel

/-- A constant change of basis conjugates both matrix coefficients. -/
theorem matrixJet_constant_conjugation (g : Mˣ) (X A : M) :
    matrixJet (g : M) 0 * matrixJet X A * matrixJet (↑g⁻¹ : M) 0 =
      matrixJet (conjugateMatrix g X) (conjugateMatrix g A) := by
  simp [matrixJet_mul, conjugateMatrix]

private theorem matrixJet_changeOfBasis_factor (g : Mˣ) (H : M) :
    matrixJet (g : M) H = matrixJet 1 (H * (↑g⁻¹ : M)) * matrixJet (g : M) 0 := by
  simp [matrixJet_mul, mul_assoc]

private theorem matrixJet_changeOfBasis_inv_factor (g : Mˣ) (H : M) :
    matrixJet (↑g⁻¹ : M) (-(↑g⁻¹ : M) * H * (↑g⁻¹ : M)) =
      matrixJet (↑g⁻¹ : M) 0 * matrixJet 1 (-(H * (↑g⁻¹ : M))) := by
  simp [matrixJet_mul, mul_assoc, neg_mul, mul_neg]

/-- A general dual-number basis change acts by constant conjugation and
then by an infinitesimal gauge correction. -/
theorem matrixJet_changeOfBasis_conjugation (g : Mˣ) (H X A : M) :
    matrixJet (g : M) H * matrixJet X A *
        matrixJet (↑g⁻¹ : M) (-(↑g⁻¹ : M) * H * (↑g⁻¹ : M)) =
      matrixJet (conjugateMatrix g X)
        (conjugateMatrix g A +
          (H * (↑g⁻¹ : M) * conjugateMatrix g X - conjugateMatrix g X * (H * (↑g⁻¹ : M)))) := by
  rw [matrixJet_changeOfBasis_factor, matrixJet_changeOfBasis_inv_factor]
  have reassoc :
      (matrixJet 1 (H * (↑g⁻¹ : M)) * matrixJet (g : M) 0) * matrixJet X A *
          (matrixJet (↑g⁻¹ : M) 0 * matrixJet 1 (-(H * (↑g⁻¹ : M)))) =
        (matrixJet 1 (H * (↑g⁻¹ : M)) *
          (matrixJet (g : M) 0 * matrixJet X A * matrixJet (↑g⁻¹ : M) 0)) *
          matrixJet 1 (-(H * (↑g⁻¹ : M))) := by simp only [mul_assoc]
  rw [reassoc, matrixJet_constant_conjugation, matrixJet_infinitesimal_conjugation]

/-- Two commuting first-order pairs have the same pairing after
independent infinitesimal changes of their lifted bases. -/
theorem traceForm_add_gauge (X Y : M) (hXY : Commute X Y)
    (p q : commutingDeformations X Y) (H G : M) :
    traceForm (p.val + matrixGauge X Y H) (q.val + matrixGauge X Y G) =
      traceForm p.val q.val := by
  have hLeft (R : M) (v : commutingDeformations X Y) :
      traceForm (matrixGauge X Y R) v.val = 0 := by
    rw [traceForm_matrixGauge, LinearMap.mem_ker.mp v.prop, mul_zero, Matrix.trace_zero]
  have hRight (R : M) (v : commutingDeformations X Y) :
      traceForm v.val (matrixGauge X Y R) = 0 :=
    traceForm_isAlt.isRefl _ _ (hLeft R v)
  have hCross : traceForm (matrixGauge X Y H) (matrixGauge X Y G) = 0 :=
    hLeft H ⟨matrixGauge X Y G,
      range_matrixGauge_le_commutingDeformations X Y hXY (LinearMap.mem_range_self _ _)⟩
  simp only [map_add, LinearMap.add_apply, hLeft, hRight, hCross, add_zero]

private theorem commute_conjugateMatrix (g : Mˣ) {X Y : M} (h : Commute X Y) :
    Commute (conjugateMatrix g X) (conjugateMatrix g Y) := by
  change conjugateMatrix g X * conjugateMatrix g Y =
    conjugateMatrix g Y * conjugateMatrix g X
  rw [← conjugateMatrix_mul, ← conjugateMatrix_mul, h.eq]

private def conjugateDeformation (g : Mˣ) {X Y : M} (p : commutingDeformations X Y) :
    commutingDeformations (conjugateMatrix g X) (conjugateMatrix g Y) :=
  ⟨(conjugateMatrix g p.val.1, conjugateMatrix g p.val.2), by
    apply LinearMap.mem_ker.mpr
    simp only [momentLinearization_apply, ← conjugateMatrix_mul,
      ← conjugateMatrix_sub, ← conjugateMatrix_add]
    rw [← momentLinearization_apply, LinearMap.mem_ker.mp p.prop, conjugateMatrix_zero]⟩

/-- A common constant change of basis and independent infinitesimal changes
of the lifted bases leave the trace pairing unchanged. -/
theorem traceForm_conjugate_add_gauge (g : Mˣ) (X Y : M) (hXY : Commute X Y)
    (p q : commutingDeformations X Y) (H G : M) :
    traceForm ((conjugateMatrix g p.val.1, conjugateMatrix g p.val.2) +
      matrixGauge (conjugateMatrix g X) (conjugateMatrix g Y) H)
      ((conjugateMatrix g q.val.1, conjugateMatrix g q.val.2) +
        matrixGauge (conjugateMatrix g X) (conjugateMatrix g Y) G) = traceForm p.val q.val := by
  exact (traceForm_add_gauge _ _ (commute_conjugateMatrix g hXY)
    (conjugateDeformation g p) (conjugateDeformation g q) H G).trans
      (traceForm_conjugateMatrix g p.val q.val)

end QtSelection.Geometry.SymplecticReduction
