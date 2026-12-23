import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.DualNumber
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.Tactic.NoncommRing

/-!
# The symplectic form of a commuting matrix tangent

For coordinate matrices `X` and `Y`, the first-order commutation equation
is perpendicular to infinitesimal changes of basis under the trace pairing.
Consequently the quotient by infinitesimal changes of basis inherits a
nondegenerate alternating form.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.SymplecticReduction

open LinearMap

variable {K ι : Type*} [Field K] [Fintype ι]

local notation "M" => Matrix ι ι K
local notation "V" => Matrix ι ι K × Matrix ι ι K

/-- The trace of the linearized matrix form `dX ∧ dY`. -/
def traceForm : LinearMap.BilinForm K V where
  toFun p :=
    { toFun q := (p.1 * q.2 - q.1 * p.2).trace
      map_add' q r := by
        simp only [Prod.snd_add, Prod.fst_add, mul_add, add_mul, Matrix.trace_sub, Matrix.trace_add]
        abel
      map_smul' t q := by
        simp only [Prod.smul_snd, Prod.smul_fst, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
          Matrix.trace_smul, RingHom.id_apply] }
  map_add' p q := by
    apply LinearMap.ext
    intro r
    change (((p.1 + q.1) * r.2 - r.1 * (p.2 + q.2))).trace =
      (p.1 * r.2 - r.1 * p.2).trace + (q.1 * r.2 - r.1 * q.2).trace
    simp only [add_mul, mul_add, Matrix.trace_sub, Matrix.trace_add]
    abel
  map_smul' t p := by
    apply LinearMap.ext
    intro q
    change (((t • p.1) * q.2 - q.1 * (t • p.2))).trace = t • (p.1 * q.2 - q.1 * p.2).trace
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.trace_smul]

@[simp] theorem traceForm_apply (p q : V) :
    traceForm p q = (p.1 * q.2 - q.1 * p.2).trace :=
  rfl

theorem traceForm_isAlt : (traceForm : LinearMap.BilinForm K V).IsAlt := by
  intro p
  simp

theorem traceForm_nondegenerate : (traceForm : LinearMap.BilinForm K V).Nondegenerate := by
  have href : (traceForm : LinearMap.BilinForm K V).IsRefl := traceForm_isAlt.isRefl
  apply (LinearMap.IsRefl.nondegenerate_iff_separatingLeft href).mpr
  rintro ⟨a, b⟩ h
  apply Prod.ext
  · apply Matrix.ext_iff_trace_mul_right.mpr
    intro z
    simpa [traceForm_apply] using h (0, z)
  · apply Matrix.ext_iff_trace_mul_left.mpr
    intro z
    simpa [traceForm_apply] using h (z, 0)

/-- The infinitesimal changes of basis given by conjugation. -/
def matrixGauge (X Y : M) : M →ₗ[K] V :=
  (LinearMap.mulRight K X - LinearMap.mulLeft K X).prod
    (LinearMap.mulRight K Y - LinearMap.mulLeft K Y)

@[simp] theorem matrixGauge_apply (X Y H : M) :
    matrixGauge X Y H = (H * X - X * H, H * Y - Y * H) :=
  rfl

/-- The linear part of the commutator after perturbing the coordinate matrices. -/
def momentLinearization (X Y : M) : V →ₗ[K] M :=
  (LinearMap.mulRight K Y - LinearMap.mulLeft K Y) ∘ₗ LinearMap.fst K M M +
    (LinearMap.mulLeft K X - LinearMap.mulRight K X) ∘ₗ LinearMap.snd K M M

@[simp] theorem momentLinearization_apply (X Y : M) (p : V) :
    momentLinearization X Y p = p.1 * Y - Y * p.1 + (X * p.2 - p.2 * X) :=
  rfl

/-- Trace adjointness identifies the linearized commutator with the
symplectic annihilator of the orbit directions. -/
theorem traceForm_matrixGauge (X Y H : M) (p : V) :
    traceForm (matrixGauge X Y H) p = (H * momentLinearization X Y p).trace := by
  simp only [traceForm_apply, matrixGauge_apply, momentLinearization_apply, sub_mul, mul_add,
    mul_sub, Matrix.trace_sub, Matrix.trace_add, ← mul_assoc]
  rw [Matrix.trace_mul_cycle H p.2 X, Matrix.trace_mul_cycle H Y p.1,
    Matrix.trace_mul_cycle p.1 Y H]
  abel

/-- Pairs preserving commutation to first order. -/
abbrev commutingDeformations (X Y : M) : Submodule K V :=
  LinearMap.ker (momentLinearization X Y)

theorem commutingDeformations_eq_orthogonal (X Y : M) :
    commutingDeformations X Y = traceForm.orthogonal (LinearMap.range (matrixGauge X Y)) := by
  ext p
  rw [LinearMap.mem_ker, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro hp _ hq
    obtain ⟨H, rfl⟩ := hq
    rw [traceForm_matrixGauge, hp, mul_zero, Matrix.trace_zero]
  · intro hp
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro H
    rw [← traceForm_matrixGauge, hp _ (LinearMap.mem_range_self _ _), mul_zero, Matrix.trace_zero]

theorem range_matrixGauge_le_commutingDeformations (X Y : M) (h : Commute X Y) :
    LinearMap.range (matrixGauge X Y) ≤ commutingDeformations X Y := by
  rintro _ ⟨H, rfl⟩
  rw [LinearMap.mem_ker]
  calc
    momentLinearization X Y (matrixGauge X Y H) = H * (X * Y - Y * X) - (X * Y - Y * X) * H := by
      simp only [momentLinearization_apply, matrixGauge_apply]
      noncomm_ring
    _ = 0 := by rw [h.eq, sub_self, mul_zero, zero_mul, sub_self]

/-- Orbit directions in the linearized commutation subspace. -/
def gaugeInDeformations (X Y : M) : Submodule K (commutingDeformations X Y) :=
  (LinearMap.range (matrixGauge X Y)).comap (commutingDeformations X Y).subtype

/-- First-order commuting pairs up to infinitesimal conjugation. -/
abbrev reducedSpace (X Y : M) :=
  commutingDeformations X Y ⧸ gaugeInDeformations X Y

private theorem restriction_isAlt (X Y : M) :
    (traceForm.restrict (commutingDeformations X Y)).IsAlt :=
  fun p ↦ traceForm_isAlt p.val

private theorem gauge_le_ker_restriction (X Y : M) :
    gaugeInDeformations X Y ≤ LinearMap.ker (traceForm.restrict (commutingDeformations X Y)) := by
  intro p hp
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro q
  have hq := (congrArg (fun W : Submodule K V => q.val ∈ W)
    (commutingDeformations_eq_orthogonal X Y)).mp q.prop
  exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hq) p.val hp

/-- The trace form descended to the quotient of commuting deformations. -/
def reducedTraceForm (X Y : M) : LinearMap.BilinForm K (reducedSpace X Y) :=
  LinearMap.IsRefl.liftQ₂ _ (gaugeInDeformations X Y) (restriction_isAlt X Y).isRefl
    (gauge_le_ker_restriction X Y)

@[simp] theorem reducedTraceForm_mk (X Y : M) (p q : commutingDeformations X Y) :
    reducedTraceForm X Y (Submodule.Quotient.mk p) (Submodule.Quotient.mk q) =
      traceForm p.val q.val :=
  rfl

theorem reducedTraceForm_isAlt (X Y : M) : (reducedTraceForm X Y).IsAlt := by
  intro p
  obtain ⟨p, rfl⟩ := (gaugeInDeformations X Y).mkQ_surjective p
  exact traceForm_isAlt p.val

/-- The descended trace form is nondegenerate. -/
theorem reducedTraceForm_nondegenerate (X Y : M) : (reducedTraceForm X Y).Nondegenerate := by
  apply (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (reducedTraceForm_isAlt X Y).isRefl).mpr
  intro p hp
  obtain ⟨p, rfl⟩ := (gaugeInDeformations X Y).mkQ_surjective p
  change (Submodule.Quotient.mk p : reducedSpace X Y) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  have hopen : p.val ∈ traceForm.orthogonal (commutingDeformations X Y) := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro q hq
    have hz : traceForm p.val q = 0 := hp (Submodule.Quotient.mk ⟨q, hq⟩)
    exact traceForm_isAlt.isRefl _ _ hz
  have hRad : traceForm.orthogonal (commutingDeformations X Y) =
      LinearMap.range (matrixGauge X Y) := by
    rw [commutingDeformations_eq_orthogonal]
    have href : (traceForm : LinearMap.BilinForm K V).IsRefl := traceForm_isAlt.isRefl
    exact LinearMap.BilinForm.orthogonal_orthogonal
      (B := (traceForm : LinearMap.BilinForm K V)) traceForm_nondegenerate href _
  exact (congrArg (fun W : Submodule K V => p.val ∈ W) hRad).mp hopen

/-- When the original matrices commute, all orbit directions lie in the
commuting deformation space. -/
def gaugeInDeformationsEquivRange (X Y : M) (h : Commute X Y) :
    gaugeInDeformations X Y ≃ₗ[K] LinearMap.range (matrixGauge X Y) :=
  Submodule.comapSubtypeEquivOfLe (range_matrixGauge_le_commutingDeformations X Y h)

/-- The reduced space has dimension twice the dimension of the common
matrix centralizer. -/
theorem finrank_reducedSpace (X Y : M) (h : Commute X Y) :
    Module.finrank K (reducedSpace X Y) = 2 * Module.finrank K (LinearMap.ker (matrixGauge X Y)) := by
  have hW := (traceForm : LinearMap.BilinForm K V).finrank_orthogonal traceForm_nondegenerate
    (LinearMap.range (matrixGauge X Y))
  rw [← commutingDeformations_eq_orthogonal, Module.finrank_prod] at hW
  have hQ := (gaugeInDeformations X Y).finrank_quotient_add_finrank
  rw [(gaugeInDeformationsEquivRange X Y h).finrank_eq] at hQ
  have hG := (matrixGauge X Y).finrank_range_add_finrank_ker
  change Module.finrank K (reducedSpace X Y) +
      Module.finrank K (LinearMap.range (matrixGauge X Y)) =
      Module.finrank K (commutingDeformations X Y) at hQ
  omega

private theorem commute_of_mem_gaugeKer (X Y : M) (H : LinearMap.ker (matrixGauge X Y)) :
    Commute H.val X ∧ Commute H.val Y := by
  have h := LinearMap.mem_ker.mp H.prop
  exact ⟨sub_eq_zero.mp (congrArg Prod.fst h), sub_eq_zero.mp (congrArg Prod.snd h)⟩

/-- Evaluation at a vector is a linear map on the common centralizer. -/
def gaugeKerEvaluation (X Y : M) (v : ι → K) :
    LinearMap.ker (matrixGauge X Y) →ₗ[K] (ι → K) where
  toFun H := H.val *ᵥ v
  map_add' H G := Matrix.add_mulVec H.val G.val v
  map_smul' t H := Matrix.smul_mulVec t H.val v

variable [DecidableEq ι]

/-- When specified monomial words on the cyclic vector are a basis, evaluation
at that vector identifies the common centralizer with the coordinate module. -/
def gaugeKerEvaluationEquiv (X Y : M) (h : Commute X Y) (v : ι → K)
    (e : ι → ℕ × ℕ) (hBasis : ∀ i, (X ^ (e i).1 * Y ^ (e i).2) *ᵥ v = Pi.single i 1) :
    LinearMap.ker (matrixGauge X Y) ≃ₗ[K] (ι → K) :=
  LinearEquiv.ofBijective (gaugeKerEvaluation X Y v) <| by
    constructor
    · intro H G heval
      apply Subtype.ext
      apply Matrix.ext_of_mulVec_single
      intro i
      let word := X ^ (e i).1 * Y ^ (e i).2
      have heval' : H.val *ᵥ v = G.val *ᵥ v := heval
      have hw : word *ᵥ v = Pi.single i 1 := hBasis i
      rw [← hw, Matrix.mulVec_mulVec v H.val word, Matrix.mulVec_mulVec v G.val word]
      obtain ⟨hHX, hHY⟩ := commute_of_mem_gaugeKer X Y H
      obtain ⟨hGX, hGY⟩ := commute_of_mem_gaugeKer X Y G
      have hH : Commute H.val word := (hHX.pow_right _).mul_right (hHY.pow_right _)
      have hG : Commute G.val word := (hGX.pow_right _).mul_right (hGY.pow_right _)
      rw [hH.eq, hG.eq, ← Matrix.mulVec_mulVec v word H.val, ← Matrix.mulVec_mulVec v word G.val,
        heval']
    · intro w
      let word (i : ι) := X ^ (e i).1 * Y ^ (e i).2
      have hword (i : ι) : word i ∈ LinearMap.ker (matrixGauge X Y) := by
        rw [LinearMap.mem_ker, matrixGauge_apply]
        apply Prod.ext
        · exact sub_eq_zero.mpr
            (((Commute.refl X).pow_left _).mul_left (h.symm.pow_left _)).eq
        · exact sub_eq_zero.mpr
            (((h.pow_left _).mul_left ((Commute.refl Y).pow_left _))).eq
      let H := ∑ i, w i • word i
      refine ⟨⟨H, (LinearMap.ker (matrixGauge X Y)).sum_mem
        (fun i _ => (LinearMap.ker (matrixGauge X Y)).smul_mem (w i) (hword i))⟩, ?_⟩
      change H *ᵥ v = w
      unfold H
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, word, hBasis]
      funext i
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]

/-- A cyclic commuting matrix tangent has twice the dimension of its coordinate module. -/
theorem finrank_reducedSpace_of_wordBasis (X Y : M) (h : Commute X Y) (v : ι → K)
    (e : ι → ℕ × ℕ) (hBasis : ∀ i, (X ^ (e i).1 * Y ^ (e i).2) *ᵥ v = Pi.single i 1) :
    Module.finrank K (reducedSpace X Y) = 2 * Fintype.card ι := by
  rw [finrank_reducedSpace X Y h, (gaugeKerEvaluationEquiv X Y h v e hBasis).finrank_eq,
    Module.finrank_fintype_fun_eq_card]

/-- The dual-number matrix with the given constant and first-order parts. -/
def matrixJet (X U : M) : Matrix ι ι (DualNumber K) :=
  Matrix.dualNumberEquiv.symm ⟨X, U⟩

/-- The linearized commutator is exactly the commutation equation over the dual numbers. -/
theorem matrixJet_commute_iff (X Y : M) (h : Commute X Y) (p : V) :
    Commute (matrixJet X p.1) (matrixJet Y p.2) ↔ p ∈ commutingDeformations X Y := by
  change matrixJet X p.1 * matrixJet Y p.2 =
    matrixJet Y p.2 * matrixJet X p.1 ↔ momentLinearization X Y p = 0
  rw [← (Matrix.dualNumberEquiv (R := K) (n := ι)).injective.eq_iff, map_mul, map_mul]
  simp only [matrixJet]
  have heq : X * p.2 + p.1 * Y - (Y * p.1 + p.2 * X) = momentLinearization X Y p := by
    rw [momentLinearization_apply]
    abel
  constructor
  · intro hp
    have hS := congrArg TrivSqZeroExt.snd hp
    change X * p.2 + p.1 * Y = Y * p.1 + p.2 * X at hS
    rw [← heq, hS, sub_self]
  · intro hp
    apply TrivSqZeroExt.ext
    · exact h.eq
    · change X * p.2 + p.1 * Y = Y * p.1 + p.2 * X
      exact sub_eq_zero.mp (heq.trans hp)

omit [Fintype ι] [DecidableEq ι] in
/-- A matrix shifts basis weights by a fixed degree on every nonzero entry. -/
def HasMatrixShift (weight : ι → ℤ × ℤ) (d : ℤ × ℤ) (a : M) : Prop :=
  ∀ i j, a i j ≠ 0 → weight i - weight j = d

omit [Fintype ι] [DecidableEq ι] in
/-- A pair has bidegree `d` if its horizontal and vertical perturbations
shift basis weights by `d + (1,0)` and `d + (0,1)` respectively. -/
def HasMatrixWeight (weight : ι → ℤ × ℤ) (d : ℤ × ℤ) (p : V) : Prop :=
  HasMatrixShift weight (d + (1, 0)) p.1 ∧ HasMatrixShift weight (d + (0, 1)) p.2

omit [DecidableEq ι] in
private theorem trace_mul_eq_zero_of_weight (weight : ι → ℤ × ℤ) (d e : ℤ × ℤ)
    (a b : M) (ha : ∀ i j, a i j ≠ 0 → weight i - weight j = d)
    (hb : ∀ i j, b i j ≠ 0 → weight i - weight j = e) (h : d + e ≠ 0) :
    (a * b).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases haij : a i j = 0
  · rw [haij, zero_mul]
  by_cases hbji : b j i = 0
  · rw [hbji, mul_zero]
  exfalso
  apply h
  rw [← ha i j haij, ← hb j i hbji]
  abel

private theorem shiftedWeight_ne_zero {d e : ℤ × ℤ} (h : d + e ≠ (-1, -1)) :
    (d + (1, 0)) + (e + (0, 1)) ≠ 0 := by
  intro hc
  apply h
  apply Prod.ext
  · have hx := congrArg Prod.fst hc
    change d.1 + 1 + (e.1 + 0) = 0 at hx
    change d.1 + e.1 = -1
    omega
  · have hy := congrArg Prod.snd hc
    change d.2 + 0 + (e.2 + 1) = 0 at hy
    change d.2 + e.2 = -1
    omega

omit [DecidableEq ι] in
/-- The trace form pairs bidegrees only when they sum to `(-1,-1)`. -/
theorem traceForm_eq_zero_of_weight (weight : ι → ℤ × ℤ) {d e : ℤ × ℤ} {p q : V}
    (hp : HasMatrixWeight weight d p) (hq : HasMatrixWeight weight e q)
    (h : d + e ≠ (-1, -1)) : traceForm p q = 0 := by
  rw [traceForm_apply, Matrix.trace_sub,
    trace_mul_eq_zero_of_weight weight _ _ p.1 q.2 hp.1 hq.2 (shiftedWeight_ne_zero h),
    trace_mul_eq_zero_of_weight weight _ _ q.1 p.2 hq.1 hp.2
      (shiftedWeight_ne_zero (by simpa only [add_comm e d] using h)), sub_self]

omit [Fintype ι] [DecidableEq ι] in
/-- Keep exactly the matrix entries having the prescribed weight shift. -/
def matrixAtShift (weight : ι → ℤ × ℤ) (d : ℤ × ℤ) (a : M) : M :=
  Matrix.of fun i j => if weight i - weight j = d then a i j else 0

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem matrixAtShift_apply (weight : ι → ℤ × ℤ) (d : ℤ × ℤ) (a : M) (i j : ι) :
    matrixAtShift weight d a i j = if weight i - weight j = d then a i j else 0 := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem matrixAtShift_hasShift (weight : ι → ℤ × ℤ) (d : ℤ × ℤ) (a : M) :
    HasMatrixShift weight d (matrixAtShift weight d a) := by
  intro i j h
  by_contra hne
  exact h (by simp [hne])

omit [DecidableEq ι] in
theorem matrixAtShift_mul_of_rightShift (weight : ι → ℤ × ℤ) (d e : ℤ × ℤ)
    (a b : M) (hb : HasMatrixShift weight e b) :
    matrixAtShift weight (d + e) (a * b) = matrixAtShift weight d a * b := by
  ext i j
  simp only [matrixAtShift_apply, Matrix.mul_apply]
  let h : Prop := weight i - weight j = d + e
  let _ : Decidable h := inferInstanceAs (Decidable (weight i - weight j = d + e))
  change (if h then ∑ k, a i k * b k j else 0) =
    ∑ k, (if weight i - weight k = d then a i k else 0) * b k j
  rw [show (if h then ∑ k, a i k * b k j else 0) =
    ∑ k, if h then a i k * b k j else 0 by by_cases hh : h <;> simp [hh]]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hz : b k j = 0
  · simp [hz]
  have hshift : h ↔ weight i - weight k = d := by
    dsimp [h]
    have heq : weight i - weight j = (weight i - weight k) + e := by
      rw [← hb k j hz]
      abel
    rw [heq, add_left_inj]
  by_cases hh : h
  · rw [ite_eq_left hh, ite_eq_left (hshift.mp hh)]
  · have hnot : weight i - weight k ≠ d := fun hk => hh (hshift.mpr hk)
    rw [ite_eq_right hh, ite_eq_right hnot, zero_mul]

omit [DecidableEq ι] in
theorem matrixAtShift_mul_of_leftShift (weight : ι → ℤ × ℤ) (d e : ℤ × ℤ)
    (a b : M) (ha : HasMatrixShift weight d a) :
    matrixAtShift weight (d + e) (a * b) = a * matrixAtShift weight e b := by
  ext i j
  simp only [matrixAtShift_apply, Matrix.mul_apply]
  let h : Prop := weight i - weight j = d + e
  let _ : Decidable h := inferInstanceAs (Decidable (weight i - weight j = d + e))
  change (if h then ∑ k, a i k * b k j else 0) =
    ∑ k, a i k * (if weight k - weight j = e then b k j else 0)
  rw [show (if h then ∑ k, a i k * b k j else 0) =
    ∑ k, if h then a i k * b k j else 0 by by_cases hh : h <;> simp [hh]]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hz : a i k = 0
  · simp [hz]
  have hshift : h ↔ weight k - weight j = e := by
    dsimp [h]
    rw [← ha i k hz]
    have heq : weight i - weight j = (weight i - weight k) + (weight k - weight j) := by abel
    rw [heq, add_right_inj]
  by_cases hh : h
  · rw [ite_eq_left hh, ite_eq_left (hshift.mp hh)]
  · have hnot : weight k - weight j ≠ e := fun hk => hh (hshift.mpr hk)
    rw [ite_eq_right hh, ite_eq_right hnot, mul_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- Extract one bidegree from a perturbation of the two coordinate matrices. -/
def projectMatrixDirection (weight : ι → ℤ × ℤ) (d : ℤ × ℤ) (p : V) : V :=
  (matrixAtShift weight (d + (1, 0)) p.1, matrixAtShift weight (d + (0, 1)) p.2)

omit [Fintype ι] [DecidableEq ι] in
theorem projectMatrixDirection_hasWeight (weight : ι → ℤ × ℤ) (d : ℤ × ℤ) (p : V) :
    HasMatrixWeight weight d (projectMatrixDirection weight d p) :=
  ⟨matrixAtShift_hasShift _ _ _, matrixAtShift_hasShift _ _ _⟩

omit [Fintype ι] [DecidableEq ι] in
theorem matrixAtShift_add (weight : ι → ℤ × ℤ) (d : ℤ × ℤ) (a b : M) :
    matrixAtShift weight d (a + b) = matrixAtShift weight d a + matrixAtShift weight d b := by
  ext i j
  by_cases h : weight i - weight j = d <;> simp [h]

omit [Fintype ι] [DecidableEq ι] in
theorem matrixAtShift_sub (weight : ι → ℤ × ℤ) (d : ℤ × ℤ) (a b : M) :
    matrixAtShift weight d (a - b) = matrixAtShift weight d a - matrixAtShift weight d b := by
  ext i j
  by_cases h : weight i - weight j = d <;> simp [h]

omit [Fintype ι] [DecidableEq ι] in
theorem matrixAtShift_zero (weight : ι → ℤ × ℤ) (d : ℤ × ℤ) :
    matrixAtShift (K := K) weight d (0 : M) = 0 := by
  ext i j
  simp

omit [DecidableEq ι] in
/-- The linearized commutator raises bidegrees by `(1,1)`. -/
theorem momentLinearization_projectMatrixDirection (weight : ι → ℤ × ℤ)
    (X Y : M) (hX : HasMatrixShift weight (1, 0) X) (hY : HasMatrixShift weight (0, 1) Y)
    (d : ℤ × ℤ) (p : V) :
    momentLinearization X Y (projectMatrixDirection weight d p) =
      matrixAtShift weight (d + (1, 1)) (momentLinearization X Y p) := by
  have hxy : (d + (1, 0)) + (0, 1) = d + (1, 1) := by rw [add_assoc]; rfl
  have hyx : (0, 1) + (d + (1, 0)) = d + (1, 1) := by rw [add_comm, hxy]
  have hyx' : (d + (0, 1)) + (1, 0) = d + (1, 1) := by rw [add_assoc]; rfl
  have hxy' : (1, 0) + (d + (0, 1)) = d + (1, 1) := by rw [add_comm, hyx']
  have hAY := matrixAtShift_mul_of_rightShift weight (d + (1, 0)) (0, 1) p.1 Y hY
  have hYA := matrixAtShift_mul_of_leftShift weight (0, 1) (d + (1, 0)) Y p.1 hY
  have hXB := matrixAtShift_mul_of_leftShift weight (1, 0) (d + (0, 1)) X p.2 hX
  have hBX := matrixAtShift_mul_of_rightShift weight (d + (0, 1)) (1, 0) p.2 X hX
  rw [hxy] at hAY
  rw [hyx] at hYA
  rw [hxy'] at hXB
  rw [hyx'] at hBX
  simp only [momentLinearization_apply, projectMatrixDirection, matrixAtShift_add,
    matrixAtShift_sub, hAY, hYA, hXB, hBX]

omit [DecidableEq ι] in
theorem projectMatrixDirection_mem_commutingDeformations (weight : ι → ℤ × ℤ) (X Y : M)
    (hX : HasMatrixShift weight (1, 0) X) (hY : HasMatrixShift weight (0, 1) Y)
    (d : ℤ × ℤ) {p : V} (hp : p ∈ commutingDeformations X Y) :
    projectMatrixDirection weight d p ∈ commutingDeformations X Y := by
  rw [LinearMap.mem_ker] at hp ⊢
  rw [momentLinearization_projectMatrixDirection weight X Y hX hY, hp, matrixAtShift_zero]

omit [DecidableEq ι] in
/-- The finite set of possible bidegrees of a pair of coordinate variations. -/
def matrixDirectionWeights (weight : ι → ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (Finset.univ : Finset (ι × ι)).image (fun ij => weight ij.1 - weight ij.2 - (1, 0)) ∪
  (Finset.univ : Finset (ι × ι)).image (fun ij => weight ij.1 - weight ij.2 - (0, 1))

omit [Fintype ι] [DecidableEq ι] in
private theorem sum_matrixAtShift (weight : ι → ℤ × ℤ) (s : Finset (ℤ × ℤ))
    (u : ℤ × ℤ) (h : ∀ i j, weight i - weight j - u ∈ s) (p : M) :
    ∑ d ∈ s, matrixAtShift weight (d + u) p = p := by
  ext i j
  rw [Matrix.sum_apply]
  have hcond (d : ℤ × ℤ) : weight i - weight j = d + u ↔ d = weight i - weight j - u := by
    constructor
    · intro he
      rw [he, add_sub_cancel_right]
    · intro he
      rw [he, sub_add_cancel]
  simp only [matrixAtShift_apply, hcond, Finset.sum_ite_eq', h i j, ite_true]

omit [DecidableEq ι] in
/-- Every matrix pair is the sum of its bidegree projections. -/
theorem sum_projectMatrixDirection (weight : ι → ℤ × ℤ) (p : V) :
    ∑ d ∈ matrixDirectionWeights weight, projectMatrixDirection weight d p = p := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact sum_matrixAtShift weight _ (1, 0)
      (fun i j => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
      p.1
  · rw [Prod.snd_sum]
    exact sum_matrixAtShift weight _ (0, 1)
      (fun i j => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
      p.2

omit [DecidableEq ι] in
theorem projectMatrixDirection_eq_zero_of_notMem (weight : ι → ℤ × ℤ) (d : ℤ × ℤ)
    (p : V) (hd : d ∉ matrixDirectionWeights weight) :
    projectMatrixDirection weight d p = 0 := by
  have h (i j : ι) (u : ℤ × ℤ) (hu : weight i - weight j - u ∈ matrixDirectionWeights weight) :
      weight i - weight j ≠ d + u := by
    intro hx
    apply hd
    rwa [hx, add_sub_cancel_right] at hu
  apply Prod.ext
  · ext i j
    change matrixAtShift weight (d + (1, 0)) p.1 i j = 0
    rw [matrixAtShift_apply, ite_eq_right (h i j (1, 0) (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)))]
  · ext i j
    change matrixAtShift weight (d + (0, 1)) p.2 i j = 0
    rw [matrixAtShift_apply, ite_eq_right (h i j (0, 1) (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)))]

omit [DecidableEq ι] in
theorem sum_projectMatrixDirection_insert (weight : ι → ℤ × ℤ) (d : ℤ × ℤ) (p : V) :
    ∑ e ∈ insert d (matrixDirectionWeights weight), projectMatrixDirection weight e p = p := by
  by_cases hd : d ∈ matrixDirectionWeights weight
  · rw [Finset.insert_eq_of_mem hd, sum_projectMatrixDirection]
  · rw [Finset.sum_insert hd, projectMatrixDirection_eq_zero_of_notMem weight d p hd,
      zero_add, sum_projectMatrixDirection]

end QtSelection.Geometry.SymplecticReduction
