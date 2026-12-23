import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ParabolicMatrices
import QtSelection.Geometry.MonomialTangent.TraceBridge.MomentSplit

/-!
# The linearized commutator for a cyclic pair preserving a line

The scalar action on the line supplements the usual cyclic word trace tests.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.NestedCommutator

open Matrix SymplecticReduction

section Rings

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix (Option ι) (Option ι) R
local notation "Par" => linePreserving (R := R) (ι := ι)

/-- The linearized commutator with both perturbations preserving the line. -/
def lineMoment (X Y : Par) : Par × Par →ₗ[R] Mat :=
  (TraceBridge.commutatorLinearization X.val Y.val).comp
    (LinearMap.prodMap (Par).toSubmodule.subtype (Par).toSubmodule.subtype)

theorem lineMoment_apply_formula (X Y : Par) (p : Par × Par) :
    lineMoment X Y p = p.1.val * Y.val - Y.val * p.1.val +
      (X.val * p.2.val - p.2.val * X.val) := rfl

/-- Cyclic word matrices in the two given coordinates. -/
def word (X Y : Par) (w : ℕ × ℕ) : Par := X ^ w.1 * Y ^ w.2

@[simp] theorem word_val (X Y : Par) (w : ℕ × ℕ) :
    (word X Y w).val = X.val ^ w.1 * Y.val ^ w.2 := rfl

end Rings

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix (Option ι) (Option ι) K
local notation "Par" => linePreserving (R := K) (ι := ι)
local notation "Rad" => lineRadical (R := K) (ι := ι)

@[simp] theorem lineMoment_apply (X Y : Par) (p : Par × Par) :
    lineMoment X Y p = momentLinearization X.val Y.val (p.1.val, p.2.val) := rfl

private def traceProduct : LinearMap.BilinForm K Mat where
  toFun T := (Matrix.traceLinearMap (Option ι) K K).comp (LinearMap.mulLeft K T)
  map_add' T U := by
    ext C
    change ((T + U) * C).trace = (T * C).trace + (U * C).trace
    rw [add_mul, Matrix.trace_add]
  map_smul' r T := by
    ext C
    change ((r • T) * C).trace = r • (T * C).trace
    rw [Matrix.smul_mul, Matrix.trace_smul]

private theorem traceProduct_nondegenerate :
    (traceProduct : LinearMap.BilinForm K Mat).Nondegenerate := by
  constructor
  · intro T h
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro C
    rw [zero_mul, Matrix.trace_zero]
    exact h C
  · intro C h
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro T
    rw [mul_zero, Matrix.trace_zero]
    exact h T

private theorem traceProduct_isSymm : (traceProduct : LinearMap.BilinForm K Mat).IsSymm :=
  ⟨Matrix.trace_mul_comm⟩

private def bracket (T M : Mat) : Mat := T * M - M * T

private theorem mem_orthogonal_lineMoment_iff (X Y : Par) (T : Mat) :
    T ∈ traceProduct.orthogonal (LinearMap.range (lineMoment X Y)) ↔
      bracket T X.val ∈ Rad ∧ bracket T Y.val ∈ Rad := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h
    constructor
    · rw [mem_lineRadical_iff_trace]
      intro C hC
      have hc := h _ (LinearMap.mem_range_self _ (0, ⟨C, hC⟩))
      change (lineMoment X Y (0, ⟨C, hC⟩) * T).trace = 0 at hc
      rw [Matrix.trace_mul_comm, lineMoment_apply, ← traceForm_matrixGauge] at hc
      simpa only [traceForm_apply, matrixGauge_apply, Prod.fst, Prod.snd,
        Subalgebra.coe_zero, zero_mul, sub_zero, bracket] using hc
    · rw [mem_lineRadical_iff_trace]
      intro C hC
      have hc := h _ (LinearMap.mem_range_self _ (⟨C, hC⟩, 0))
      change (lineMoment X Y (⟨C, hC⟩, 0) * T).trace = 0 at hc
      rw [Matrix.trace_mul_comm, lineMoment_apply, ← traceForm_matrixGauge] at hc
      simpa only [traceForm_apply, matrixGauge_apply, Prod.fst, Prod.snd,
        Subalgebra.coe_zero, mul_zero, zero_sub, Matrix.trace_neg, neg_eq_zero,
        Matrix.trace_mul_comm C, bracket] using hc
  · rintro ⟨hx, hy⟩ _ ⟨p, rfl⟩
    change (lineMoment X Y p * T).trace = 0
    rw [Matrix.trace_mul_comm, lineMoment_apply, ← traceForm_matrixGauge,
      traceForm_apply, matrixGauge_apply, Matrix.trace_sub]
    have hx' := (mem_lineRadical_iff_trace _).mp hx p.2.val p.2.property
    have hy' := (mem_lineRadical_iff_trace _).mp hy p.1.val p.1.property
    change (bracket T X.val * p.2.val).trace - (p.1.val * bracket T Y.val).trace = 0
    rw [Matrix.trace_mul_comm p.1.val, hx', hy', sub_self]

private theorem bracket_mul_mem {T : Mat} {A B : Par}
    (ha : bracket T A.val ∈ Rad) (hb : bracket T B.val ∈ Rad) :
    bracket T (A * B).val ∈ Rad := by
  have eq : bracket T (A * B).val = bracket T A.val * B.val + A.val * bracket T B.val := by
    change T * (A.val * B.val) - A.val * B.val * T = _
    unfold bracket
    noncomm_ring
  rw [eq]
  exact (Rad).add_mem (lineRadical_mul_mem ha B.prop) (mul_lineRadical_mem A.prop hb)

private theorem bracket_pow_mem {T : Mat} {A : Par} (hA : bracket T A.val ∈ Rad) (k : ℕ) :
    bracket T (A ^ k).val ∈ Rad := by
  induction k with
  | zero => simp [bracket]
  | succ k ih =>
    rw [pow_succ]
    exact bracket_mul_mem ih hA

private theorem bracket_word_mem {T : Mat} {X Y : Par}
    (hx : bracket T X.val ∈ Rad) (hy : bracket T Y.val ∈ Rad) (w : ℕ × ℕ) :
    bracket T (word X Y w).val ∈ Rad :=
  bracket_mul_mem (bracket_pow_mem hx _) (bracket_pow_mem hy _)

theorem cyclicWord_commutes (X Y : Par) (h : Commute X.val Y.val)
    (e f : ℕ × ℕ) : Commute (word X Y e).val (word X Y f).val := by
  simp only [word_val]
  have hx := ((Commute.refl X.val).pow_left e.1).mul_left (h.symm.pow_left e.2)
  have hy := (h.pow_left e.1).mul_left ((Commute.refl Y.val).pow_left e.2)
  exact (hx.pow_right f.1).mul_right (hy.pow_right f.2)

private theorem topRows_eq_wordSum (W : Option ι → Mat) (v : Option ι → K)
    (hw : ∀ i, W i *ᵥ v = Pi.single i 1) (hWW : ∀ i j, Commute (W i) (W j))
    (T : Mat) (hT : ∀ i, bracket T (W i) ∈ Rad) :
    ∀ i j, T (some i) j = (∑ k, (T *ᵥ v) k • W k : Mat) (some i) j := by
  let G : Mat := ∑ k, (T *ᵥ v) k • W k
  have hG : G *ᵥ v = T *ᵥ v := by
    unfold G
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, hw]
    funext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  intro i j
  have hBr := (mem_lineRadical_iff _).mp (hT j)
  have hRow :
      ((T * W j) *ᵥ v) (some i) = ((W j * T) *ᵥ v) (some i) := by
    apply sub_eq_zero.mp
    change (((T * W j) *ᵥ v) (some i) - ((W j * T) *ᵥ v) (some i)) = 0
    rw [← Pi.sub_apply, ← Matrix.sub_mulVec]
    change ∑ k, bracket T (W j) (some i) k * v k = 0
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hBr.1 i k, zero_mul]
  have hc : Commute G (W j) :=
    Commute.sum_left _ _ _ (fun k _ ↦ (hWW k j).smul_left _)
  change T.col j (some i) = G.col j (some i)
  rw [← Matrix.mulVec_single_one T j, ← Matrix.mulVec_single_one G j, ← hw j]
  change (T *ᵥ (W j *ᵥ v)) (some i) = (G *ᵥ (W j *ᵥ v)) (some i)
  rw [Matrix.mulVec_mulVec v T (W j), Matrix.mulVec_mulVec v G (W j), hc.eq, hRow,
    ← Matrix.mulVec_mulVec v (W j) T, ← Matrix.mulVec_mulVec v (W j) G, hG]

private theorem mem_range_lineMoment_iff_of_matrixBasis (X Y : Par) (v : Option ι → K)
    (W : Option ι → Mat) (hw : ∀ i, W i *ᵥ v = Pi.single i 1)
    (hWW : ∀ i j, Commute (W i) (W j))
    (hWRad : ∀ T : Mat, bracket T X.val ∈ Rad → bracket T Y.val ∈ Rad →
      ∀ i, bracket T (W i) ∈ Rad)
    (hWXY : ∀ i, Commute (W i) X.val ∧ Commute (W i) Y.val) (C : Mat) :
    C ∈ LinearMap.range (lineMoment X Y) ↔
      C ∈ Par ∧ C none none = 0 ∧ ∀ i, (W i * C).trace = 0 := by
  constructor
  · rintro ⟨p, rfl⟩
    let d := p.1 * Y - Y * p.1 + (X * p.2 - p.2 * X)
    have hd : lineMoment X Y p = d.val := rfl
    refine ⟨hd.symm ▸ d.prop, ?_, ?_⟩
    · change lineScalar (R := K) d = 0
      simp only [d, map_add, map_sub, map_mul]
      ring
    · intro i
      have hWi : W i ∈ traceProduct.orthogonal (LinearMap.range (lineMoment X Y)) := by
        apply (mem_orthogonal_lineMoment_iff X Y _).mpr
        simp [bracket, (hWXY i).1.eq, (hWXY i).2.eq]
      have hz := (LinearMap.BilinForm.mem_orthogonal_iff.mp hWi) _ (LinearMap.mem_range_self _ p)
      change (lineMoment X Y p * W i).trace = 0 at hz
      rwa [Matrix.trace_mul_comm] at hz
  · rintro ⟨hC, hLine, hTrace⟩
    rw [← LinearMap.BilinForm.orthogonal_orthogonal (B := traceProduct)
      traceProduct_nondegenerate traceProduct_isSymm.isRefl (LinearMap.range (lineMoment X Y)),
      LinearMap.BilinForm.mem_orthogonal_iff]
    intro T hT
    obtain ⟨hx, hy⟩ := (mem_orthogonal_lineMoment_iff X Y T).mp hT
    let G : Mat := ∑ k, (T *ᵥ v) k • W k
    let c := (T - G) none none
    let E : Mat := (lineProjector (R := K) (ι := ι)).val
    let U := T - G - c • E
    have hU : U ∈ Rad := by
      apply (mem_lineRadical_iff U).mpr
      refine ⟨fun i j ↦ ?_, ?_⟩
      · have hh := topRows_eq_wordSum W v hw hWW T (hWRad T hx hy) i j
        change T (some i) j = G (some i) j at hh
        simp [U, hh, E, lineProjector, Matrix.single]
      · simp [U, c, E, lineProjector, Matrix.single]
    have hG : (G * C).trace = 0 := by
      unfold G
      simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul]
      exact Finset.sum_eq_zero (fun j _ ↦ by rw [show (W j * C).trace = 0 from hTrace j, smul_zero])
    have hE : (E * C).trace = 0 := by
      change (Matrix.single none none 1 * C).trace = 0
      simp [Matrix.trace_single_mul, hLine]
    have hU' := (mem_lineRadical_iff_trace U).mp hU C hC
    have heq : T = G + c • E + U := by
      dsimp only [U]
      abel
    change (T * C).trace = 0
    rw [heq, add_mul, add_mul, Matrix.trace_add, Matrix.trace_add, Matrix.smul_mul,
      Matrix.trace_smul, hG, hE, hU', smul_zero, add_zero, add_zero]

private def adjustLastWord (W : Option ι → Mat) (v : Option ι → K) : Option ι → Mat
  | none => W none - ∑ j : ι, (W none *ᵥ v) (some j) • W (some j)
  | some i => W (some i)


private theorem adjustLastWord_commutes (W : Option ι → Mat) (v : Option ι → K)
    (M : Mat) (hc : ∀ j, Commute (W j) M) (i : Option ι) :
    Commute (adjustLastWord W v i) M := by
  cases i with
  | none =>
    apply (hc none).sub_left
    exact Commute.sum_left _ _ _ (fun j _ ↦ (hc (some j)).smul_left _)
  | some i => exact hc (some i)

private def bracketLinear (T : Mat) : Mat →ₗ[K] Mat :=
  LinearMap.mulLeft K T - LinearMap.mulRight K T

private theorem bracket_adjustLastWord (W : Option ι → Mat) (v : Option ι → K)
    (T : Mat) (hT : ∀ i, bracket T (W i) ∈ Rad) (i : Option ι) :
    bracket T (adjustLastWord W v i) ∈ Rad := by
  cases i with
  | none =>
    change bracketLinear T (W none - ∑ j : ι, (W none *ᵥ v) (some j) • W (some j)) ∈ Rad
    rw [map_sub, map_sum]
    refine (Rad).sub_mem (hT none) ((Rad).sum_mem fun j _ ↦ ?_)
    rw [map_smul]
    exact (Rad).smul_mem _ (hT (some j))
  | some i => exact hT (some i)

private theorem adjustLastWord_basis (W : Option ι → Mat) (v : Option ι → K)
    (hs : ∀ i : ι, W (some i) *ᵥ v = Pi.single (some i) 1)
    (hn : (W none *ᵥ v) none = 1) :
    ∀ i, adjustLastWord W v i *ᵥ v = Pi.single i 1 := by
  intro i
  cases i with
  | some i => exact hs i
  | none =>
    rw [adjustLastWord, Matrix.sub_mulVec, Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec, hs]
    funext j
    cases j with
    | none => simp [hn, Finset.sum_apply]
    | some j => simp [Finset.sum_apply, Pi.single_apply, mul_ite]

private theorem adjustLastWord_mem (W : Option ι → Mat) (v : Option ι → K)
    (hW : ∀ i, W i ∈ Par) (i : Option ι) : adjustLastWord W v i ∈ Par := by
  cases i with
  | some i => exact hW (some i)
  | none =>
    exact (Par).sub_mem (hW none) ((Par).toSubmodule.sum_mem fun j _ ↦
      (Par).toSubmodule.smul_mem _ (hW (some j)))

private theorem normalizedDistinguished_trace_zero
    (W : Option ι → Mat) (v : Option ι → K)
    (hc : ∀ i j, Commute (W i) (W j)) (hp : ∀ i, W i ∈ Par)
    (hw : ∀ i, W i *ᵥ v = Pi.single i 1) (C : Mat) (hC : C ∈ Par) (hLine : C none none = 0) :
    (W none * C).trace = 0 := by
  have htop (i : ι) (j : Option ι) : W none (some i) j = 0 := by
    have he : (W none).col j = (W j).col none := by
      rw [← Matrix.mulVec_single_one (W none) j, ← Matrix.mulVec_single_one (W j) none,
        ← hw j, ← hw none, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (hc none j).eq]
    exact (congrFun he (some i)).trans ((mem_linePreserving_iff _).mp (hp j) i)
  have he : C * W none = 0 := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_option, Matrix.zero_apply]
    have hcol (i : Option ι) : C i none = 0 := by
      cases i with
      | none => exact hLine
      | some i => exact (mem_linePreserving_iff _).mp hC i
    simp only [hcol, htop, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Matrix.trace_mul_comm, he, Matrix.trace_zero]

/-- The independent tests characterize the commutator image when the
ordinary words are the chosen quotient basis and the last word has
distinguished coefficient one. Its other coordinates can be arbitrary. -/
theorem mem_range_lineMoment_iff_adapted (X Y : Par) (h : Commute X.val Y.val)
    (v : Option ι → K) (e : Option ι → ℕ × ℕ)
    (hs : ∀ i : ι, (word X Y (e (some i))).val *ᵥ v = Pi.single (some i) 1)
    (hn : ((word X Y (e none)).val *ᵥ v) none = 1) (C : Mat) :
    C ∈ LinearMap.range (lineMoment X Y) ↔
      C ∈ Par ∧ C none none = 0 ∧ ∀ i : ι, ((word X Y (e (some i))).val * C).trace = 0 := by
  let W (i : Option ι) := (word X Y (e i)).val
  let N := adjustLastWord W v
  have hW (i j : Option ι) : Commute (W i) (W j) := cyclicWord_commutes X Y h (e i) (e j)
  have hN (i j : Option ι) : Commute (N i) (N j) :=
    adjustLastWord_commutes W v _ (fun k ↦ (adjustLastWord_commutes W v _ (fun l ↦ hW l k) j).symm) i
  have hNP (i : Option ι) : N i ∈ Par :=
    adjustLastWord_mem W v (fun j ↦ (word X Y (e j)).property) i
  have hBasis := adjustLastWord_basis W v hs hn
  have hWRad (T : Mat) (hX : bracket T X.val ∈ Rad) (hY : bracket T Y.val ∈ Rad) (i : Option ι) :
      bracket T (N i) ∈ Rad :=
    bracket_adjustLastWord W v T (fun j ↦ bracket_word_mem hX hY (e j)) i
  have hWXY (i : Option ι) : Commute (N i) X.val ∧ Commute (N i) Y.val := by
    constructor
    · apply adjustLastWord_commutes
      intro j
      exact ((Commute.refl X.val).pow_left (e j).1).mul_left (h.symm.pow_left (e j).2)
    · apply adjustLastWord_commutes
      intro j
      exact (h.pow_left (e j).1).mul_left ((Commute.refl Y.val).pow_left (e j).2)
  rw [mem_range_lineMoment_iff_of_matrixBasis X Y v N hBasis hN hWRad hWXY]
  constructor
  · rintro ⟨hP, hL, hTr⟩
    exact ⟨hP, hL, fun i ↦ hTr (some i)⟩
  · rintro ⟨hP, hL, hTr⟩
    refine ⟨hP, hL, fun i ↦ ?_⟩
    cases i with
    | none => exact normalizedDistinguished_trace_zero N v hN hNP hBasis C hP hL
    | some i => exact hTr i

end QtSelection.Geometry.NestedCommutator
