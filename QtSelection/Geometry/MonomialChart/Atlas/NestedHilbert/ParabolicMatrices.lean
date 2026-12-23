import QtSelection.Geometry.MonomialTangent.TraceBridge.MomentCorrection

/-!
# Matrices preserving a coordinate line

The distinguished coordinate is indexed by `none`. Its complementary block
is indexed by the original finite type.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.NestedCommutator

open Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix (Option ι) (Option ι) R

/-- The algebra of matrices preserving the distinguished coordinate line. -/
def linePreserving : Subalgebra R Mat where
  carrier := {M | ∀ i, M (some i) none = 0}
  zero_mem' _ := rfl
  add_mem' hM hN i := by simp [hM i, hN i]
  one_mem' i := by simp
  mul_mem' {M N} hM hN i := by
    change ∀ j : ι, N (some j) none = 0 at hN
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp [hM i, hN]
  algebraMap_mem' r i := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]
    simp

theorem mem_linePreserving_iff (M : Mat) :
    M ∈ linePreserving ↔ ∀ i, M (some i) none = 0 := Iff.rfl

/-- The matrices mapping into the distinguished line and killing that line. -/
def lineRadical : Submodule R Mat where
  carrier := {M | (∀ i j, M (some i) j = 0) ∧ M none none = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl, rfl⟩
  add_mem' hM hN := ⟨fun i j ↦ by simp [hM.1 i j, hN.1 i j], by simp [hM.2, hN.2]⟩
  smul_mem' r M hM := ⟨fun i j ↦ by simp [hM.1 i j], by simp [hM.2]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem mem_lineRadical_iff (M : Mat) :
    M ∈ lineRadical ↔ (∀ i j, M (some i) j = 0) ∧ M none none = 0 := Iff.rfl

theorem lineRadical_mul_mem {T M : Mat} (hT : T ∈ lineRadical) (hM : M ∈ linePreserving) :
    T * M ∈ lineRadical := by
  obtain ⟨hTa, hTb⟩ := (mem_lineRadical_iff T).mp hT
  refine ⟨fun i j ↦ by rw [Matrix.mul_apply]; simp [hTa], ?_⟩
  rw [Matrix.mul_apply, Fintype.sum_option]
  simp [hTb, (mem_linePreserving_iff M).mp hM]

theorem mul_lineRadical_mem {T M : Mat} (hM : M ∈ linePreserving) (hT : T ∈ lineRadical) :
    M * T ∈ lineRadical := by
  obtain ⟨hTa, hTb⟩ := (mem_lineRadical_iff T).mp hT
  refine ⟨fun i j ↦ ?_, ?_⟩
  · rw [Matrix.mul_apply, Fintype.sum_option]
    simp [hTa, (mem_linePreserving_iff M).mp hM]
  · rw [Matrix.mul_apply, Fintype.sum_option]
    simp [hTa, hTb]

omit [DecidableEq ι] in

theorem lineRadical_trace (T : Mat) (h : T ∈ lineRadical) : T.trace = 0 := by
  obtain ⟨ha, hb⟩ := (mem_lineRadical_iff T).mp h
  unfold Matrix.trace
  rw [Fintype.sum_option]
  simp [Matrix.diag, ha, hb]

private theorem single_mem_linePreserving (i j : Option ι)
    (h : j = none → i = none) : (Matrix.single i j (1 : R)) ∈ linePreserving := by
  apply (mem_linePreserving_iff _).mpr
  intro k
  by_cases hj : j = none
  · subst j
    have hi := h rfl
    subst i
    simp [Matrix.single]
  · simp [Matrix.single, hj]

/-- The trace annihilator of line-preserving matrices is their off-diagonal block. -/
theorem mem_lineRadical_iff_trace (T : Mat) :
    T ∈ lineRadical ↔ ∀ M ∈ linePreserving, (T * M).trace = 0 := by
  constructor
  · intro h M hM
    exact lineRadical_trace _ (lineRadical_mul_mem h hM)
  · intro h
    refine (mem_lineRadical_iff T).mpr ⟨?_, ?_⟩
    · intro i j
      simpa [Matrix.trace_mul_single] using
        h (Matrix.single j (some i) 1) (single_mem_linePreserving j (some i) (by simp))
    · simpa [Matrix.trace_mul_single] using
        h (Matrix.single none none 1) (single_mem_linePreserving none none (by simp))

/-- The scalar action of a line-preserving matrix on the distinguished line. -/
def lineScalar : linePreserving (R := R) (ι := ι) →ₐ[R] R where
  toFun M := M.val none none
  map_one' := by simp
  map_mul' M N := by
    change (M.val * N.val) none none = M.val none none * N.val none none
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp [(mem_linePreserving_iff N.val).mp N.prop]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    change (algebraMap R Mat r) none none = r
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]
    simp

@[simp] theorem lineScalar_apply (M : linePreserving (R := R) (ι := ι)) :
    lineScalar M = M.val none none := rfl

/-- The matrix projecting to the distinguished line. -/
def lineProjector : linePreserving (R := R) (ι := ι) :=
  ⟨Matrix.single none none 1, single_mem_linePreserving none none (by simp)⟩

@[simp] theorem lineScalar_lineProjector : lineScalar (lineProjector (R := R) (ι := ι)) = 1 := by
  simp [lineProjector, Matrix.single]

end QtSelection.Geometry.NestedCommutator
