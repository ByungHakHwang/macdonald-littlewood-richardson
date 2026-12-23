import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Matrices on tensor slots

Indexing the tensor basis by tuples makes the matrix of a tensor product a
product of matrix entries. An operator acting in one slot is the identity
on every other slot.
-/

namespace QtSelection.Geometry.DeterminantLaw

variable {ι κ ν R T : Type*}

section Tensor

variable [Fintype ι] [CommSemiring R]

/-- The matrix of a tensor of slotwise operators in the tuple basis. -/
def tensorMatrix (A : ι → Matrix ν ν R) : Matrix (ι → ν) (ι → ν) R :=
  Matrix.of fun a b ↦ ∏ i, A i (a i) (b i)

@[simp]
theorem tensorMatrix_apply (A : ι → Matrix ν ν R) (a b : ι → ν) :
    tensorMatrix A a b = ∏ i, A i (a i) (b i) :=
  rfl

theorem tensorMatrix_map [CommSemiring T] (f : R →+* T) (A : ι → Matrix ν ν R) :
    (tensorMatrix A).map f = tensorMatrix (fun i ↦ (A i).map f) := by
  ext a b
  exact map_prod f _ _

@[simp]
theorem tensorMatrix_one [DecidableEq ι] [DecidableEq ν] :
    tensorMatrix (fun _ : ι ↦ (1 : Matrix ν ν R)) = 1 := by
  ext a b
  by_cases hab : a = b
  · subst b
    simp
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := not_forall.mp (mt funext hab)
    rw [Matrix.one_apply_ne hab, tensorMatrix_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem tensorMatrix_mul [DecidableEq ι] [Fintype ν] (A B : ι → Matrix ν ν R) :
    tensorMatrix (fun i ↦ A i * B i) = tensorMatrix A * tensorMatrix B := by
  ext a b
  simp only [Matrix.mul_apply, tensorMatrix_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun i j ↦ A i (a i) j * B i j (b i))

end Tensor

/-- Relabel the slots of a tuple by precomposing with the inverse label map. -/
def tensorSlotEquiv (e : ι ≃ κ) (ν : Type*) : (ι → ν) ≃ (κ → ν) :=
  e.arrowCongr (Equiv.refl ν)

@[simp]
theorem tensorSlotEquiv_apply (e : ι ≃ κ) (a : ι → ν) (j : κ) :
    tensorSlotEquiv e ν a j = a (e.symm j) :=
  rfl

@[simp]
theorem tensorSlotEquiv_symm_apply (e : ι ≃ κ) (a : κ → ν) (i : ι) :
    (tensorSlotEquiv e ν).symm a i = a (e i) :=
  rfl

theorem reindex_tensorMatrix [Fintype ι] [Fintype κ] [CommSemiring R]
    (e : ι ≃ κ) (A : ι → Matrix ν ν R) :
    Matrix.reindex (tensorSlotEquiv e ν) (tensorSlotEquiv e ν) (tensorMatrix A) =
      tensorMatrix (A ∘ e.symm) := by
  ext a b
  simp only [Matrix.reindex_apply, tensorMatrix_apply]
  exact Fintype.prod_equiv e _ _ (by intro i; simp)

section Slot

variable [Fintype ι] [DecidableEq ι] [DecidableEq ν] [CommSemiring R]

/-- The operator acting by `M` in slot `i` and by the identity elsewhere. -/
def slotMatrix (i : ι) (M : Matrix ν ν R) : Matrix (ι → ν) (ι → ν) R :=
  tensorMatrix (fun j ↦ if j = i then M else 1)

theorem slotMatrix_apply (i : ι) (M : Matrix ν ν R) (a b : ι → ν) :
    slotMatrix i M a b = M (a i) (b i) *
      ∏ j ∈ (Finset.univ.erase i), (1 : Matrix ν ν R) (a j) (b j) := by
  rw [slotMatrix, tensorMatrix_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · exact Finset.prod_congr rfl (fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1])

@[simp]
theorem slotMatrix_one (i : ι) :
    slotMatrix i (1 : Matrix ν ν R) = 1 := by
  simp [slotMatrix]

@[simp]
theorem slotMatrix_zero (i : ι) :
    slotMatrix i (0 : Matrix ν ν R) = 0 := by
  ext a b
  simp [slotMatrix_apply]

theorem slotMatrix_add (i : ι) (A B : Matrix ν ν R) :
    slotMatrix i (A + B) = slotMatrix i A + slotMatrix i B := by
  ext a b
  simp [slotMatrix_apply, add_mul]

theorem slotMatrix_smul (i : ι) (r : R) (M : Matrix ν ν R) :
    slotMatrix i (r • M) = r • slotMatrix i M := by
  ext a b
  simp only [slotMatrix_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem slotMatrix_mul [Fintype ν] (i : ι) (A B : Matrix ν ν R) :
    slotMatrix i (A * B) = slotMatrix i A * slotMatrix i B := by
  unfold slotMatrix
  rw [← tensorMatrix_mul]
  apply congrArg tensorMatrix
  funext j
  by_cases hj : j = i <;> simp [hj]

/-- Insertion of a matrix in a slot is a ring homomorphism. -/
def slotMatrixRingHom [Fintype ν] (i : ι) : Matrix ν ν R →+* Matrix (ι → ν) (ι → ν) R where
  toFun := slotMatrix i
  map_zero' := slotMatrix_zero i
  map_one' := slotMatrix_one i
  map_add' := slotMatrix_add i
  map_mul' := slotMatrix_mul i

@[simp]
theorem slotMatrixRingHom_apply [Fintype ν] (i : ι) (M : Matrix ν ν R) :
    slotMatrixRingHom i M = slotMatrix i M :=
  rfl

/-- Insertion of a matrix in a slot respects the scalar algebra structure. -/
def slotMatrixAlgHom [Fintype ν] (i : ι) : Matrix ν ν R →ₐ[R] Matrix (ι → ν) (ι → ν) R where
  __ := slotMatrixRingHom i
  commutes' r := by
    show slotMatrix i (algebraMap R (Matrix ν ν R) r) = algebraMap R (Matrix (ι → ν) (ι → ν) R) r
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      slotMatrix_smul, slotMatrix_one]

@[simp]
theorem slotMatrixAlgHom_apply [Fintype ν] (i : ι) (M : Matrix ν ν R) :
    slotMatrixAlgHom i M = slotMatrix i M :=
  rfl

theorem slotMatrix_commute_of_commute [Fintype ν] (i : ι) {A B : Matrix ν ν R}
    (h : Commute A B) : Commute (slotMatrix i A) (slotMatrix i B) :=
  h.map (slotMatrixRingHom i)

theorem slotMatrix_commute_of_ne [Fintype ν] {i j : ι} (h : i ≠ j) (A B : Matrix ν ν R) :
    Commute (slotMatrix i A) (slotMatrix j B) := by
  show slotMatrix i A * slotMatrix j B = slotMatrix j B * slotMatrix i A
  unfold slotMatrix
  simp only [← tensorMatrix_mul]
  apply congrArg tensorMatrix
  funext k
  by_cases hki : k = i
  · subst k
    simp [h]
  · by_cases hkj : k = j
    · subst k
      simp [h.symm]
    · simp [hki, hkj]

theorem slotMatrix_map [CommSemiring T] (f : R →+* T) (i : ι) (M : Matrix ν ν R) :
    (slotMatrix i M).map f = slotMatrix i (M.map f) := by
  unfold slotMatrix
  rw [tensorMatrix_map]
  apply congrArg tensorMatrix
  funext j
  by_cases hj : j = i <;> simp [hj, Matrix.map_one]

theorem reindex_slotMatrix [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (i : ι)
    (M : Matrix ν ν R) :
    Matrix.reindex (tensorSlotEquiv e ν) (tensorSlotEquiv e ν) (slotMatrix i M) =
      slotMatrix (e i) M := by
  unfold slotMatrix
  rw [reindex_tensorMatrix]
  apply congrArg tensorMatrix
  funext j
  simp only [Function.comp_apply, e.symm_apply_eq]

end Slot

section Product

variable [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [CommSemiring R]

/-- The product of operators in distinct slots is the tensor with those slot
entries and identity in all other slots. -/
theorem noncommProd_slotMatrix (A : ι → Matrix ν ν R) (s : Finset ι) :
    s.noncommProd (fun i ↦ slotMatrix i (A i))
        (fun i _ j _ h ↦ slotMatrix_commute_of_ne h (A i) (A j)) =
      tensorMatrix (fun i ↦ if i ∈ s then A i else 1) := by
  induction s using Finset.induction_on with
  | empty =>
    change (1 : Matrix (ι → ν) (ι → ν) R) = _
    simp
  | @insert i s hi ih =>
    erw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi, ih]
    rw [slotMatrix, ← tensorMatrix_mul]
    apply congrArg tensorMatrix
    funext j
    by_cases hj : j = i
    · subst j
      simp [hi]
    · simp [hj]

/-- The product of the individual slot operators is their tensor product. -/
theorem noncommProd_univ_slotMatrix (A : ι → Matrix ν ν R) :
    Finset.univ.noncommProd (fun i ↦ slotMatrix i (A i))
        (fun i _ j _ h ↦ slotMatrix_commute_of_ne h (A i) (A j)) = tensorMatrix A := by
  simpa only [Finset.mem_univ, ite_true] using noncommProd_slotMatrix A Finset.univ

end Product

end QtSelection.Geometry.DeterminantLaw
