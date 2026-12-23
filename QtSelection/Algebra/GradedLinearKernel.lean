module

public import QtSelection.Algebra.GradedLinearPart

/-!
# The kernel of a degree-preserving linear map

Every homogeneous component of an element in the kernel remains in the kernel.
The induced grading uses the actual kernel subtype and its inherited scalar action.
-/

public section

noncomputable section

open DirectSum

namespace QtSelection.Algebra

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]
  (ringGrade : ℕ → AddSubmonoid R) (sourceGrade : ℕ → AddSubmonoid M)
  (targetGrade : ℕ → AddSubmonoid N)
  (f : M →ₗ[R] N)

/-- The degree pieces of a linear kernel, with their native subtype carriers. -/
@[expose]
def gradedLinearKernelGrade (i : ℕ) : AddSubmonoid f.ker :=
  (sourceGrade i).comap f.ker.subtype.toAddMonoidHom

@[simp]
theorem mem_gradedLinearKernelGrade (i : ℕ) (x : f.ker) :
    x ∈ gradedLinearKernelGrade sourceGrade f i ↔ (x : M) ∈ sourceGrade i :=
  Iff.rfl

local notation "KGrade" => gradedLinearKernelGrade sourceGrade f

instance gradedLinearKernel_gradedSMul [SetLike.GradedSMul ringGrade sourceGrade] : SetLike.GradedSMul ringGrade KGrade where
  smul_mem {i j a x} ha hx := by
    change a • (x : M) ∈ sourceGrade (i + j)
    exact SetLike.GradedSMul.smul_mem ha (show (x : M) ∈ sourceGrade j from hx)

private def kernelPartInclusion (i : ℕ) : KGrade i →+ sourceGrade i where
  toFun x := ⟨(x : f.ker), x.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem kernelPartInclusion_injective (i : ℕ) :
    Function.Injective (kernelPartInclusion sourceGrade f i) := by
  intro x y h
  exact Subtype.ext (Subtype.ext (congrArg (fun t : sourceGrade i ↦ (t : M)) h))

/-- The decomposed kernel and the ambient decomposition recompose to the
same element in the ambient module. -/
private theorem kernelParts_recomposition :
    (DirectSum.coeAddMonoidHom sourceGrade).comp (DirectSum.map (kernelPartInclusion sourceGrade f)) =
      f.ker.subtype.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom KGrade) := by
  apply DirectSum.addHom_ext
  intro i x
  simp only [AddMonoidHom.comp_apply, DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
  rfl

variable [Decomposition sourceGrade] [Decomposition targetGrade]
  (hf : ∀ i x, x ∈ sourceGrade i → f x ∈ targetGrade i)

include hf in
/-- The kernel of a degree-preserving map is closed under homogeneous components. -/
theorem mem_ker_component_of_preserves_grade (x : f.ker) (i : ℕ) :
    (decompose sourceGrade (x : M) i : M) ∈ f.ker := by
  rw [LinearMap.mem_ker, map_component_of_preserves_grade sourceGrade targetGrade f hf,
    LinearMap.mem_ker.mp x.2, DirectSum.decompose_zero]
  rfl

/-- The kernel of a degree-preserving linear map has the direct sum decomposition
whose graded pieces are the inverse images of the ambient graded pieces. -/
@[instance_reducible]
def gradedLinearKernelDecomposition : Decomposition KGrade := by
  classical
  let partsMap := DirectSum.map (kernelPartInclusion sourceGrade f)
  have hPartsInj : Function.Injective partsMap :=
    (DirectSum.map_injective _).mpr (kernelPartInclusion_injective sourceGrade f)
  have hPartsApply (z : ⨁ i, KGrade i) (i : ℕ) :
      ((partsMap z i : sourceGrade i) : M) = ((z i : f.ker) : M) := rfl
  have hComm (z : ⨁ i, KGrade i) :
      DirectSum.coeAddMonoidHom sourceGrade (partsMap z) = (DirectSum.coeAddMonoidHom KGrade z : M) :=
    DFunLike.congr_fun (kernelParts_recomposition sourceGrade f) z
  let piece (x : f.ker) (i : ℕ) : KGrade i :=
    ⟨⟨decompose sourceGrade (x : M) i,
      mem_ker_component_of_preserves_grade sourceGrade targetGrade f hf x i⟩,
      (decompose sourceGrade (x : M) i).2⟩
  let split (x : f.ker) : ⨁ i, KGrade i :=
    DirectSum.mk (fun i ↦ KGrade i) (decompose sourceGrade (x : M)).support
      (fun i ↦ piece x i)
  have hSplit (x : f.ker) : partsMap (split x) = decompose sourceGrade (x : M) := by
    apply DFinsupp.ext
    intro i
    apply Subtype.ext
    rw [hPartsApply]
    by_cases hi : i ∈ (decompose sourceGrade (x : M)).support
    · simp only [split, DirectSum.mk_apply_of_mem hi]
      rfl
    · simp only [split, DirectSum.mk_apply_of_notMem hi, DFinsupp.notMem_support_iff.mp hi]
      rfl
  refine ⟨split, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    rw [← hComm, hSplit]
    exact (decompose sourceGrade).symm_apply_apply (x : M)
  · intro z
    apply hPartsInj
    rw [hSplit, ← hComm]
    exact (decompose sourceGrade).apply_symm_apply (partsMap z)

include hf in
/-- A surjective degree-preserving linear map is surjective on every degree. -/
theorem exists_homogeneous_preimage_of_surjective (hs : Function.Surjective f)
    {i : ℕ} {y : N} (hy : y ∈ targetGrade i) :
    ∃ x ∈ sourceGrade i, f x = y := by
  obtain ⟨x, hx⟩ := hs y
  refine ⟨decompose sourceGrade x i, (decompose sourceGrade x i).2, ?_⟩
  rw [map_component_of_preserves_grade sourceGrade targetGrade f hf, hx,
    DirectSum.decompose_of_mem_same targetGrade hy]

end QtSelection.Algebra
