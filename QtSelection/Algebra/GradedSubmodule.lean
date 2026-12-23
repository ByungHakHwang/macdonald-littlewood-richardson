module

public import Mathlib.Algebra.Module.GradedModule

/-!
# The grading of a homogeneous submodule
-/

public section

noncomputable section

open DirectSum

namespace QtSelection.Algebra

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  (moduleGrade : ℕ → AddSubmonoid M) (W : Submodule R M)

/-- The degree pieces of a submodule have the native subtype carriers. -/
@[expose]
def gradedSubmoduleGrade (i : ℕ) : AddSubmonoid W :=
  (moduleGrade i).comap W.subtype.toAddMonoidHom

@[simp]
theorem mem_gradedSubmoduleGrade (i : ℕ) (x : W) :
    x ∈ gradedSubmoduleGrade moduleGrade W i ↔ (x : M) ∈ moduleGrade i :=
  Iff.rfl

local notation "gradeW" => gradedSubmoduleGrade moduleGrade W

instance gradedSubmoduleGrade_gradedSMul (ringGrade : ℕ → AddSubmonoid R)
    [SetLike.GradedSMul ringGrade moduleGrade] : SetLike.GradedSMul ringGrade gradeW where
  smul_mem {i j r x} hr hx := by
    change r • (x : M) ∈ moduleGrade (i + j)
    exact SetLike.GradedSMul.smul_mem hr (show (x : M) ∈ moduleGrade j from hx)

private def gradedSubmodulePartInclusion (d : ℕ) : gradeW d →+ moduleGrade d where
  toFun x := ⟨(x : W), x.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem gradedSubmoduleParts_recomposition :
    (DirectSum.coeAddMonoidHom moduleGrade).comp
        (DirectSum.map (gradedSubmodulePartInclusion moduleGrade W)) =
      W.subtype.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom gradeW) := by
  apply DirectSum.addHom_ext
  intro i x
  simp only [AddMonoidHom.comp_apply, DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
  rfl

/-- The direct sum decomposition of a submodule closed under homogeneous components. -/
@[instance_reducible]
def gradedSubmoduleDecomposition [Decomposition moduleGrade]
    (hW : SetLike.IsHomogeneous moduleGrade W) : Decomposition gradeW := by
  classical
  let partsMap := DirectSum.map (gradedSubmodulePartInclusion moduleGrade W)
  have hPartsInj : Function.Injective partsMap := (DirectSum.map_injective _).mpr fun i x y h ↦
    Subtype.ext (Subtype.ext (congrArg (fun t : moduleGrade i ↦ (t : M)) h))
  have hPartsApply (z : ⨁ i, gradeW i) (i : ℕ) :
      ((partsMap z i : moduleGrade i) : M) = ((z i : W) : M) := rfl
  have hComm (z : ⨁ i, gradeW i) :
      DirectSum.coeAddMonoidHom moduleGrade (partsMap z) = (DirectSum.coeAddMonoidHom gradeW z : M) :=
    DFunLike.congr_fun (gradedSubmoduleParts_recomposition moduleGrade W) z
  let piece (x : W) (i : ℕ) : gradeW i :=
    ⟨⟨decompose moduleGrade (x : M) i, hW i x.property⟩, (decompose moduleGrade (x : M) i).2⟩
  let split (x : W) : ⨁ i, gradeW i :=
    DirectSum.mk (fun i ↦ gradeW i) (decompose moduleGrade (x : M)).support (fun i ↦ piece x i)
  have hSplit (x : W) : partsMap (split x) = decompose moduleGrade (x : M) := by
    apply DFinsupp.ext
    intro i
    apply Subtype.ext
    rw [hPartsApply]
    by_cases hi : i ∈ (decompose moduleGrade (x : M)).support
    · simp only [split, DirectSum.mk_apply_of_mem hi]
      rfl
    · simp only [split, DirectSum.mk_apply_of_notMem hi, DFinsupp.notMem_support_iff.mp hi]
      rfl
  refine ⟨split, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    rw [← hComm, hSplit]
    exact (decompose moduleGrade).symm_apply_apply (x : M)
  · intro z
    apply hPartsInj
    rw [hSplit, ← hComm]
    exact (decompose moduleGrade).apply_symm_apply (partsMap z)

end QtSelection.Algebra
