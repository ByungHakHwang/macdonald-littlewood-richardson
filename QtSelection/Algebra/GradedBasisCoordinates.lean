module

public import QtSelection.Algebra.GradedFreeCover
public import QtSelection.Algebra.GradedLinearPart

/-!
# Coordinates in a homogeneous basis
-/

public section

open DirectSum

namespace QtSelection.Algebra

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]
variable (ringGrade : ℕ → AddSubmonoid R) (moduleGrade : ℕ → AddSubmonoid M)
  [SetLike.GradedSMul ringGrade moduleGrade]
variable (shift : ι → ℕ) (b : Module.Basis ι R M) (hb : ∀ i, b i ∈ moduleGrade (shift i))

include hb in
/-- Reconstructing a module element from its homogeneous-basis coordinates
preserves degree when the coordinates carry the basis shifts. -/
theorem basisEquivFunSymm_mem_of_homogeneous {d : ℕ} {x : ι → R}
    (hx : x ∈ shiftedFreeGrade ringGrade shift d) : b.equivFun.symm x ∈ moduleGrade d := by
  have h := homogeneousFreeMap_mem ringGrade moduleGrade shift (fun i ↦ b i) hb hx
  rw [homogeneousFreeMap_apply, ← Module.Basis.equivFun_symm_apply] at h
  exact h

variable [Decomposition ringGrade] [Decomposition moduleGrade]

include hb in
/-- A homogeneous basis identifies each graded component with the
corresponding component of the shifted free module. -/
theorem basisEquivFun_mem_of_homogeneous {d : ℕ} {x : M} (hx : x ∈ moduleGrade d) :
    b.equivFun x ∈ shiftedFreeGrade ringGrade shift d := by
  let e := b.equivFun
  have he : ∀ j y, y ∈ shiftedFreeGrade ringGrade shift j → e.symm y ∈ moduleGrade j :=
    fun _ _ hy ↦ basisEquivFunSymm_mem_of_homogeneous ringGrade moduleGrade shift b hb hy
  have heComp := map_component_of_preserves_grade (shiftedFreeGrade ringGrade shift) moduleGrade
    e.symm.toLinearMap he d (e x)
  let c := decompose (shiftedFreeGrade ringGrade shift) (e x) d
  change e.symm (c : ι → R) = (decompose moduleGrade (e.symm (e x)) d : M) at heComp
  rw [LinearEquiv.symm_apply_apply, DirectSum.decompose_of_mem_same moduleGrade hx] at heComp
  have hc : (c : ι → R) = e x := e.symm.injective (heComp.trans (e.symm_apply_apply x).symm)
  exact hc ▸ c.property

end QtSelection.Algebra
