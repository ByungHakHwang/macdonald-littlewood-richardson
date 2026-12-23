import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Signed products of alternating forms
-/

noncomputable section

namespace QtSelection.Geometry

variable {K V W U : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]

/-- The sum of the two input pairings minus the output pairing. -/
def signedTriplePairing (A : LinearMap.BilinForm K V) (B : LinearMap.BilinForm K W)
    (C : LinearMap.BilinForm K U) : LinearMap.BilinForm K ((V × W) × U) :=
  let l := (LinearMap.fst K V W).comp (LinearMap.fst K (V × W) U)
  let r := (LinearMap.snd K V W).comp (LinearMap.fst K (V × W) U)
  let o := LinearMap.snd K (V × W) U
  A.compl₁₂ l l + B.compl₁₂ r r - C.compl₁₂ o o

@[simp] theorem signedTriplePairing_apply (A : LinearMap.BilinForm K V)
    (B : LinearMap.BilinForm K W) (C : LinearMap.BilinForm K U) (x y : (V × W) × U) :
    signedTriplePairing A B C x y = A x.1.1 y.1.1 + B x.1.2 y.1.2 - C x.2 y.2 :=
  rfl

theorem signedTriplePairing_isAlt {A : LinearMap.BilinForm K V} {B : LinearMap.BilinForm K W}
    {C : LinearMap.BilinForm K U} (hA : A.IsAlt) (hB : B.IsAlt) (hC : C.IsAlt) :
    (signedTriplePairing A B C).IsAlt := by
  intro x
  simp [hA x.1.1, hB x.1.2, hC x.2]

theorem signedTriplePairing_nondegenerate {A : LinearMap.BilinForm K V} {B : LinearMap.BilinForm K W}
    {C : LinearMap.BilinForm K U} (hA : A.IsAlt) (hB : B.IsAlt) (hC : C.IsAlt)
    (hA' : A.Nondegenerate) (hB' : B.Nondegenerate) (hC' : C.Nondegenerate) :
    (signedTriplePairing A B C).Nondegenerate := by
  apply (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (signedTriplePairing_isAlt hA hB hC).isRefl).mpr
  intro x hx
  have hL : x.1.1 = 0 := hA'.1 _ fun y ↦ by simpa using hx ((y, 0), 0)
  have hR : x.1.2 = 0 := hB'.1 _ fun y ↦ by simpa using hx ((0, y), 0)
  have hO : x.2 = 0 := hC'.1 _ fun y ↦ by simpa using hx ((0, 0), y)
  exact Prod.ext (Prod.ext hL hR) hO

/-- A half-dimensional isotropic subspace for a nondegenerate form equals
its orthogonal complement. -/
theorem eq_orthogonal_of_le_of_finrank_half [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) (L : Submodule K V)
    (hL : L ≤ B.orthogonal L)
    (hDim : 2 * Module.finrank K L = Module.finrank K V) :
    L = B.orthogonal L := by
  apply Submodule.eq_of_le_of_finrank_eq hL
  have hadd := B.finrank_orthogonal hB L
  omega

end QtSelection.Geometry
