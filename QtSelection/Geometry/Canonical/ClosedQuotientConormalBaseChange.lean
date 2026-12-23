import QtSelection.Geometry.Canonical.AffineClosedImmersionCotangentAdjunction
import QtSelection.Geometry.Canonical.SchemeModuleStalkRegularExt

/-!
# Change of the conormal sequence of a closed quotient
-/

noncomputable section

open KaehlerDifferential Module RingTheory.Sequence
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

variable {R S B D : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing D]
  [Algebra R S] [Algebra R B] [Algebra S D] [Algebra B D] [Algebra R D]
  [IsScalarTower R B D] [IsScalarTower R S D]

section Tensor

variable {M N : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]

/-- The coefficient map from the tensor over the ambient algebra before
restriction to the tensor over the restricted ambient algebra. -/
def closedQuotientTensorCoefficient (l : M →ₗ[R] N) :
    B ⊗[R] M →ₗ[B] D ⊗[S] N := by
  let _ : SMulCommClass R B D := ⟨fun r b d ↦ by simp only [Algebra.smul_def, mul_left_comm]⟩
  let _ : SMulCommClass S B D := ⟨fun s b d ↦ by simp only [Algebra.smul_def, mul_left_comm]⟩
  exact (TensorProduct.mapOfCompatibleSMul S R B D N).comp
    (TensorProduct.AlgebraTensorModule.map (Algebra.linearMap B D) l)

@[simp]
theorem closedQuotientTensorCoefficient_tmul (l : M →ₗ[R] N) (b : B) (x : M) :
    closedQuotientTensorCoefficient (D := D) l (b ⊗ₜ[R] x) = algebraMap B D b ⊗ₜ[S] l x := rfl

end Tensor

local notation "I" => RingHom.ker (algebraMap R B)
local notation "J" => RingHom.ker (algebraMap S D)

/-- The actual equation class maps to the equation class after changing
the ambient ring in a commuting square of quotient maps. -/
def closedQuotientKernelCoefficient : I →ₗ[R] J :=
  { toFun := fun a ↦ ⟨algebraMap R S (a : R), by
      apply RingHom.mem_ker.mpr
      rw [← IsScalarTower.algebraMap_apply R S D, IsScalarTower.algebraMap_apply R B D,
        RingHom.mem_ker.mp a.property, map_zero]⟩
    map_add' := fun a b ↦ Subtype.ext (map_add (algebraMap R S) (a : R) (b : R))
    map_smul' := fun r a ↦ Subtype.ext (by
      change algebraMap R S (r * (a : R)) = r • algebraMap R S (a : R)
      exact (map_mul (algebraMap R S) r (a : R)).trans (Algebra.smul_def _ _).symm) }

section Coordinate

variable {q : ℕ} (a : Fin q → R)
  (rR : IsWeaklyRegular R (List.ofFn a)) (rS : IsWeaklyRegular S (List.ofFn (algebraMap R S ∘ a)))

local instance closedQuotientKernelCoefficientTower : IsScalarTower R S J :=
  ⟨fun r s x ↦ Subtype.ext (smul_assoc r s (x : S))⟩

/-- The induced conormal map on the quotient tensor product. -/
def closedQuotientConormalCoefficient : B ⊗[R] I →ₗ[B] D ⊗[S] J :=
  closedQuotientTensorCoefficient (closedQuotientKernelCoefficient (R := R) (S := S) (B := B) (D := D))

theorem closedQuotientConormalCoefficient_tmul (b : B) (x : I) :
    closedQuotientConormalCoefficient (S := S) (D := D) (b ⊗ₜ[R] x) =
      algebraMap B D b ⊗ₜ[S] closedQuotientKernelCoefficient (S := S) (D := D) x := rfl

/-- For corresponding regular equations, the conormal map carries one
ordered conormal basis to the other. -/
theorem closedQuotientConormalCoefficient_basis
    (hR : Ideal.ofList (List.ofFn a) = I)
    (hS : Ideal.ofList (List.ofFn (algebraMap R S ∘ a)) = J) (i : Fin q) :
    closedQuotientConormalCoefficient (S := S) (D := D)
        (regularQuotientConormalBasis (S := B) a hR rR i) =
      regularQuotientConormalBasis (S := D) (algebraMap R S ∘ a) hS rS i := by
  have hi : a i ∈ I := hR ▸ Ideal.subset_span (List.mem_ofFn.mpr ⟨i, rfl⟩)
  let z := closedQuotientKernelCoefficient (S := S) (D := D) (⟨a i, hi⟩ : I)
  have hz : (algebraMap R S ∘ a) i ∈ J := z.property
  calc
    _ = closedQuotientConormalCoefficient (S := S) (D := D) ((1 : B) ⊗ₜ[R] (⟨a i, hi⟩ : I)) :=
      congrArg _ (regularQuotientConormalBasis_apply a hR rR i hi)
    _ = (1 : D) ⊗ₜ[S] (⟨(algebraMap R S ∘ a) i, hz⟩ : J) := by
      rw [closedQuotientConormalCoefficient_tmul, map_one]
      rfl
    _ = _ := (regularQuotientConormalBasis_apply _ hS rS i hz).symm

include rR rS in
/-- The image conormal basis exhibits the conormal module as a base change. -/
theorem closedQuotientConormalCoefficient_isBaseChange
    (hR : Ideal.ofList (List.ofFn a) = I)
    (hS : Ideal.ofList (List.ofFn (algebraMap R S ∘ a)) = J) :
    IsBaseChange D (closedQuotientConormalCoefficient (R := R) (S := S) (B := B) (D := D)) := by
  let b := regularQuotientConormalBasis (S := B) a hR rR
  let c := regularQuotientConormalBasis (S := D) (algebraMap R S ∘ a) hS rS
  let g := closedQuotientConormalCoefficient (R := R) (S := S) (B := B) (D := D)
  let e := (b.baseChange D).repr.trans c.repr.symm
  have h : e.toLinearMap.restrictScalars B ∘ₗ TensorProduct.mk B D (B ⊗[R] I) 1 = g := by
    apply b.ext
    intro i
    change e ((1 : D) ⊗ₜ[B] b i) = g (b i)
    have hi : g (b i) = c i := closedQuotientConormalCoefficient_basis a rR rS hR hS i
    have ee : e ((b.baseChange D) i) = c i := by
      change c.repr.symm ((b.baseChange D).repr ((b.baseChange D) i)) = c i
      rw [Basis.repr_self, Basis.repr_symm_single]
      exact one_smul _ _
    exact ((congrArg e (Basis.baseChange_apply D b i)).symm.trans ee).trans hi.symm
  apply IsBaseChange.of_equiv e
  intro x
  exact LinearMap.congr_fun h x

end Coordinate

end QtSelection.Geometry.Canonical
