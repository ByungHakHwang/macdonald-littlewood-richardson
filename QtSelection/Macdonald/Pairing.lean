module

public import PartitionDivision.Macdonald.Basic
public import PartitionDivision.Macdonald.SelfAdjoint

/-!
# Orthogonality for finite Macdonald polynomials

The pairing is transported from the (g)-monomial pairing on the homogeneous
symmetric submodule. Self-adjointness of the first operator and distinct
eigenvalues imply orthogonality of its Macdonald eigenbasis.
-/

@[expose] public section

noncomputable section

namespace QtSelection.Macdonald

open MvPolynomial

local notation "𝕂" => FractionRing (MvPolynomial (Fin 2) ℚ)

/-- The two upstream types for symmetric homogeneous polynomials have the same elements. -/
def finiteHomogeneousEquiv (N n : ℕ) :
    MvPolynomial.symmetricHomogeneousSubmodule 𝕂 (Fin N) n ≃ₗ[𝕂]
      TauCeti.symmetricHomogeneousSubmodule (Fin N) 𝕂 n where
  toFun x := ⟨x.1, TauCeti.mem_symmetricHomogeneousSubmodule.mpr
    (MvPolynomial.mem_symmetricHomogeneousSubmodule.mp x.2)⟩
  invFun x := ⟨x.1, MvPolynomial.mem_symmetricHomogeneousSubmodule.mpr
    (TauCeti.mem_symmetricHomogeneousSubmodule.mp x.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- The Macdonald pairing in (N) variables and homogeneous degree (n), on
the type carrying the eigenbasis. -/
def finitePairing (N n : ℕ) :
    LinearMap.BilinForm 𝕂 (MvPolynomial.symmetricHomogeneousSubmodule 𝕂 (Fin N) n) :=
  LinearMap.BilinForm.congr (finiteHomogeneousEquiv N n).symm
    (macdonaldPairing (isUnit_det_macdonaldGFamily_fractionRing (σ := Fin N) (n := n)))

/-- The finite pairing is the Macdonald pairing of the transported vectors. -/
theorem finitePairing_apply (N n : ℕ)
    (x y : MvPolynomial.symmetricHomogeneousSubmodule 𝕂 (Fin N) n) :
    finitePairing N n x y =
      macdonaldPairing (isUnit_det_macdonaldGFamily_fractionRing (σ := Fin N) (n := n))
        (finiteHomogeneousEquiv N n x) (finiteHomogeneousEquiv N n y) :=
  LinearMap.BilinForm.congr_apply _ _ _ _

private theorem macdonaldOpHom_macdonaldPBasis (N n : ℕ)
    (mu : {mu : Nat.PartitionVector N // partitionVectorDegree mu = n}) :
    macdonaldOpHom macdonaldParamQ macdonaldParamT 1 n
        (finiteHomogeneousEquiv N n (macdonaldPBasis N n mu)) =
      macdonaldEigenvalue macdonaldParamQ macdonaldParamT mu.1 •
        finiteHomogeneousEquiv N n (macdonaldPBasis N n mu) := by
  let p := finiteHomogeneousEquiv N n (macdonaldPBasis N n mu)
  have hs := (TauCeti.mem_symmetricHomogeneousSubmodule.mp p.2).1
  have hp : (⟨↑p, hs⟩ : symmetricSubalgebra (Fin N) 𝕂) =
      ⟨macdonaldP mu.1, macdonaldP_isSymmetric mu.1⟩ :=
    Subtype.ext (coe_macdonaldPBasis N n mu)
  apply Subtype.ext
  change ↑(macdonaldOpHom macdonaldParamQ macdonaldParamT 1 n p) =
    (↑(macdonaldEigenvalue macdonaldParamQ macdonaldParamT mu.1 • p) : MvPolynomial (Fin N) 𝕂)
  rw [coe_macdonaldOpHom _ _ _ _ _ hs, hp, macdonaldOp_macdonaldP,
    Submodule.coe_smul, Subalgebra.coe_smul]
  exact congrArg (fun f : MvPolynomial (Fin N) 𝕂 ↦
    macdonaldEigenvalue macdonaldParamQ macdonaldParamT mu.1 • f)
    (coe_macdonaldPBasis N n mu).symm

/-- Distinct elements of the finite Macdonald basis are orthogonal. -/
theorem finitePairing_macdonaldPBasis_eq_zero_of_ne (N n : ℕ)
    {mu nu : {mu : Nat.PartitionVector N // partitionVectorDegree mu = n}} (hne : mu ≠ nu) :
    finitePairing N n (macdonaldPBasis N n mu) (macdonaldPBasis N n nu) = 0 := by
  let x := finiteHomogeneousEquiv N n (macdonaldPBasis N n mu)
  let y := finiteHomogeneousEquiv N n (macdonaldPBasis N n nu)
  let d (mu : Nat.PartitionVector N) := macdonaldEigenvalue macdonaldParamQ macdonaldParamT mu
  have hd : d mu.1 ≠ d nu.1 := fun heq ↦ hne (Subtype.ext (Subtype.ext
    (macdonaldEigenvalue_injective macdonaldParamQ macdonaldParamT
      (IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) 𝕂)
      injective_toAlgHom_macdonaldField (IsScalarTower.toAlgHom_apply _ _ _ _)
      (IsScalarTower.toAlgHom_apply _ _ _ _) heq)))
  let B := macdonaldPairing (isUnit_det_macdonaldGFamily_fractionRing (σ := Fin N) (n := n))
  rw [finitePairing_apply]
  change B x y = 0
  have hadj := (isSelfAdjoint_macdonaldOpHom_fractionRing N 1 n) x y
  change B (macdonaldOpHom macdonaldParamQ macdonaldParamT 1 n x) y =
    B x (macdonaldOpHom macdonaldParamQ macdonaldParamT 1 n y) at hadj
  rw [macdonaldOpHom_macdonaldPBasis, macdonaldOpHom_macdonaldPBasis] at hadj
  change B (d mu.1 • x) y = B x (d nu.1 • y) at hadj
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hadj
  exact (mul_eq_zero.mp (by rw [sub_mul, hadj, sub_self] :
    (d mu.1 - d nu.1) * B x y = 0)).resolve_left (sub_ne_zero.mpr hd)

/-- Nondegeneracy and orthogonality force each finite squared norm to be nonzero. -/
theorem finitePairing_macdonaldPBasis_self_ne_zero (N n : ℕ)
    (mu : {mu : Nat.PartitionVector N // partitionVectorDegree mu = n}) :
    finitePairing N n (macdonaldPBasis N n mu) (macdonaldPBasis N n mu) ≠ 0 := by
  classical
  intro hz
  have hvanish : finitePairing N n (macdonaldPBasis N n mu) = 0 := by
    apply (macdonaldPBasis N n).ext
    intro nu
    rw [LinearMap.zero_apply]
    by_cases h : mu = nu
    · subst nu
      exact hz
    · exact finitePairing_macdonaldPBasis_eq_zero_of_ne N n h
  have hnondeg : (finitePairing N n).Nondegenerate :=
    (nondegenerate_macdonaldPairing _).congr (finiteHomogeneousEquiv N n).symm
  apply (macdonaldPBasis N n).ne_zero mu
  apply hnondeg.1
  intro y
  simpa only [LinearMap.zero_apply] using congrArg (fun F : _ →ₗ[𝕂] 𝕂 ↦ F y) hvanish

/-- Pairing with a Macdonald basis component reads that coordinate, scaled by its norm. -/
theorem finitePairing_eq_coordinate_mul_norm (N n : ℕ)
    (x : MvPolynomial.symmetricHomogeneousSubmodule 𝕂 (Fin N) n)
    (mu : {mu : Nat.PartitionVector N // partitionVectorDegree mu = n}) :
    finitePairing N n x (macdonaldPBasis N n mu) =
      (macdonaldPBasis N n).repr x mu *
        finitePairing N n (macdonaldPBasis N n mu) (macdonaldPBasis N n mu) := by
  classical
  let := Fintype.ofFinite {mu : Nat.PartitionVector N // partitionVectorDegree mu = n}
  conv_lhs => rw [← (macdonaldPBasis N n).sum_repr x]
  simp only [LinearMap.map_sum₂, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single mu]
  · intro nu _ hne
    rw [finitePairing_macdonaldPBasis_eq_zero_of_ne N n hne, mul_zero]
  · simp

end QtSelection.Macdonald
