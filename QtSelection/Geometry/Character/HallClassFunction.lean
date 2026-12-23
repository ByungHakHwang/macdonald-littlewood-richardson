import QtSelection.Geometry.Character.SchurHall
import QtSelection.Geometry.Character.FrobeniusPairing

/-!
# The Hall form and the class pairing of permutations

Power-sum coordinates give class functions by multiplying each coordinate
by its cycle centralizer factor. The uniform character pairing is then
exactly the Hall form on the corresponding symmetric polynomials.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open QtSelection.Macdonald QtSelection.Jack MvPolynomial
open scoped Nat

variable (K α : Type*) [Field K] [CharZero K] [Fintype α] [DecidableEq α]

local notation "d" => Fintype.card α
local notation "G" => Equiv.Perm α
variable {N : ℕ}

local notation "V" => TauCeti.symmetricHomogeneousSubmodule (Fin N) K (Fintype.card α)

/-- A homogeneous symmetric vector as a permutation class function. -/
def hallClassFunction (h : Fintype.card α ≤ N) : V →ₗ[K] (G → K) :=
  LinearMap.pi fun (σ : G) ↦ (partitionZ σ.partition : K) •
    (parameterFreePowerBasis N d h K).coord σ.partition

theorem hallClassFunction_apply (h : Fintype.card α ≤ N) (x : V) (σ : G) :
    hallClassFunction K α h x σ =
      (partitionZ σ.partition : K) * (parameterFreePowerBasis N d h K).equivFun x σ.partition :=
  rfl

theorem hallClassFunction_injective (h : Fintype.card α ≤ N) :
    Function.Injective (hallClassFunction K α h) := by
  intro x y hxy
  apply (parameterFreePowerBasis N d h K).equivFun.injective
  funext p
  obtain ⟨σ, rfl⟩ := partition_surjective (α := α) p
  have hσ := congrFun hxy σ
  simp only [hallClassFunction_apply] at hσ
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (partitionZ_pos σ.partition).ne') hσ

/-- The class function carried by a Schur basis vector. -/
def hallSchurClassFunction (h : Fintype.card α ≤ N) (p : (d).Partition) : G → K :=
  hallClassFunction K α h (hallSchurVector K h p)

private theorem partition_inv (σ : G) : (σ⁻¹).partition = σ.partition :=
  Equiv.Perm.partition_eq_of_isConj.mp
    (Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv σ))

theorem hallClassFunction_pairing (h : Fintype.card α ≤ N) (x y : V) :
    (Nat.card G : K)⁻¹ * ∑ σ : G, hallClassFunction K α h x σ *
      hallClassFunction K α h y σ⁻¹ =
    ∑ p : (d).Partition, (partitionZ p : K) *
      (parameterFreePowerBasis N d h K).equivFun x p *
      (parameterFreePowerBasis N d h K).equivFun y p := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  simp_rw [hallClassFunction_apply, partition_inv α]
  let b := (parameterFreePowerBasis N d h K).equivFun
  change (((d)! : K)⁻¹) • (∑ σ : G, ((partitionZ σ.partition : K) * b x σ.partition) *
    ((partitionZ σ.partition : K) * b y σ.partition)) = _
  rw [average_by_partition (fun p ↦ ((partitionZ p : K) * b x p) * ((partitionZ p : K) * b y p))]
  apply Finset.sum_congr rfl
  intro p _
  have hp : (partitionZ p : K) ≠ 0 := Nat.cast_ne_zero.mpr (partitionZ_pos p).ne'
  change (partitionZ p : K)⁻¹ * (((partitionZ p : K) * b x p) * ((partitionZ p : K) * b y p)) =
    (partitionZ p : K) * b x p * b y p
  field_simp

theorem hallSchurClassFunction_pairing (h : Fintype.card α ≤ N) (p q : (d).Partition) :
    (Nat.card G : K)⁻¹ * ∑ σ : G, hallSchurClassFunction K α h p σ *
      hallSchurClassFunction K α h q σ⁻¹ = if p = q then 1 else 0 := by
  classical
  unfold hallSchurClassFunction
  rw [hallClassFunction_pairing]
  exact hallSchurPowerCoordinates_orthonormal K h p q

/-- A permutation representation's Frobenius vector in the stable alphabet. -/
def hallFrobeniusVector (h : Fintype.card α ≤ N) {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : Representation K G W) : V :=
  (parameterFreePowerBasis N d h K).equivFun.symm (frobeniusCoefficients (partitionTrace ρ))

theorem hallClassFunction_hallFrobeniusVector (h : Fintype.card α ≤ N) {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : Representation K G W) :
    hallClassFunction K α h (hallFrobeniusVector K α h ρ) = ρ.character := by
  funext σ
  rw [hallClassFunction_apply, hallFrobeniusVector, LinearEquiv.apply_symm_apply,
    frobeniusCoefficients, partitionTrace_partition, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (partitionZ_pos σ.partition).ne'), one_mul]

/-- The Schur basis with the degree-only partition index. -/
def hallSchurBasis (h : Fintype.card α ≤ N) : Module.Basis (d).Partition K (V) :=
  (TauCeti.schurPolyBasis (Fin N) K d).reindex (unrestrictedPartitions N d h)

omit [CharZero K] [DecidableEq α] in
@[simp]
theorem hallSchurBasis_apply (h : Fintype.card α ≤ N) (p : (d).Partition) :
    hallSchurBasis K α h p = hallSchurVector K h p := by
  rw [hallSchurBasis, Module.Basis.reindex_apply, hallSchurVector]

theorem hallClassFunction_pairing_schur (h : Fintype.card α ≤ N) (x : V) (p : (d).Partition) :
    (Nat.card G : K)⁻¹ * ∑ σ : G, hallClassFunction K α h x σ *
      hallSchurClassFunction K α h p σ⁻¹ = (hallSchurBasis K α h).repr x p := by
  unfold hallSchurClassFunction
  rw [hallClassFunction_pairing]
  let b := (parameterFreePowerBasis N d h K).equivFun
  let z : (d).Partition → K := fun q ↦ (partitionZ q : K)
  let L : V →ₗ[K] K :=
    ((weightedPairing z).flip (b (hallSchurVector K h p))).comp b.toLinearMap
  have hL : L = (hallSchurBasis K α h).coord p := by
    apply (hallSchurBasis K α h).ext
    intro q
    rw [hallSchurBasis_apply]
    change ∑ τ : (d).Partition, (partitionZ τ : K) * hallSchurPowerCoordinates K h q τ *
      hallSchurPowerCoordinates K h p τ = (hallSchurBasis K α h).repr (hallSchurVector K h q) p
    rw [hallSchurPowerCoordinates_orthonormal, ← hallSchurBasis_apply K α h q,
      Module.Basis.repr_self_apply]
  exact DFunLike.congr_fun hL x

end QtSelection.Geometry.Character
