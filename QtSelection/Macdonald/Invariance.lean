module

public import PartitionDivision.Macdonald.DiagonalRegularity
public import QtSelection.Macdonald.Pairing
public import QtSelection.Macdonald.ParameterInversion
public import QtSelection.Macdonald.OrthogonalTriangular

/-!
# Invariance of the finite Macdonald basis under parameter inversion

Inverting the parameters scales the finite Macdonald pairing in each
degree and preserves monicity and triangularity. These properties
characterize the finite basis.
-/

@[expose] public section

noncomputable section

namespace QtSelection.Macdonald

open MvPolynomial

local notation "𝕂" => FractionRing (MvPolynomial (Fin 2) ℚ)

private theorem map_mem_span_msymmVec {N : ℕ} (σ : 𝕂 →+* 𝕂)
    {S : Set (Nat.PartitionVector N)} {p : MvPolynomial (Fin N) 𝕂}
    (hp : p ∈ Submodule.span 𝕂 (msymmVec 𝕂 '' S)) :
    map σ p ∈ Submodule.span 𝕂 (msymmVec 𝕂 '' S) := by
  refine Submodule.span_induction (p := fun f _ ↦ map σ f ∈ Submodule.span 𝕂 (msymmVec 𝕂 '' S))
    ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨i, hi, rfl⟩
    rw [PartitionDivision.Macdonald.map_msymmVec]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  · simp
  · intro a b _ _ ha hb
    simpa only [map_add] using Submodule.add_mem _ ha hb
  · intro c f _ hf
    rw [PartitionDivision.Macdonald.map_smul_eq_smul_map]
    exact Submodule.smul_mem _ (σ c) hf

private abbrev PartitionIndex (N n : ℕ) :=
  {mu : Nat.PartitionVector N // partitionVectorDegree mu = n}

@[instance_reducible]
private def partitionIndexLinearOrder (N n : ℕ) : LinearOrder (PartitionIndex N n) :=
  LinearOrder.lift' (fun i : PartitionIndex N n ↦ toLex (partitionVectorFinsupp i.1))
    (toLex.injective.comp (PartitionDivision.Macdonald.partitionVectorFinsupp_injective.comp
      Subtype.val_injective))

attribute [local instance] partitionIndexLinearOrder

private theorem partitionIndexWellFounded (N n : ℕ) : WellFoundedLT (PartitionIndex N n) := by
  change WellFounded (InvImage (· < ·)
    (fun i : PartitionIndex N n ↦ toLex (partitionVectorFinsupp i.1)))
  exact InvImage.wf _ wellFounded_lt

attribute [local instance] partitionIndexWellFounded

private def mappedBasisVector (N n : ℕ) (σ : 𝕂 →+* 𝕂) (i : PartitionIndex N n) :
    MvPolynomial.symmetricHomogeneousSubmodule 𝕂 (Fin N) n :=
  (finiteHomogeneousEquiv N n).symm
    (mapFiniteCoefficients N n σ (finiteHomogeneousEquiv N n (macdonaldPBasis N n i)))

@[simp]
private theorem coe_mappedBasisVector (N n : ℕ) (σ : 𝕂 →+* 𝕂) (i : PartitionIndex N n) :
    (↑(mappedBasisVector N n σ i) : MvPolynomial (Fin N) 𝕂) = map σ (macdonaldP i.1) := by
  change map σ (↑(macdonaldPBasis N n i) : MvPolynomial (Fin N) 𝕂) = _
  rw [coe_macdonaldPBasis]

private theorem macdonaldPBasis_triangular (N n : ℕ) (i : PartitionIndex N n) :
    macdonaldPBasis N n i - msymmVecBasis 𝕂 N n i ∈
      Submodule.span 𝕂 (msymmVecBasis 𝕂 N n '' Set.Iio i) := by
  rw [mem_span_msymmVecBasis_image_iff]
  change (↑(macdonaldPBasis N n i - msymmVecBasis 𝕂 N n i) : MvPolynomial (Fin N) 𝕂) ∈
    Submodule.span 𝕂 ((fun j : PartitionIndex N n ↦ msymmVec 𝕂 j.1) ''
      {j | toLex (partitionVectorFinsupp j.1) < toLex (partitionVectorFinsupp i.1)})
  rw [Submodule.coe_sub, coe_macdonaldPBasis, coe_msymmVecBasis, image_msymmVec_lexLower]
  simpa only [i.2] using macdonaldP_sub_msymmVec_mem_span i.1

private theorem mappedBasisVector_triangular (N n : ℕ) (σ : 𝕂 →+* 𝕂) (i : PartitionIndex N n) :
    mappedBasisVector N n σ i - msymmVecBasis 𝕂 N n i ∈
      Submodule.span 𝕂 (msymmVecBasis 𝕂 N n '' Set.Iio i) := by
  rw [mem_span_msymmVecBasis_image_iff]
  change (↑(mappedBasisVector N n σ i - msymmVecBasis 𝕂 N n i) : MvPolynomial (Fin N) 𝕂) ∈
    Submodule.span 𝕂 ((fun j : PartitionIndex N n ↦ msymmVec 𝕂 j.1) ''
      {j | toLex (partitionVectorFinsupp j.1) < toLex (partitionVectorFinsupp i.1)})
  rw [Submodule.coe_sub, coe_mappedBasisVector, coe_msymmVecBasis, image_msymmVec_lexLower]
  have h := map_mem_span_msymmVec σ (macdonaldP_sub_msymmVec_mem_span i.1)
  simpa only [map_sub, PartitionDivision.Macdonald.map_msymmVec, i.2] using h

private theorem mappedBasisVector_orthogonal (N n : ℕ) (σ : 𝕂 →+* 𝕂)
    (hq : σ macdonaldParamQ = macdonaldParamQ⁻¹)
    (ht : σ macdonaldParamT = macdonaldParamT⁻¹)
    (i j : PartitionIndex N n) (hij : i ≠ j) :
    finitePairing N n (mappedBasisVector N n σ i) (mappedBasisVector N n σ j) = 0 := by
  simp only [finitePairing_apply, mappedBasisVector, LinearEquiv.apply_symm_apply]
  rw [macdonaldPairing_mapFiniteCoefficients_inv N n σ hq ht]
  rw [← finitePairing_apply, finitePairing_macdonaldPBasis_eq_zero_of_ne N n hij, map_zero, mul_zero]

set_option maxHeartbeats 350000 in
/-- The finite Macdonald polynomial is invariant under simultaneous inversion of the parameters. -/
theorem map_macdonaldP_of_params_inv {N : ℕ} (σ : 𝕂 →+* 𝕂)
    (hq : σ macdonaldParamQ = macdonaldParamQ⁻¹)
    (ht : σ macdonaldParamT = macdonaldParamT⁻¹)
    (lam : Nat.PartitionVector N) :
    map σ (macdonaldP lam) = macdonaldP lam := by
  let n := partitionVectorDegree lam
  let i : PartitionIndex N n := ⟨lam, rfl⟩
  have h : macdonaldPBasis N n i = mappedBasisVector N n σ i := by
    refine eq_of_triangular_of_orthogonal (ι := PartitionIndex N n) (K := 𝕂)
      (V := MvPolynomial.symmetricHomogeneousSubmodule 𝕂 (Fin N) n) (finitePairing N n) (msymmVecBasis 𝕂 N n)
      (macdonaldPBasis N n) (mappedBasisVector N n σ) ?_ ?_ ?_ ?_ ?_ i
    · exact macdonaldPBasis_triangular N n
    · exact mappedBasisVector_triangular N n σ
    · exact fun _ _ hij ↦ finitePairing_macdonaldPBasis_eq_zero_of_ne N n hij
    · exact mappedBasisVector_orthogonal N n σ hq ht
    · exact finitePairing_macdonaldPBasis_self_ne_zero N n
  calc
    map σ (macdonaldP lam) = (mappedBasisVector N n σ i).1 :=
      (coe_mappedBasisVector N n σ i).symm
    _ = (macdonaldPBasis N n i).1 := congrArg Subtype.val h.symm
    _ = macdonaldP lam := coe_macdonaldPBasis N n i

end QtSelection.Macdonald
