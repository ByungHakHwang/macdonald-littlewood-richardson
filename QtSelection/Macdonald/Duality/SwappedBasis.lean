import QtSelection.Macdonald.Duality.Swap
import QtSelection.Macdonald.Dominance
import QtSelection.Macdonald.Pairing
import QtSelection.Macdonald.KernelJet.Pairing
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import PartitionDivision.Macdonald.DiagonalRegularity

/-!
# The Macdonald basis with exchanged parameters

Applying the parameter-exchange automorphism to the coefficients takes the
generic Macdonald basis to a monic dominance-triangular orthogonal basis for
the exchanged Macdonald pairing.
-/

noncomputable section

namespace QtSelection.Macdonald

open MvPolynomial

/-- The generating family remains a basis after exchanging the parameters. -/
theorem isUnit_det_macdonaldGFamily_swapped (N d : ℕ) :
    IsUnit ((TauCeti.msymmBasis (Fin N) QTField d).det
      (macdonaldGFamily (Fin N) tParameter qParameter d)) := by
  let f := swapQTParameters.toRingHom
  have h : IsUnit (f ((TauCeti.msymmBasis (Fin N) QTField d).det
      (macdonaldGFamily (Fin N) qParameter tParameter d))) :=
    (isUnit_det_macdonaldGFamily_fractionRing (σ := Fin N) (n := d)).map f
  have hq : f qParameter = tParameter := swapQTParameters_q
  have ht : f tParameter = qParameter := swapQTParameters_t
  rw [map_det_macdonaldGFamily f
    (fun r ↦ isUnit_iff_ne_zero.mpr (one_sub_qParameter_pow_ne_zero r)) tParameter, hq, ht] at h
  exact h

/-- The actual finite Macdonald pairing at the parameters `(t,q)`. -/
abbrev swappedPairing (N d : ℕ) :
    LinearMap.BilinForm QTField (TauCeti.symmetricHomogeneousSubmodule (Fin N) QTField d) :=
  macdonaldPairing (isUnit_det_macdonaldGFamily_swapped N d)

private theorem map_macdonaldPairing_of_parameters_eq {R S : Type*}
    [CommRing R] [CommRing S] (N d : ℕ) (f : R →+* S) {q t : R} {q' t' : S}
    (hq : f q = q') (ht : f t = t') (hpow : ∀ r, IsUnit (1 - q ^ (r + 1)))
    (h : IsUnit ((TauCeti.msymmBasis (Fin N) R d).det (macdonaldGFamily (Fin N) q t d)))
    (h' : IsUnit ((TauCeti.msymmBasis (Fin N) S d).det (macdonaldGFamily (Fin N) q' t' d)))
    (p p' : TauCeti.symmetricHomogeneousSubmodule (Fin N) R d) :
    macdonaldPairing h' (KernelJet.mapHomogeneous N d f p)
      (KernelJet.mapHomogeneous N d f p') = f (macdonaldPairing h p p') := by
  subst q' t'
  exact (KernelJet.map_macdonaldPairing N d f hpow h h' p p').symm

/-- Coefficient exchange transports the finite Macdonald pairing. -/
theorem swappedPairing_mapHomogeneous (N d : ℕ)
    (p p' : TauCeti.symmetricHomogeneousSubmodule (Fin N) QTField d) :
    swappedPairing N d
        (KernelJet.mapHomogeneous N d swapQTParameters.toRingHom p)
        (KernelJet.mapHomogeneous N d swapQTParameters.toRingHom p') =
      swapQTParameters (KernelJet.genericPairing N d p p') := by
  exact map_macdonaldPairing_of_parameters_eq N d swapQTParameters.toRingHom
    (q := qParameter) (t := tParameter) (q' := tParameter) (t' := qParameter)
    swapQTParameters_q swapQTParameters_t
    (fun r ↦ isUnit_iff_ne_zero.mpr (one_sub_qParameter_pow_ne_zero r))
    (isUnit_det_macdonaldGFamily_fractionRing (σ := Fin N) (n := d))
    (isUnit_det_macdonaldGFamily_swapped N d) p p'

/-- The coefficients of a Macdonald basis vector with the two parameters exchanged. -/
def swappedMacdonaldPVector (N d : ℕ)
    (i : {mu : Nat.PartitionVector N // partitionVectorDegree mu = d}) :
    TauCeti.symmetricHomogeneousSubmodule (Fin N) QTField d :=
  KernelJet.mapHomogeneous N d swapQTParameters.toRingHom
    (finiteHomogeneousEquiv N d (macdonaldPBasis N d i))

@[simp] theorem coe_swappedMacdonaldPVector (N d : ℕ)
    (i : {mu : Nat.PartitionVector N // partitionVectorDegree mu = d}) :
    (swappedMacdonaldPVector N d i : MvPolynomial (Fin N) QTField) =
      MvPolynomial.map swapQTParameters.toRingHom (macdonaldP i.1) := by
  change MvPolynomial.map swapQTParameters.toRingHom
    (macdonaldPBasis N d i : MvPolynomial (Fin N) QTField) = _
  rw [coe_macdonaldPBasis]

theorem swappedPairing_PVector_eq (N d : ℕ)
    (i j : {mu : Nat.PartitionVector N // partitionVectorDegree mu = d}) :
    swappedPairing N d (swappedMacdonaldPVector N d i) (swappedMacdonaldPVector N d j) =
      swapQTParameters (finitePairing N d (macdonaldPBasis N d i) (macdonaldPBasis N d j)) := by
  rw [finitePairing_apply]
  exact swappedPairing_mapHomogeneous N d _ _

theorem swappedPairing_PVector_eq_zero_of_ne (N d : ℕ)
    {i j : {mu : Nat.PartitionVector N // partitionVectorDegree mu = d}} (hij : i ≠ j) :
    swappedPairing N d (swappedMacdonaldPVector N d i) (swappedMacdonaldPVector N d j) = 0 := by
  rw [swappedPairing_PVector_eq, finitePairing_macdonaldPBasis_eq_zero_of_ne N d hij, map_zero]

theorem swappedPairing_PVector_self_ne_zero (N d : ℕ)
    (i : {mu : Nat.PartitionVector N // partitionVectorDegree mu = d}) :
    swappedPairing N d (swappedMacdonaldPVector N d i) (swappedMacdonaldPVector N d i) ≠ 0 := by
  rw [swappedPairing_PVector_eq]
  exact (map_ne_zero_iff _ swapQTParameters.injective).mpr
    (finitePairing_macdonaldPBasis_self_ne_zero N d i)

/-- The exchanged basis of finite homogeneous symmetric polynomials. -/
def swappedMacdonaldPBasis (N d : ℕ) :
    Module.Basis {mu : Nat.PartitionVector N // partitionVectorDegree mu = d} QTField
      (TauCeti.symmetricHomogeneousSubmodule (Fin N) QTField d) := by
  classical
  let b := (macdonaldPBasis N d).map (finiteHomogeneousEquiv N d)
  let _ := Module.Finite.of_basis b
  let _ := Fintype.ofFinite {mu : Nat.PartitionVector N // partitionVectorDegree mu = d}
  apply basisOfLinearIndependentOfCardEqFinrank' (swappedMacdonaldPVector N d)
  · apply LinearMap.BilinForm.linearIndependent_of_iIsOrtho (B := swappedPairing N d)
    · intro i j h
      exact swappedPairing_PVector_eq_zero_of_ne N d h
    · exact swappedPairing_PVector_self_ne_zero N d
  · exact (Module.finrank_eq_card_basis b).symm

@[simp] theorem swappedMacdonaldPBasis_apply (N d : ℕ)
    (i : {mu : Nat.PartitionVector N // partitionVectorDegree mu = d}) :
    swappedMacdonaldPBasis N d i = swappedMacdonaldPVector N d i := by
  let _ := Module.Finite.of_basis ((macdonaldPBasis N d).map (finiteHomogeneousEquiv N d))
  let _ := Fintype.ofFinite {mu : Nat.PartitionVector N // partitionVectorDegree mu = d}
  unfold swappedMacdonaldPBasis
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) i

private theorem map_mem_span_msymmVec {N : ℕ}
    {S : Set (Nat.PartitionVector N)} {p : MvPolynomial (Fin N) QTField}
    (hp : p ∈ Submodule.span QTField (msymmVec QTField '' S)) :
    MvPolynomial.map swapQTParameters.toRingHom p ∈
      Submodule.span QTField (msymmVec QTField '' S) := by
  let f := swapQTParameters.toRingHom
  refine Submodule.span_induction (p := fun u _ ↦
    MvPolynomial.map f u ∈ Submodule.span QTField (msymmVec QTField '' S)) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨i, hi, rfl⟩
    rw [PartitionDivision.Macdonald.map_msymmVec]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  · simp
  · intro a b _ _ ha hb
    simpa only [map_add] using Submodule.add_mem _ ha hb
  · intro c u _ hu
    rw [PartitionDivision.Macdonald.map_smul_eq_smul_map]
    exact Submodule.smul_mem _ (f c) hu

/-- The exchanged basis vectors are monic and triangular for dominance. -/
theorem swappedMacdonaldPVector_sub_msymmVec_mem_span_dominance (N d : ℕ)
    (i : {mu : Nat.PartitionVector N // partitionVectorDegree mu = d}) :
    (swappedMacdonaldPVector N d i : MvPolynomial (Fin N) QTField) - msymmVec QTField i.1 ∈
      Submodule.span QTField (msymmVec QTField '' dominanceLowerPartitionVectors d i.1) := by
  have h := map_mem_span_msymmVec (macdonaldP_sub_msymmVec_mem_span_dominance i.1)
  simpa only [map_sub, PartitionDivision.Macdonald.map_msymmVec,
    coe_swappedMacdonaldPVector, i.2] using h

end QtSelection.Macdonald
