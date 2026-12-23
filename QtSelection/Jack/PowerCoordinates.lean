import QtSelection.Macdonald.KernelJet.Pairing
import QtSelection.Macdonald.PowerSumPairing.Orthogonality
import PartitionDivision.Macdonald.DiagonalRegularity

/-!
# Monomials in power-sum coordinates

In the stable range the change of basis between monomial symmetric
polynomials and power sums is defined over the rationals. Its scalar
compatibility allows the same coordinates to be used over the local
ring of the Jack deformation.
-/

noncomputable section

namespace QtSelection.Jack

open MvPolynomial _root_.QtSelection.Macdonald
open Macdonald.KernelJet (mapHomogeneous repr_map_of_basis)
open PartitionDivision.Macdonald (map_msymmVec)

abbrev MonomialIndex (N d : ℕ) :=
  {v : Nat.PartitionVector N // partitionVectorDegree v = d}

variable {N d : ℕ}

/-- In finitely many variables, the two upstream homogeneous modules have the same elements. -/
private theorem homogeneousSubmodule_eq (R : Type*) [CommRing R] :
    MvPolynomial.symmetricHomogeneousSubmodule R (Fin N) d =
      TauCeti.symmetricHomogeneousSubmodule (Fin N) R d := by
  ext p
  rw [MvPolynomial.mem_symmetricHomogeneousSubmodule, TauCeti.mem_symmetricHomogeneousSubmodule]

/-- The monomial basis on the symmetric homogeneous module carrying the power sums. -/
def monomialBasis (N d : ℕ) (R : Type*) [Field R] :
    Module.Basis (MonomialIndex N d) R (TauCeti.symmetricHomogeneousSubmodule (Fin N) R d) :=
  (msymmVecBasis R N d).map (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq R))

@[simp]
theorem coe_monomialBasis (R : Type*) [Field R] (i : MonomialIndex N d) :
    ((monomialBasis N d R i : TauCeti.symmetricHomogeneousSubmodule (Fin N) R d) :
      MvPolynomial (Fin N) R) = msymmVec R i.1 :=
  coe_msymmVecBasis R N d i

/-- The power-sum basis independent of the parameters of any particular pairing. -/
def parameterFreePowerBasis (N d : ℕ) (hd : d ≤ N) (K : Type*) [Field K] [CharZero K] :
    Module.Basis d.Partition K (TauCeti.symmetricHomogeneousSubmodule (Fin N) K d) :=
  powerSumBasis N d hd (0 : K) 0
    (fun r ↦ by simp [zero_pow (Nat.succ_ne_zero r)])
    (fun r ↦ by simp [zero_pow (Nat.succ_ne_zero r)])
    isUnit_det_macdonaldGFamily_zero_zero

@[simp]
theorem parameterFreePowerBasis_apply (h : d ≤ N) (K : Type*) [Field K] [CharZero K]
    (rho : d.Partition) :
    parameterFreePowerBasis N d h K rho = powerSumVector N rho := by
  rw [parameterFreePowerBasis, powerSumBasis_apply]

theorem map_psumPart {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (rho : d.Partition) :
    MvPolynomial.map f (psumPart (Fin N) R rho) = psumPart (Fin N) S rho := by
  simp only [psumPart, map_multiset_prod, Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro n _
  simp only [Function.comp_apply, psum, map_sum, map_pow, map_X]

theorem map_powerSumVector {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (rho : d.Partition) :
    mapHomogeneous N d f (powerSumVector N rho) = powerSumVector N rho :=
  Subtype.ext (map_psumPart f rho)

/-- Write a monomial basis vector in the power-sum basis over the rationals. -/
def rationalMonomialCoordinates (N d : ℕ) (h : d ≤ N) (i : MonomialIndex N d) : d.Partition → ℚ :=
  (parameterFreePowerBasis N d h ℚ).equivFun (monomialBasis N d ℚ i)

/-- Extract the coordinates of the monomial basis vector after any rational field extension. -/
theorem equivFun_monomialBasis (h : d ≤ N) (K : Type*) [Field K] [CharZero K]
    (i : MonomialIndex N d) (rho : d.Partition) :
    (parameterFreePowerBasis N d h K).equivFun (monomialBasis N d K i) rho =
      algebraMap ℚ K (rationalMonomialCoordinates N d h i rho) := by
  let f := algebraMap ℚ K
  have hm : mapHomogeneous N d f (monomialBasis N d ℚ i) = monomialBasis N d K i := by
    apply Subtype.ext
    change MvPolynomial.map f (↑(monomialBasis N d ℚ i) : MvPolynomial (Fin N) ℚ) =
      (↑(monomialBasis N d K i) : MvPolynomial (Fin N) K)
    rw [coe_monomialBasis, coe_monomialBasis, map_msymmVec]
  have hb (p : d.Partition) :
      mapHomogeneous N d f (parameterFreePowerBasis N d h ℚ p) =
        parameterFreePowerBasis N d h K p := by
    simpa only [parameterFreePowerBasis_apply] using map_powerSumVector (N := N) f p
  rw [rationalMonomialCoordinates, Module.Basis.equivFun_apply, Module.Basis.equivFun_apply]
  rw [← hm]
  exact repr_map_of_basis _ _ f (mapHomogeneous N d f) hb _ _

theorem linearIndependent_rationalMonomialCoordinates (h : d ≤ N) :
    LinearIndependent ℚ (rationalMonomialCoordinates N d h) :=
  (monomialBasis N d ℚ).linearIndependent.map'
    (parameterFreePowerBasis N d h ℚ).equivFun.toLinearMap (by simp)

end QtSelection.Jack
