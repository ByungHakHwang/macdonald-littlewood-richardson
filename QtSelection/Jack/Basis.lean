import QtSelection.Jack.GramSpecialization
import QtSelection.Jack.LocalPairing
import QtSelection.Jack.PowerCoordinates
import PartitionDivision.Macdonald.JointEigen

/-!
# The Jack deformation of monic bases

The lower monomial Gram block is invertible at the Jack residue. Its
determinant is certified by evaluating the polynomial Jack Gram entries
at α = 1. The monic orthogonalization over the deformation localization
then specializes by reducing its coefficients.
-/

noncomputable section

open scoped Polynomial

namespace QtSelection.Jack

open MvPolynomial _root_.QtSelection.Macdonald

abbrev AlphaField := RatFunc ℚ

variable {N d : ℕ}

local instance : LinearOrder (MonomialIndex N d) := MvPolynomial.lexLinearOrder N d

abbrev LowerMonomial (i : MonomialIndex N d) := {j : MonomialIndex N d // j < i}

noncomputable local instance (i : MonomialIndex N d) : Fintype (LowerMonomial i) :=
  Fintype.ofFinite _

/-- The universal Jack parameter. -/
def alpha : AlphaField := RatFunc.X

/-- The constant embedding into the deformation local ring. -/
def coefficientInLocal : AlphaField →+* LocalRing AlphaField :=
  (algebraMap AlphaField[X] (LocalRing AlphaField)).comp Polynomial.C

/-- Power coordinates of a monomial with coefficients extended from the rationals. -/
def monomialCoordinates {R : Type*} [CommRing R] (f : ℚ →+* R) (h : d ≤ N)
    (i : MonomialIndex N d) : d.Partition → R :=
  f ∘ rationalMonomialCoordinates N d h i

abbrev localMonomialCoordinates (h : d ≤ N) :=
  monomialCoordinates (coefficientInLocal.comp (algebraMap ℚ AlphaField)) h

abbrev jackMonomialCoordinates (h : d ≤ N) := monomialCoordinates (algebraMap ℚ AlphaField) h

@[simp]
theorem residue_coefficientInLocal (x : AlphaField) : residue (coefficientInLocal x) = x := by
  simp [coefficientInLocal]

theorem residue_localMonomialCoordinates (h : d ≤ N) (i : MonomialIndex N d) :
    residue ∘ localMonomialCoordinates h i = jackMonomialCoordinates h i := by
  funext k
  simp [monomialCoordinates]

/-- The Gram determinants of the Jack monomial form are units for every lower block. -/
theorem isUnit_jack_lowerGram (h : d ≤ N) (i : MonomialIndex N d) :
    IsUnit (gramBlock (jackPairing alpha d)
      (fun j : LowerMonomial i ↦ jackMonomialCoordinates h j.1)).det := by
  classical
  let c : LowerMonomial i → d.Partition → ℚ :=
    fun j ↦ rationalMonomialCoordinates N d h j.1
  let w : d.Partition → ℚ[X] :=
    fun rho ↦ Polynomial.C (partitionMultiplicityFactor rho : ℚ) *
      (Polynomial.X : ℚ[X]) ^ rho.parts.card
  have hc : LinearIndependent ℚ c :=
    (linearIndependent_rationalMonomialCoordinates h).comp Subtype.val Subtype.val_injective
  have hw (rho : d.Partition) : 0 < (w rho).eval 1 := by
    simp only [w, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, mul_one, Nat.cast_pos]
    unfold partitionMultiplicityFactor
    refine Finset.prod_pos fun r hr ↦ mul_pos ?_ (Nat.factorial_pos _)
    exact pow_pos (Finset.mem_Icc.mp hr).1 _
  have hunit := weightedGram_isUnit_det_ratFunc c hc w 1 hw
  convert hunit using 2
  ext j k
  simp only [gramBlock, jackPairing, weightedPairing_apply, weightedGram, jackPartNorm,
    monomialCoordinates, Function.comp_apply, w, c, map_mul, map_pow,
    RatFunc.algebraMap_X, alpha]
  refine Finset.sum_congr rfl fun rho _ ↦ ?_
  have hcast : algebraMap ℚ[X] AlphaField (Polynomial.C (partitionMultiplicityFactor rho : ℚ)) =
      (partitionMultiplicityFactor rho : AlphaField) := by
    rw [RatFunc.algebraMap_C, map_natCast]
  rw [hcast]
  ac_rfl

/-- The same lower-block determinants are units before taking the Jack residue. -/
theorem isUnit_deformed_lowerGram (h : d ≤ N) (i : MonomialIndex N d) :
    IsUnit (gramBlock (deformedPairing alpha d)
      (fun j : LowerMonomial i ↦ localMonomialCoordinates h j.1)).det := by
  classical
  apply isUnit_of_residue_ne_zero
  rw [RingHom.map_det]
  have hm : residue.mapMatrix
      (gramBlock (deformedPairing alpha d) (fun j : LowerMonomial i ↦ localMonomialCoordinates h j.1)) =
    gramBlock (jackPairing alpha d) (fun j : LowerMonomial i ↦ jackMonomialCoordinates h j.1) := by
    ext j k
    change residue (deformedPairing alpha d (localMonomialCoordinates h j.1)
      (localMonomialCoordinates h k.1)) = _
    rw [residue_deformedPairing, residue_localMonomialCoordinates, residue_localMonomialCoordinates]
    rfl
  rw [hm]
  exact isUnit_iff_ne_zero.mp (isUnit_jack_lowerGram h i)

/-- The monic orthogonal polynomial coordinates in the Jack residue field. -/
def jackCoordinates (h : d ≤ N) (i : MonomialIndex N d) : d.Partition → AlphaField := by
  classical
  exact orthogonalMonic (jackPairing alpha d)
    (fun j : LowerMonomial i ↦ jackMonomialCoordinates h j.1) (jackMonomialCoordinates h i)

/-- The monic orthogonal polynomial coordinates in the deformation local ring. -/
def deformedCoordinates (h : d ≤ N) (i : MonomialIndex N d) : d.Partition → LocalRing AlphaField := by
  classical
  exact orthogonalMonic (deformedPairing alpha d)
    (fun j : LowerMonomial i ↦ localMonomialCoordinates h j.1) (localMonomialCoordinates h i)

/-- The local vector reduces to the Jack vector in every power-sum coordinate. -/
theorem residue_deformedCoordinates (h : d ≤ N) (i : MonomialIndex N d) :
    residue ∘ deformedCoordinates h i = jackCoordinates h i := by
  classical
  let e : (d.Partition → LocalRing AlphaField) →ₛₗ[residue] (d.Partition → AlphaField) :=
    { toFun := (residue ∘ ·)
      map_add' x y := funext (fun k ↦ residue.map_add (x k) (y k))
      map_smul' c x := funext (fun k ↦ residue.map_mul c (x k)) }
  have hm := map_orthogonalMonic residue e (deformedPairing alpha d) (jackPairing alpha d)
    (fun j : LowerMonomial i ↦ localMonomialCoordinates h j.1) (localMonomialCoordinates h i)
    (isUnit_deformed_lowerGram h i) (fun x y ↦ (residue_deformedPairing alpha x y).symm)
  change residue ∘ deformedCoordinates h i =
    orthogonalMonic (jackPairing alpha d) (fun j : LowerMonomial i ↦
      residue ∘ localMonomialCoordinates h j.1) (residue ∘ localMonomialCoordinates h i) at hm
  simpa only [residue_localMonomialCoordinates, jackCoordinates] using hm

/-- Realize arbitrary power-sum coordinates in the finite polynomial alphabet. -/
def realizePower (N : ℕ) {R : Type*} [CommRing R] (v : d.Partition → R) :
    MvPolynomial (Fin N) R :=
  ∑ rho, v rho • psumPart (Fin N) R rho

theorem map_realizePower {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (v : d.Partition → R) :
    MvPolynomial.map f (realizePower N v) = realizePower N (f ∘ v) := by
  simp only [realizePower, map_sum, smul_eq_C_mul, map_mul, map_C, map_psumPart,
    Function.comp_apply]

theorem realizePower_equivFun {K : Type*} [Field K] [CharZero K] (h : d ≤ N)
    (x : TauCeti.symmetricHomogeneousSubmodule (Fin N) K d) :
    realizePower N ((parameterFreePowerBasis N d h K).equivFun x) = x.1 := by
  have hx := congrArg Subtype.val ((parameterFreePowerBasis N d h K).sum_equivFun x)
  simpa only [realizePower, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul,
    parameterFreePowerBasis_apply, powerSumVector] using hx

/-- The polynomial with coefficients regular on the Jack deformation. -/
def deformedP (h : d ≤ N) (i : MonomialIndex N d) : MvPolynomial (Fin N) (LocalRing AlphaField) :=
  realizePower N (deformedCoordinates h i)

/-- The specialized monic Jack polynomial. -/
def jackP (h : d ≤ N) (i : MonomialIndex N d) : MvPolynomial (Fin N) AlphaField :=
  realizePower N (jackCoordinates h i)

theorem map_deformedP_residue (h : d ≤ N) (i : MonomialIndex N d) :
    MvPolynomial.map residue (deformedP h i) = jackP h i := by
  rw [deformedP, map_realizePower, residue_deformedCoordinates, jackP]

end QtSelection.Jack
