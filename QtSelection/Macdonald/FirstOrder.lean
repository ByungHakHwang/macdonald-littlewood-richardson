import QtSelection.Macdonald
import QtSelection.FirstOrder.HookProducts

/-!
# Diagonal first-order values of Macdonald structure coefficients

The two presentations of the diagonal localization agree. This makes the dual-number
evaluation and signed hook comparison available for actual finite Macdonald structure
coefficients.
-/

noncomputable section

open scoped Polynomial

namespace QtSelection.Macdonald

open PartitionDivision.Macdonald
open QtSelection.FirstOrder

attribute [local instance] RingHom.ker_isPrime

/-- Identify the fraction-field and rational-function presentations of the diagonal field. -/
def residueFieldEquiv : FractionRing ℚ[X] ≃ₐ[ℚ[X]] RatFunc ℚ :=
  IsLocalization.algEquiv (nonZeroDivisors ℚ[X]) _ _

theorem residueFieldEquiv_comp_diagonalSpecialization :
    residueFieldEquiv.toRingEquiv.toRingHom.comp diagonalSpecialization = polynomialResidue := by
  rw [polynomialResidue_eq_eval]
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, diagonalSpecialization, MvPolynomial.eval₂Hom_C]
    rw [show residueFieldEquiv.toRingEquiv.toRingHom
        ((algebraMap ℚ[X] (FractionRing ℚ[X])) (Polynomial.C c)) =
          algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C c) from
      residueFieldEquiv.commutes (Polynomial.C c)]
    exact (IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ) c).symm
  · intro i
    have hX : residueFieldEquiv (ratFuncVar ℚ) = RatFunc.X := by
      rw [ratFuncVar, residueFieldEquiv.commutes, RatFunc.algebraMap_X]
    have hDiag : diagonalSpecialization (MvPolynomial.X i) = ratFuncVar ℚ := by
      fin_cases i
      · exact diagonalSpecialization_X_zero
      · exact diagonalSpecialization_X_one
    change residueFieldEquiv (diagonalSpecialization (MvPolynomial.X i)) = _
    rw [hDiag, hX, MvPolynomial.eval₂Hom_X']

private theorem primeCompl_diagonalSpecialization_eq :
    (RingHom.ker diagonalSpecialization).primeCompl = diagonalDenominators := by
  ext p
  change p ∉ RingHom.ker diagonalSpecialization ↔ p ∈ diagonalDenominators
  rw [RingHom.mem_ker, mem_diagonalDenominators, ← residueFieldEquiv_comp_diagonalSpecialization]
  exact ((map_ne_zero_iff _ residueFieldEquiv.injective) : _).symm

/-- Identify the local rings used for regularity and for first-order evaluation. -/
def diagonalLocalEquiv : DiagonalLocalRing ≃ₐ[Parameters] DiagonalLocal := by
  letI : IsLocalization (RingHom.ker diagonalSpecialization).primeCompl DiagonalLocal := by
    rw [primeCompl_diagonalSpecialization_eq]
    infer_instance
  exact IsLocalization.algEquiv (RingHom.ker diagonalSpecialization).primeCompl _ _

theorem toParameterField_diagonalLocalEquiv (d : DiagonalLocalRing) :
    toParameterField (diagonalLocalEquiv d) = algebraMap _ CoefficientField d := by
  have h : toParameterField.comp diagonalLocalEquiv.toRingEquiv.toRingHom =
      algebraMap DiagonalLocalRing CoefficientField := by
    apply IsLocalization.ringHom_ext (RingHom.ker diagonalSpecialization).primeCompl
    apply RingHom.ext
    intro p
    change toParameterField (diagonalLocalEquiv (algebraMap Parameters DiagonalLocalRing p)) =
      algebraMap DiagonalLocalRing CoefficientField (algebraMap Parameters DiagonalLocalRing p)
    rw [diagonalLocalEquiv.commutes, ← IsScalarTower.algebraMap_apply]
    exact IsLocalization.lift_eq _ p
  exact RingHom.congr_fun h d

theorem residue_diagonalLocalEquiv (d : DiagonalLocalRing) :
    residue (diagonalLocalEquiv d) = residueFieldEquiv (specializationHom diagonalSpecialization d) := by
  have h : residue.comp diagonalLocalEquiv.toRingEquiv.toRingHom =
      residueFieldEquiv.toRingEquiv.toRingHom.comp (specializationHom diagonalSpecialization) := by
    apply IsLocalization.ringHom_ext (RingHom.ker diagonalSpecialization).primeCompl
    apply RingHom.ext
    intro p
    change residue (diagonalLocalEquiv (algebraMap Parameters DiagonalLocalRing p)) =
      residueFieldEquiv (specializationHom diagonalSpecialization
        (algebraMap Parameters DiagonalLocalRing p))
    rw [diagonalLocalEquiv.commutes, specializationHom_algebraMap]
    change (jet (algebraMap Parameters DiagonalLocal p)).fst = _
    rw [jet_algebraMap]
    exact (RingHom.congr_fun residueFieldEquiv_comp_diagonalSpecialization p).symm
  exact RingHom.congr_fun h d

variable {N : ℕ}

/-- The finite-variable structure coefficient in the local ring used by diagonal jets. -/
def structureCoeffDiagonal (lam mu nu : Nat.PartitionVector N) : DiagonalLocal :=
  diagonalLocalEquiv (liftCoeff diagonalSpecialization
    pieriDen_diagonalSpecialization_ne_zero lam mu nu)

theorem toParameterField_structureCoeffDiagonal (lam mu nu : Nat.PartitionVector N) :
    toParameterField (structureCoeffDiagonal lam mu nu) = structureCoeff lam mu nu := by
  rw [structureCoeffDiagonal, toParameterField_diagonalLocalEquiv, algebraMap_liftCoeff]

end QtSelection.Macdonald
