import QtSelection.Geometry.RowPolynomial.UniversalSquarefree
import QtSelection.Geometry.RowPolynomial.Shifted
import QtSelection.Geometry.MonomialChart.Atlas.MonomialScaleFixed

/-!
# The universal row deformation of a monomial diagram

The degrees of the adjacent factors are the drops in row length. Setting
all the independent coefficients to zero gives the actual monomial point
on the same Ferrers chart.
-/

noncomputable section

open scoped Polynomial

namespace QtSelection.Geometry.RowPolynomials

open MvPolynomial MonomialChart MonomialChart.Atlas MonomialChart.Representable MonomialTangent Replication

universe u

variable (μ : YoungDiagram)

local notation "height" => YoungDiagram.colLen μ 0

/-- The drops in consecutive row lengths are the adjacent factor degrees. -/
def monomialRowFactorDegree (i : Fin height) : ℕ :=
  μ.rowLen i - μ.rowLen (i.val + 1)

variable (K : Type u) [Field K]

/-- The ring of independent coefficient variables for the row deformation of the diagram. -/
abbrev MonomialRowCoefficientRing := RowFactorCoefficientRing K (monomialRowFactorDegree μ)

/-- The universal row family with the monomial diagram's prescribed row degrees. -/
abbrev monomialUniversalRows : RowPolynomials (MonomialRowCoefficientRing μ K) height :=
  universalRows K (monomialRowFactorDegree μ)

/-- Specialize each independent coefficient to zero. -/
def monomialRowCoefficientsZero : MonomialRowCoefficientRing μ K →ₐ[K] K :=
  MvPolynomial.aeval (fun _ ↦ 0)

local notation "R" => MonomialRowCoefficientRing μ K
local notation "rows" => monomialUniversalRows μ K
local notation "zeroCoeffs" => monomialRowCoefficientsZero μ K

private def monicPower (d : ℕ) : Polynomial.MonicDegreeEq K d :=
  ⟨(Polynomial.X : Polynomial K) ^ d, ⟨by simp [Polynomial.coeff_X_pow],
    fun i hi ↦ by simp [Polynomial.coeff_X_pow, ne_of_gt hi]⟩⟩

private theorem evaluateRowFactors_monicPower :
    evaluateRowFactors (monomialRowFactorDegree μ)
      (fun i ↦ monicPower K (monomialRowFactorDegree μ i)) = zeroCoeffs := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i,j⟩
  have hj : j.val < monomialRowFactorDegree μ i := j.isLt
  simp [evaluateRowFactors, monicPower, monomialRowCoefficientsZero, Polynomial.coeff_X_pow,
    Nat.ne_of_lt hj]

/-- The row equations specialize to the exact powers determined by the diagram. -/
theorem monomialUniversalRows_polynomial_zeroCoefficients (i : ℕ) :
    ((rows).polynomial i).map (zeroCoeffs).toRingHom = (Polynomial.X : Polynomial K) ^ μ.rowLen i := by
  change (((rows).map (zeroCoeffs).toRingHom).polynomial i) = _
  rw [← evaluateRowFactors_monicPower μ K, map_universalRows]
  let factors : Fin height → {p : Polynomial K // p.Monic} := fun j ↦
    ⟨(monicPower K (monomialRowFactorDegree μ j)).val, (monicPower K (monomialRowFactorDegree μ j)).monic⟩
  change (RowPolynomials.ofFactors factors).polynomial i = _
  by_cases hi : i < height
  · refine Nat.decreasingInduction' (fun j hj _ ih ↦ ?_) hi.le ?_
    · rw [ofFactors_polynomial factors ⟨j, hj⟩, ih]
      change Polynomial.X ^ μ.rowLen (j + 1) *
        Polynomial.X ^ (μ.rowLen j - μ.rowLen (j + 1)) = _
      rw [← pow_add, Nat.add_sub_of_le (μ.rowLen_anti j (j + 1) (Nat.le_succ _))]
    · rw [(RowPolynomials.ofFactors factors).tail_eq_one _ le_rfl, rowLen_eq_zero_of_height μ le_rfl, pow_zero]
  · rw [(RowPolynomials.ofFactors factors).tail_eq_one i (le_of_not_gt hi),
      rowLen_eq_zero_of_height μ (le_of_not_gt hi), pow_zero]

/-- The degree of every universal row equals the corresponding diagram row length. -/
theorem monomialUniversalRows_natDegree (i : ℕ) : ((rows).polynomial i).natDegree = μ.rowLen i := by
  rw [← ((rows).monic i).natDegree_map (zeroCoeffs).toRingHom, monomialUniversalRows_polynomial_zeroCoefficients,
    Polynomial.natDegree_X_pow]

theorem monomialUniversalRows_degreeDiagram : (rows).degreeDiagram = μ := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_degreeDiagram,
    monomialUniversalRows_natDegree]

theorem monomialUniversalRows_length : (rows).length = μ.card := by
  rw [← (rows).card_degreeDiagram, monomialUniversalRows_degreeDiagram]

private theorem namedIdeal_map_zeroCoefficients :
    (rows).namedIdeal.map (MvPolynomial.map (zeroCoeffs).toRingHom) = (namedDiagramAffineFamily K μ).ideal := by
  have hPlane : ((rows).map (zeroCoeffs).toRingHom).planeIdeal = diagramIdeal K μ := by
    ext p
    rw [MonomialTangent.mem_diagramIdeal_iff]
    change (∀ i, ((rows).polynomial i).map (zeroCoeffs).toRingHom ∣ (planeEquiv K p).coeff i) ↔ _
    simp_rw [monomialUniversalRows_polynomial_zeroCoefficients, Polynomial.X_pow_dvd_iff,
      planeEquiv_coeff_cellExponent]
    constructor
    · intro h d hd
      simpa only [cellExponent_roundTrip] using
        h (d 1) (d 0) (YoungDiagram.mem_iff_lt_rowLen.mp hd)
    · intro h i j hj
      apply h
      simpa only [cellExponent_one, cellExponent_zero] using
        (YoungDiagram.mem_iff_lt_rowLen.mpr hj : (i,j) ∈ μ)
  rw [(rows).namedIdeal_map]
  change ((rows).map (zeroCoeffs).toRingHom).planeIdeal.map (namedPlaneEquiv K).toRingHom = _
  rw [hPlane, namedDiagramAffineFamily_ideal]

private abbrev monomialRowsDiagram (_ : Type u) (ν : YoungDiagram) : FerrersIndex.{u} ν.card :=
  diagramFerrersIndex ν

local notation "D" => monomialRowsDiagram K μ

theorem monomialUniversalRows_hasMonomialBasis :
    HasMonomialBasis (ferrersWords D) ((rows).namedFamily (monomialUniversalRows_length μ K)).ideal := by
  have h :
      (rows).rowFerrersIndex (monomialUniversalRows_length μ K) = (D : FerrersIndex.{u} μ.card) :=
    ULift.ext (Subtype.ext (monomialUniversalRows_degreeDiagram μ K))
  have hb := (rows).hasMonomialBasis_namedFamily (monomialUniversalRows_length μ K)
  change HasMonomialBasis (ferrersWords ((rows).rowFerrersIndex
    (monomialUniversalRows_length μ K))) ((rows).namedFamily (monomialUniversalRows_length μ K)).ideal at hb
  exact Eq.mp (congrArg (fun d : FerrersIndex.{u} μ.card ↦ HasMonomialBasis (ferrersWords d)
    ((rows).namedFamily (monomialUniversalRows_length μ K)).ideal) h) hb

/-- The universal row family lies on the monomial diagram's Ferrers chart. -/
def monomialUniversalRowChartPoint :
    CoordinateRing K (ferrersWords D) →ₐ[K] R :=
  basisChartPoint ((rows).namedFamily (monomialUniversalRows_length μ K)) D (monomialUniversalRows_hasMonomialBasis μ K)

theorem monomialUniversalRowChartPoint_ideal :
    (homEquivChartIdeal (monomialUniversalRowChartPoint μ K)).val = (rows).namedIdeal :=
  basisChartPoint_ideal _ _ _

/-- Specializing the universal row family at zero coefficients gives the exact monomial point. -/
theorem zeroCoefficients_comp_monomialUniversalRowChartPoint (hμ : 0 < μ.card) :
    (zeroCoeffs).comp (monomialUniversalRowChartPoint μ K) = monomialChartPoint K μ := by
  obtain ⟨i, hi⟩ := ferrersWords_hasOne hμ (diagramFerrersIndex.{u} μ)
  apply homEquivChartIdeal.injective
  apply Subtype.ext
  rw [homEquivChartIdeal_comp _ _ hi, monomialUniversalRowChartPoint_ideal,
    namedIdeal_map_zeroCoefficients, monomialChartPoint_ideal]

end QtSelection.Geometry.RowPolynomials
