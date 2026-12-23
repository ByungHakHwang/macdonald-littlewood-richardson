import QtSelection.Geometry.Punctual.OriginChartScheme
import QtSelection.Geometry.Column.SplittingCurvilinearChartData
import QtSelection.Geometry.Column.SplittingCurvilinearCycle
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# The curvilinear locus in the punctual Hilbert scheme

The points with vertical equation `y^n = 0` and horizontal equation
`x = a₁y + ⋯ + aₙ₋₁yⁿ⁻¹` give an affine-space lower dimension bound.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Column MvPolynomial

universe u

variable (K : Type u) [Field K] [CharZero K] {n : ℕ}

private abbrev columnIndexAt (_ : Type u) (n : ℕ) : FerrersIndex.{u} n :=
  curvilinearColumnIndex n

local notation "D" => columnIndexAt K n
local notation "P" => MvPolynomial (Fin (n - 1)) K
local notation "Chart" => CoordinateRing K (ferrersWords D)

private def originHorizontal (i : Fin n) : P :=
  if hi : 0 < i.val then X ⟨i.val - 1, by have := i.isLt; omega⟩ else 0

variable (hn : 0 < n)

private def curvilinearOriginChartEval : Chart →ₐ[K] P :=
  curvilinearColumnPolynomialPoint hn (originHorizontal K) (fun _ ↦ 0)

omit [CharZero K] in
private theorem curvilinearOriginChartEval_surjective :
    Function.Surjective (curvilinearOriginChartEval K hn) := by
  let coeff := (curvilinearColumnHomEquiv K hn (AlgHom.id K Chart)).1
  have hCoeff (i : Fin n) : curvilinearOriginChartEval K hn (coeff i) = originHorizontal K i := by
    let f := curvilinearOriginChartEval K hn
    have hx := curvilinearColumnPolynomialPoint_x_first hn (S := K)
      (originHorizontal K) (fun _ ↦ 0) i
    change (pointOfHom f).x _ _ = _ at hx
    rw [← AlgHom.comp_id f, pointOfHom_comp] at hx
    unfold coeff
    rw [curvilinearColumnHomEquiv_left]
    exact hx
  let g : P →ₐ[K] Chart := aeval fun j : Fin (n - 1) ↦
    coeff ⟨j.val + 1, by have := j.isLt; omega⟩
  have hg : (curvilinearOriginChartEval K hn).comp g = AlgHom.id K P := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, g, aeval_X, AlgHom.id_apply, hCoeff, originHorizontal]
    rw [dite_eq_left (Nat.zero_lt_succ j.val)]
    congr 1
  exact fun x ↦ ⟨g x, DFunLike.congr_fun hg x⟩

omit [CharZero K] in
private theorem curvilinearOriginChartEval_nilpotent :
    IsNilpotent (pointOfHom (curvilinearOriginChartEval K hn)).x ∧
      IsNilpotent (pointOfHom (curvilinearOriginChartEval K hn)).y := by
  let Y := curvilinearCompanion P (curvilinearColumnOrdering n : OrderedLabel.{u} n ≃ Fin n)
    (fun _ ↦ 0)
  have hYpoly : Y.charpoly = Polynomial.X ^ n := by
    simp [Y, curvilinearCompanion_charpoly P _ hn, curvilinearMonicPolynomial,
      curvilinearPolynomial]
  have hY : IsNilpotent Y := by
    exact ⟨n, by simpa only [hYpoly, map_pow, Polynomial.aeval_X] using LinearMap.aeval_self_charpoly Y⟩
  let q := curvilinearPolynomial P (originHorizontal K)
  have hq : Polynomial.X ∣ q := Polynomial.X_dvd_iff.mpr (by
    simp only [q, curvilinearPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i.val = 0
    · simp [originHorizontal, hi]
    · simp [Ne.symm hi])
  have hX : IsNilpotent (curvilinearPolynomialOperator P (originHorizontal K) Y) := by
    rw [← curvilinearPolynomial_aeval]
    obtain ⟨r, hr⟩ := hq
    change IsNilpotent (Polynomial.aeval Y q)
    rw [hr, map_mul]
    have hComm := (Commute.all Polynomial.X r).map (Polynomial.aeval Y)
    rw [Polynomial.aeval_X] at hComm ⊢
    exact hComm.isNilpotent_mul_right hY
  rw [curvilinearOriginChartEval, curvilinearColumnPolynomialPoint, pointOfHom_homOfPoint]
  exact ⟨hX.map LinearMap.toMatrixAlgEquiv', hY.map LinearMap.toMatrixAlgEquiv'⟩

private def curvilinearOriginQuotientEval : Chart ⧸ punctualCycleIdeal K D →+* P :=
  Ideal.Quotient.lift _ (curvilinearOriginChartEval K hn).toRingHom
    ((punctualCycleIdeal_le_ker_iff K D _).mpr
      ((matrixPoint_cycleForm_eq_origin_iff _).mpr (curvilinearOriginChartEval_nilpotent K hn)))

/-- An affine space of dimension `n - 1` embeds by the curvilinear family in
the actual punctual Hilbert fibre. -/
def curvilinearPunctualEmbedding : Spec (CommRingCat.of P) ⟶ punctualHilbert K hn :=
  Spec.map (CommRingCat.ofHom (curvilinearOriginQuotientEval K hn)) ≫
    (punctualHilbertChartSpecIso K D hn).inv ≫ punctualHilbertChartInclusion K D hn

/-- The punctual Hilbert scheme has dimension at least `n - 1`. -/
theorem punctualHilbert_topologicalKrullDim_ge :
    ((n - 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (punctualHilbert K hn) := by
  have hsurj : Function.Surjective (curvilinearOriginQuotientEval K hn) := by
    intro p
    obtain ⟨q, hq⟩ := curvilinearOriginChartEval_surjective K hn p
    exact ⟨Ideal.Quotient.mk _ q, hq⟩
  let mapToChart : Spec (CommRingCat.of P) ⟶ Spec (CommRingCat.of (Chart ⧸ punctualCycleIdeal K D)) :=
    Spec.map (CommRingCat.ofHom (curvilinearOriginQuotientEval K hn))
  have : IsClosedImmersion mapToChart := IsClosedImmersion.spec_of_surjective _ hsurj
  have hEmb : Topology.IsEmbedding (curvilinearPunctualEmbedding K hn) :=
    (punctualHilbertChartInclusion K D hn).isOpenEmbedding.isEmbedding.comp
      ((punctualHilbertChartSpecIso K D hn).inv.homeomorph.isEmbedding.comp
        mapToChart.isClosedEmbedding.isEmbedding)
  have hDim : topologicalKrullDim (Spec (CommRingCat.of P)) = ((n - 1 : ℕ) : WithBot ℕ∞) := by
    change topologicalKrullDim (PrimeSpectrum P) = _
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp
  rw [← hDim]
  exact hEmb.isInducing.topologicalKrullDim_le

end QtSelection.Geometry.MonomialChart.Atlas
