import QtSelection.Geometry.Column.AxisSwapReduced
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalFactor

/-!
# Ferrers evaluation determinants and alternation under axis exchange
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart MvPolynomial

universe u

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing S D
local notation "red" => Ideal.Quotient.mk (nilradical (orderedChartRing S D))

/-- The labelled coordinate functions on the reduced ordered chart. -/
def reducedOrderedChartAxisCoordinate (i : OrderedLabel.{u} n) (b : Bool) : Reduced :=
  red (orderedChartPointHom S D (X (i, b)))

/-- The matrix of the Ferrers monomials evaluated using the ordered point coordinates. -/
def reducedOrderedChartFerrersEvaluation : Matrix (OrderedLabel.{u} n) (OrderedLabel.{u} n) Reduced :=
  Matrix.of fun i j ↦ reducedOrderedChartAxisCoordinate S D i false ^ (ferrersWords D j).1 *
    reducedOrderedChartAxisCoordinate S D i true ^ (ferrersWords D j).2

/-- The actual evaluation determinant is the determinant of the Ferrers monomials
in the ordered coordinate functions. -/
theorem reducedOrderedChartVandermonde_eq_det_ferrersEvaluation (hn : 0 < n) :
    reducedOrderedChartVandermonde S D hn = (reducedOrderedChartFerrersEvaluation S D).det := by
  let f := orderedChartTautologicalQuotientAlgHom S D hn
  let M := labelledPlaneEvaluationMatrix (orderedChartTautologicalIdeal S D)
    (orderedChartTautologicalBasis S D)
  change f M.det = _
  refine (AlgHom.map_det f M).trans (congrArg Matrix.det ?_)
  apply Matrix.ext
  intro i j
  change f (orderedChartLabelledInclusion S D i ((orderedChartTautologicalBasis S D) j)) = _
  unfold orderedChartTautologicalBasis
  rw [ChartIdeal.basis_apply, orderedChartLabelledInclusion_mk]
  change orderedChartTautologicalQuotient S D hn
    (Ideal.Quotient.mk _ (orderedChartLabelRename S D i (word (ferrersWords D j)))) = _
  rw [orderedChartTautologicalQuotient_mk]
  simp only [reducedOrderedChartFerrersEvaluation, Matrix.of_apply, reducedOrderedChartAxisCoordinate,
    word, map_mul, map_pow, orderedChartLabelRename, rename_X, orderedChartPolynomialEval, eval₂Hom_X']

/-- Summing the signed relabellings multiplies descended alternation by the
evaluation determinant. -/
theorem reducedOrderedChart_signedOrbit_eq_alternate_smul (hn : 0 < n)
    (a : Reduced →ₗ[Chart] Chart)
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom S D hn).toLinearMap = orderedChartAlternate S D)
    (x : Reduced) :
    (∑ σ : Equiv.Perm (OrderedLabel.{u} n), Equiv.Perm.sign σ • reducedOrderedChartRelabel S D σ x) =
      a x • reducedOrderedChartVandermonde S D hn := by
  let f := orderedChartTautologicalQuotientAlgHom S D hn
  obtain ⟨q, hq⟩ := orderedChartTautologicalQuotient_surjective S D hn x
  change f q = x at hq
  subst x
  calc
    _ = f (labelledPlaneSignedOrbit (orderedChartTautologicalIdeal S D) q) := by
      rw [labelledPlaneSignedOrbit_apply, map_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [Units.smul_def, Units.smul_def, map_zsmul]
      exact congrArg (fun z : Reduced ↦ (Equiv.Perm.sign σ : ℤ) • z)
        (DFunLike.congr_fun (orderedChartTautologicalQuotientAlgHom_comp_relabel S D hn σ) q).symm
    _ = _ := by
      rw [labelledPlaneSignedOrbit_eq (orderedChartTautologicalIdeal S D) (orderedChartTautologicalBasis S D)]
      rw [show f (_ • _) = _ from f.toLinearMap.map_smul _ _]
      exact congrArg (· • reducedOrderedChartVandermonde S D hn) (DFunLike.congr_fun ha q).symm

end QtSelection.Geometry.MonomialChart.Atlas

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas MonomialChart.Representable MvPolynomial

universe u

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "Dᵗ" => ferrersTransposeIndex D
local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Chartᵗ" => CoordinateRing S (ferrersWords Dᵗ)
local notation "Reduced" => reducedOrderedChartRing S D
local notation "Reducedᵗ" => reducedOrderedChartRing S Dᵗ
local notation "red" => Ideal.Quotient.mk (nilradical (orderedChartRing S D))
local notation "swapChart" => ferrersTransposeChartAlgEquiv S D
local notation "swap" => ferrersTransposeReducedChartEquiv S D
local notation "ε" => Equiv.Perm.sign (Equiv.symm (ferrersTransposeBasisEquiv D))

private theorem orderedAxisExchange_comp_relabel (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    (orderedAxisExchange S n).comp
        (MvPolynomial.rename (fun i : OrderedLabel.{u} n × Bool ↦ (σ i.1, i.2))) =
      (MvPolynomial.rename (fun i : OrderedLabel.{u} n × Bool ↦ (σ i.1, i.2))).comp
        (orderedAxisExchange S n) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, orderedAxisExchange_X, rename_X]

/-- Axis exchange commutes with every permutation of point labels. -/
theorem ferrersTransposeReducedChartEquiv_relabel (σ : Equiv.Perm (OrderedLabel.{u} n)) (x : Reducedᵗ) :
    swap (reducedOrderedChartRelabel S Dᵗ σ x) = reducedOrderedChartRelabel S D σ (swap x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction a using orderedChartRing_induction_on S Dᵗ with
  | hadd a b ha hb =>
    simp only [map_add, ha, hb]
  | hprod c q =>
    simp only [map_mul]
    congr 1
    · change swap (reducedOrderedChartRelabel S Dᵗ σ (algebraMap Chartᵗ Reducedᵗ c)) =
        reducedOrderedChartRelabel S D σ (swap (algebraMap Chartᵗ Reducedᵗ c))
      rw [AlgHom.commutes, ferrersTransposeReducedChartEquiv_input, AlgHom.commutes]
    · simp only [reducedOrderedChartRelabel_mk, orderedChartRingRelabel_point,
        ferrersTransposeReducedChartEquiv_point]
      exact congrArg (fun p ↦ red (orderedChartPointHom S D p))
        (DFunLike.congr_fun (orderedAxisExchange_comp_relabel S σ) q)

private theorem ferrersTransposeReducedChartEquiv_smul (c : Chartᵗ) (x : Reducedᵗ) :
    swap (c • x) = swapChart c • swap x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ferrersTransposeReducedChartEquiv_input]

private theorem ferrersTransposeReducedChartEquiv_coordinate (i : OrderedLabel.{u} n) (b : Bool) :
    swap (reducedOrderedChartAxisCoordinate S Dᵗ i b) = reducedOrderedChartAxisCoordinate S D i (!b) :=
  ferrersTransposeReducedChartEquiv_point_X S D i b

variable (hn : 0 < n)

local notation "δ" => reducedOrderedChartVandermonde S D hn
local notation "δᵗ" => reducedOrderedChartVandermonde S Dᵗ hn

/-- The evaluation determinant picks up the sign of the change in Ferrers basis order. -/
theorem ferrersTransposeReducedChartEquiv_vandermonde :
    swap δᵗ = ε • δ := by
  let p := ferrersTransposeBasisEquiv D
  have hm : (swap).toRingHom.mapMatrix (reducedOrderedChartFerrersEvaluation S Dᵗ) =
      (reducedOrderedChartFerrersEvaluation S D).submatrix id p.symm := by
    apply Matrix.ext
    intro i j
    have hj := ferrersWords_transposeBasisEquiv D (p.symm j)
    change ferrersWords Dᵗ (p (p.symm j)) = (ferrersWords D (p.symm j)).swap at hj
    rw [Equiv.apply_symm_apply] at hj
    change swap
        (reducedOrderedChartAxisCoordinate S Dᵗ i false ^ (ferrersWords Dᵗ j).1 *
          reducedOrderedChartAxisCoordinate S Dᵗ i true ^ (ferrersWords Dᵗ j).2) =
      reducedOrderedChartAxisCoordinate S D i false ^ (ferrersWords D (p.symm j)).1 *
        reducedOrderedChartAxisCoordinate S D i true ^ (ferrersWords D (p.symm j)).2
    rw [map_mul, map_pow, map_pow, ferrersTransposeReducedChartEquiv_coordinate,
      ferrersTransposeReducedChartEquiv_coordinate, hj]
    exact mul_comm _ _
  rw [reducedOrderedChartVandermonde_eq_det_ferrersEvaluation,
    reducedOrderedChartVandermonde_eq_det_ferrersEvaluation]
  change (swap).toRingHom _ = _
  rw [RingHom.map_det, hm, Matrix.det_permute', Units.smul_def, zsmul_eq_mul]

private theorem ferrersTransposeReducedChartEquiv_smul_vandermonde (c : Chartᵗ) :
    swap (c • δᵗ) = (ε • swapChart c) • δ := by
  rw [ferrersTransposeReducedChartEquiv_smul, ferrersTransposeReducedChartEquiv_vandermonde]
  rw [Algebra.smul_def, Algebra.smul_def, Units.smul_def, Units.smul_def, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
  ac_rfl

/-- If the evaluation determinant is faithful on a Ferrers chart, it is faithful on
the transposed chart. -/
theorem ferrersTransposeReducedChart_vandermonde_faithful
    (hV : Function.Injective (fun c : Chart ↦ c • δ)) :
    Function.Injective (fun c : Chartᵗ ↦ c • δᵗ) := by
  intro a b hab
  have he := congrArg swap hab
  change swap (a • δᵗ) = swap (b • δᵗ) at he
  rw [ferrersTransposeReducedChartEquiv_smul_vandermonde,
    ferrersTransposeReducedChartEquiv_smul_vandermonde] at he
  have hs := congrArg (fun c : Chart ↦ ε • c) (hV he)
  simp only [smul_smul, Int.units_mul_self, one_smul] at hs
  exact (swapChart).injective hs

/-- The alternation maps on a Ferrers chart and on its transpose agree up to
the sign of their basis reindexing. -/
theorem ferrersTransposeReducedChart_alternate
    (hV : Function.Injective (fun c : Chart ↦ c • δ))
    (aTrans : Reducedᵗ →ₗ[Chartᵗ] Chartᵗ) (a : Reduced →ₗ[Chart] Chart)
    (haTrans : aTrans.comp (orderedChartTautologicalQuotientAlgHom S Dᵗ hn).toLinearMap =
      orderedChartAlternate S Dᵗ)
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom S D hn).toLinearMap = orderedChartAlternate S D)
    (x : Reducedᵗ) :
    swapChart (aTrans x) = ε • a (swap x) := by
  have hx := congrArg swap (reducedOrderedChart_signedOrbit_eq_alternate_smul S Dᵗ hn aTrans haTrans x)
  rw [map_sum] at hx
  simp only [Units.smul_def, map_zsmul, ferrersTransposeReducedChartEquiv_relabel] at hx
  change (∑ σ : Equiv.Perm (OrderedLabel.{u} n),
      Equiv.Perm.sign σ • reducedOrderedChartRelabel S D σ (swap x)) = _ at hx
  rw [reducedOrderedChart_signedOrbit_eq_alternate_smul S D hn a ha,
    ferrersTransposeReducedChartEquiv_smul_vandermonde] at hx
  have hs := congrArg (fun c : Chart ↦ ε • c) (hV hx)
  simp only [smul_smul, Int.units_mul_self, one_smul] at hs
  exact hs.symm

end QtSelection.Geometry.Column
