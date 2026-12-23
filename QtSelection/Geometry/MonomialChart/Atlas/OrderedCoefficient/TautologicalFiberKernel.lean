import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiber
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalStabilizer

/-!
# The kernel of evaluating a single label in an ordered chart fibre

The polynomial evaluation in the ordered fibre is the base-changed
labelled tautological map composed with the quotient projection. When the
labelled map is injective, its kernel is the specialized Hilbert ideal.
-/

open scoped TensorProduct

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open MvPolynomial QuadraticChart Representable

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)
variable (T : Type u) [CommRing T] [Algebra (CoordinateRing S (ferrersWords D)) T]

local notation "ChartRing" => CoordinateRing S (ferrersWords D)
local notation "TautIdeal" => orderedChartTautologicalIdeal S D
local notation "FibreIdeal" => Ideal.map (MvPolynomial.map (algebraMap ChartRing T)) TautIdeal
local notation "reduction" => Ideal.Quotient.mk (nilradical (orderedChartRing S D))

/-- On the base change of the tautological quotient, the labelled map evaluates the actual
coordinates defining the ordered fibre. -/
theorem orderedChartFiberLabelEval_factor (hn : 0 < n) (i : OrderedLabel.{u} n) :
    orderedChartFiberLabelEval S D T i =
      (reducedOrderedChartLabelMapBaseChange S D T hn i).comp
        ((AffineFamily.quotientBaseChangeEquiv (S := T) TautIdeal).symm.toAlgHom.comp
          (Ideal.Quotient.mkₐ T FibreIdeal)) := by
  apply MvPolynomial.algHom_ext
  intro v
  let e := AffineFamily.quotientBaseChangeEquiv (S := T) TautIdeal
  have hX : e ((1 : T) ⊗ₜ[ChartRing] Ideal.Quotient.mk TautIdeal (X v)) =
      Ideal.Quotient.mk FibreIdeal (X v) := by
    unfold e AffineFamily.quotientBaseChangeEquiv
    rw [AlgEquiv.trans_apply, Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul,
      Ideal.quotientEquivAlg_mk, MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, MvPolynomial.map_X]
  change orderedChartFiberLabelEval S D T i (X v) =
    reducedOrderedChartLabelMapBaseChange S D T hn i (e.symm (Ideal.Quotient.mk FibreIdeal (X v)))
  rw [← hX, AlgEquiv.symm_apply_apply, reducedOrderedChartLabelMapBaseChange,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have hLabel : reducedOrderedChartLabelMap S D hn i (Ideal.Quotient.mk TautIdeal (X v)) =
      reduction (orderedChartPointHom S D (X (i, match v with | .x => false | .y => true))) := by
    cases v <;> simp only [reducedOrderedChartLabelMap, AlgHom.comp_apply,
      orderedChartLabelledInclusion_mk, orderedChartLabelRename, rename_X]
    all_goals
      change orderedChartTautologicalQuotient S D hn (Ideal.Quotient.mk _ (X _)) = _
      rw [orderedChartTautologicalQuotient_mk, orderedChartPolynomialEval, eval₂Hom_X']
  rw [hLabel]
  cases v <;> rw [orderedChartFiberLabelEval, aeval_X] <;> rfl

/-- The polynomial evaluation at a label has exactly the specialized tautological ideal
as its kernel whenever the base-changed tautological map is injective. -/
theorem orderedChartFiberLabelEval_eq_zero_iff_mem_of_injective [Algebra S T] [IsScalarTower S ChartRing T]
    (hn : 0 < n) (i : OrderedLabel.{u} n)
    (h : Function.Injective (reducedOrderedChartLabelMapBaseChange S D T hn i)) (q : Plane (R := T)) :
    orderedChartFiberLabelEval S D T i q = 0 ↔
      q ∈ (homEquivChartIdeal (IsScalarTower.toAlgHom S ChartRing T)).val := by
  obtain ⟨j, hj⟩ := ferrersWords_hasOne hn D
  have hIdeal : (homEquivChartIdeal (IsScalarTower.toAlgHom S ChartRing T)).val = FibreIdeal := by
    simpa using homEquivChartIdeal_comp (IsScalarTower.toAlgHom S ChartRing T)
      (AlgHom.id S ChartRing) hj
  rw [hIdeal, orderedChartFiberLabelEval_factor]
  let f := reducedOrderedChartLabelMapBaseChange S D T hn i
  let e := (AffineFamily.quotientBaseChangeEquiv (S := T) TautIdeal).symm
  change f (e (Ideal.Quotient.mk FibreIdeal q)) = 0 ↔ q ∈ FibreIdeal
  constructor
  · intro hzero
    have he := h (hzero.trans (map_zero f).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (he.trans (map_zero e).symm))
  · intro hm
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm, map_zero, map_zero]

end QtSelection.Geometry.MonomialChart.Atlas
