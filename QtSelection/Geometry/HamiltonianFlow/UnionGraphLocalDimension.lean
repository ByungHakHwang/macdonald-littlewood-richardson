import QtSelection.Geometry.MonomialChart.Atlas.PlaneDimension
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.Integral
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.SmoothChart
import QtSelection.Geometry.Punctual.AffineMaximalHeight
import QtSelection.Geometry.Punctual.IntegralSchemeProduct

/-!
# Local dimensions on the actual union-graph closure
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Punctual

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "Y" => globalUnionGraphClosure K hn hm h
local notation "base" => globalUnionGraphClosureToBase K hn hm h

/-- The integral closure of the disjoint union graph has the dimension of
the open product of the two input Hilbert schemes. -/
theorem globalUnionGraphClosure_topologicalKrullDim_eq :
    topologicalKrullDim Y = (2 * (n + m) : ℕ) := by
  let : IsIntegral Y := globalUnionGraphClosure_isIntegral K hn hm h
  let : Nonempty (disjointPairOpen K hn hm : Scheme) := disjointPairOpen_nonempty K hn hm
  let a := (globalUnionGraphMap K hn hm h).toImage
  let : IsOpenImmersion a := globalUnionGraph_toImage_isOpenImmersion hn hm h
  have hGraph := topologicalKrullDim_eq_of_isOpenImmersion K base a
  obtain ⟨hInt, hDim⟩ := integral_pullback_and_dimension K
    (ferrersToBase K hn) (ferrersToBase K hm)
  let : IsIntegral (inputPair K hn hm) := hInt
  have hOpen := topologicalKrullDim_eq_of_isOpenImmersion K (inputPairToBase K hn hm)
    (disjointPairOpen K hn hm).ι
  rw [← hGraph, hOpen]
  change topologicalKrullDim (pullback (ferrersToBase K hn) (ferrersToBase K hm) : Scheme) = _
  rw [hDim, topologicalKrullDim_ferrersScheme_eq K hn,
    topologicalKrullDim_ferrersScheme_eq K hm, ← Nat.cast_add, Nat.mul_add]

/-- Every maximal localization of every affine open of the actual closure
has the full graph dimension. -/
theorem globalUnionGraphClosure_chart_ringKrullDim_atMaximal_eq
    {A : CommRingCat.{u}} (c : Spec A ⟶ Y) [IsOpenImmersion c]
    (P : Ideal A) [P.IsMaximal] :
    ringKrullDim (Localization.AtPrime P) = (2 * (n + m) : ℕ) := by
  let : IsIntegral Y := globalUnionGraphClosure_isIntegral K hn hm h
  let : Nonempty (Spec A) := ⟨⟨P, inferInstance⟩⟩
  let : Nontrivial A := PrimeSpectrum.nonempty_iff_nontrivial.mp ‹Nonempty (Spec A)›
  let : IsDomain A := (affine_isIntegral_iff A).mp (isIntegral_of_isOpenImmersion c)
  let : Algebra K A := (Spec.preimage (c ≫ base)).hom.toAlgebra
  have hSpec : Spec.algebraMap K A = c ≫ base := Spec.map_preimage _
  have hf : LocallyOfFiniteType (c ≫ base) := by infer_instance
  let : Algebra.FiniteType K A := by
    apply RingHom.finiteType_algebraMap.mp
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    change LocallyOfFiniteType (Spec.algebraMap K A)
    exact hSpec.symm ▸ hf
  have hDim : ringKrullDim A = (2 * (n + m) : ℕ) :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).symm.trans
      ((topologicalKrullDim_spec_eq_of_isOpenImmersion K base c).trans
        (globalUnionGraphClosure_topologicalKrullDim_eq K hn hm h))
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P),
    height_maximal_eq_ringKrullDim_of_finiteType K A P]
  exact hDim

end

end QtSelection.Geometry.MonomialChart.Atlas
