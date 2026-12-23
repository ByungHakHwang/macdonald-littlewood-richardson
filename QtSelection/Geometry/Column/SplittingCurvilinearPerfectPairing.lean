import QtSelection.Geometry.Column.SplittingAntisymmetrizer
import QtSelection.Geometry.Column.SplittingCurvilinearHaiman
import QtSelection.Geometry.Column.SplittingCurvilinearRank
import QtSelection.Geometry.Column.SplittingPairingBaseChange
import QtSelection.Geometry.Column.SplittingTrace

/-!
# Perfect Haiman alternation on the curvilinear chart

In the ordered splitting basis, determinant alternation is a unit times the
top coordinate. The root extensions make its multiplication pairing perfect.
-/

noncomputable section

open scoped Polynomial
open Polynomial

namespace QtSelection.Geometry.Column

open MonomialChart MonomialChart.Atlas MonomialChart.Representable

universe u

private abbrev columnIndexAt (_ : Type u) (n : ℕ) : FerrersIndex.{u} n := curvilinearColumnIndex n

variable (S : Type u) [CommRing S] [IsDomain S] {n : ℕ} (hn : 0 < n)

local notation "D" => columnIndexAt S n
local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing S D

/-- The actual descended determinant alternation gives a perfect multiplication pairing. -/
theorem curvilinearReducedChart_alternate_pairing_bijective (a : Reduced →ₗ[Chart] Chart)
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom S D hn).toLinearMap = orderedChartAlternate S D) :
    Function.Bijective (splittingProductPairing a) := by
  classical
  let c : Chart ≃ₐ[S] CurvilinearOrderedPolynomialRing S n := curvilinearColumnChartRingEquiv S hn
  let : Nontrivial Chart := c.symm.injective.nontrivial
  let p := curvilinearMonicPolynomial Chart (curvilinearColumnVerticalCoefficients S hn)
  have hm : p.Monic := curvilinearMonicPolynomial_monic _ _
  have hd : p.natDegree = n := by
    change (X ^ n + curvilinearPolynomial Chart (curvilinearColumnVerticalCoefficients S hn)).natDegree = n
    rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    rw [degree_X_pow]
    exact curvilinearPolynomial_degree_lt _ _
  obtain ⟨b, hbWords, hbPerfect⟩ := splittingAlgebra_hasPerfectMonomialBasis n Chart p hm hd
  let e : SplittingAlgebra n p ≃ₐ[Chart] Reduced := curvilinearReducedChartSplittingEquiv S hn
  let v := b.map e.toLinearEquiv
  let top := splittingBasisTopIndex n
  have hv (j : SplittingBasisIndex n) : v j = ∏ i : Fin n,
      curvilinearReducedChartCoordinate S (Equiv.ulift.symm i) true ^ splittingBasisExponent j i := by
    change e (b j) = _
    rw [hbWords, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_pow]
    exact congrArg (· ^ splittingBasisExponent j i) (curvilinearReducedChartSplittingEquiv_coordinate S hn i)
  have ht : v.coord top = (b.coord top).comp e.symm.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro x
    rfl
  have hp : Function.Bijective (splittingProductPairing (v.coord top)) := by
    rw [ht]
    exact splittingProductPairing_bijective_comp_algEquiv e.symm _ hbPerfect
  let u : Chart := Equiv.Perm.sign (curvilinearExponentPermutation S (Fin.revPerm (n := n))) • (1 : Chart)
  have hu : IsUnit u := curvilinearExponentSign_isUnit S (Fin.revPerm (n := n))
  have hAlt : a = u • v.coord top := by
    apply v.ext
    intro j
    have hValue := curvilinearReducedChart_alternate_rootPowers_fin S hn a ha
      (splittingBasisExponent j) Fin.revPerm (splittingBasisExponent_le_rev j)
    have hV : a (v j) = if ∀ i : Fin n, splittingBasisExponent j i = i.rev.val then u else 0 := by
      rw [hv]
      exact hValue
    rw [hV]
    change (if ∀ i : Fin n, splittingBasisExponent j i = i.rev.val then u else 0) =
      u * (v.coord top) (v j)
    by_cases h : j = top
    · have he := (splittingBasisExponent_eq_rev_iff j).2 h
      have hc : v.coord top (v j) = 1 := by
        rw [h, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
      rw [ite_eq_left he, hc, mul_one]
    · have he : ¬ ∀ i : Fin n, splittingBasisExponent j i = i.rev.val :=
        fun hx ↦ h ((splittingBasisExponent_eq_rev_iff j).1 hx)
      have hc : v.coord top (v j) = 0 := by
        rw [Module.Basis.coord_apply, Module.Basis.repr_self]
        exact Finsupp.single_eq_of_ne (Ne.symm h)
      rw [ite_eq_right he, hc, mul_zero]
  rw [hAlt]
  exact splittingProductPairing_bijective_smul hu _ hp

/-- The perfect descended pairing remains perfect after every base change of the chart. -/
theorem curvilinearReducedChart_alternate_pairing_baseChange (T : Type*) [CommRing T] [Algebra Chart T]
    (a : Reduced →ₗ[Chart] Chart)
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom S D hn).toLinearMap = orderedChartAlternate S D) :
    Function.Bijective (splittingProductPairing (Module.Dual.baseChange T a)) := by
  let : Module.Free Chart Reduced := curvilinearReducedChart_free S hn
  let : Module.Finite Chart Reduced := curvilinearReducedChart_finite S hn
  exact splittingProductPairing_bijective_baseChange T a
    (curvilinearReducedChart_alternate_pairing_bijective S hn a ha)

/-- On the actual chart, the determinant functional descends uniquely and
identifies the reduced ordered algebra with its linear dual by multiplication. -/
theorem curvilinearReducedChart_existsUnique_perfect_alternate :
    ∃! a : Reduced →ₗ[Chart] Chart,
      a.comp (orderedChartTautologicalQuotientAlgHom S D hn).toLinearMap = orderedChartAlternate S D ∧
      Function.Bijective (splittingProductPairing a) := by
  obtain ⟨a, ha, hUnique⟩ := curvilinearReducedChart_alternate_descends S hn
  exact ⟨a, ⟨ha, curvilinearReducedChart_alternate_pairing_bijective S hn a ha⟩,
    fun a' h ↦ hUnique a' h.1⟩

end QtSelection.Geometry.Column
