import QtSelection.Geometry.Column.SplittingCurvilinearRelations
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalChartAlternation
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Alternation on the successive-root monomials

An exponent vector bounded by a permutation of `0, …, n-1` has repeated
exponents unless it attains every bound. On a column chart, the tautological
basis consists of powers of the vertical coordinate, so the same test
computes the descended alternation on the ordered root monomials.
-/

noncomputable section

namespace QtSelection.Geometry.Column

variable {n : ℕ}

/-- Injectivity forces an exponent tuple bounded by a permutation to attain all its bounds. -/
theorem eq_of_exponents_le_perm (e : Fin n → ℕ) (τ : Equiv.Perm (Fin n))
    (hb : ∀ i, e i ≤ (τ i).val) (he : Function.Injective e) :
    ∀ i, e i = (τ i).val := by
  let f (i : Fin n) : Fin n := ⟨e i, (hb i).trans_lt (τ i).isLt⟩
  have hf : Function.Injective f := fun i j h ↦ he (congrArg Fin.val h)
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have hs : (∑ i, e i) = ∑ i, (τ i).val := by
    change (∑ i, (σ i).val) = ∑ i, (τ i).val
    exact (Equiv.sum_comp σ Fin.val).trans (Equiv.sum_comp τ Fin.val).symm
  intro i
  apply le_antisymm (hb i)
  by_contra! hi
  have hlt : (∑ j, e j) < ∑ j, (τ j).val :=
    Finset.sum_lt_sum (fun j _ ↦ hb j) ⟨i, Finset.mem_univ i, hi⟩
  exact hlt.ne hs

private theorem exists_exponents_eq_of_not_injective {e : Fin n → ℕ}
    (h : ¬Function.Injective e) : ∃ i j, e i = e j ∧ i ≠ j := by
  classical
  by_contra h'
  apply h
  intro i j hij
  by_contra hne
  exact h' ⟨i, j, hij, hne⟩

variable {R : Type*} [CommRing R]

section Column

open MonomialChart MonomialChart.Atlas MonomialChart.Representable
open QuadraticChart (Plane PlaneVar)

universe u

private abbrev columnIndexAt (_ : Type u) (n : ℕ) : FerrersIndex.{u} n := curvilinearColumnIndex n

variable (S : Type u) [CommRing S] (hn : 0 < n)

local notation "D" => columnIndexAt S n
local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing S D
local notation "TautIdeal" => orderedChartTautologicalIdeal S D
local notation "Taut" => Plane (R := Chart) ⧸ TautIdeal

/-- The permutation which lists the column basis in a prescribed order of its powers. -/
def curvilinearExponentPermutation (_ : Type u) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (OrderedLabel.{u} n) :=
  Equiv.ulift.trans (τ.trans (curvilinearColumnOrdering n).symm)

theorem curvilinearExponentSign_isUnit (τ : Equiv.Perm (Fin n)) :
    IsUnit (Equiv.Perm.sign (curvilinearExponentPermutation S τ) • (1 : Chart)) := by
  rw [Units.smul_def, zsmul_eq_mul, mul_one]
  exact (Equiv.Perm.sign (curvilinearExponentPermutation S τ)).isUnit.map (Int.castRingHom Chart)

private def tautologicalY : Taut := Ideal.Quotient.mk TautIdeal (MvPolynomial.X PlaneVar.y)

private theorem columnBasis_apply (i : OrderedLabel.{u} n) :
    orderedChartTautologicalBasis S D i = tautologicalY S (n := n) ^ (curvilinearColumnOrdering n i).val := by
  let E : OrderedLabel.{u} n ≃ Fin n := curvilinearColumnOrdering n
  have hWords : ferrersWords D = curvilinearWords E := ferrersWords_curvilinearColumn.{u} n
  have hw : word (R := Chart) (ferrersWords D i) =
      MvPolynomial.X PlaneVar.y ^ (E i).val := by
    calc
      _ = word (R := Chart) (curvilinearWords E i) :=
        congrArg (fun w : OrderedLabel.{u} n → ℕ × ℕ ↦ word (R := Chart) (w i)) hWords
      _ = _ := by simp only [curvilinearWords, word, pow_zero, one_mul]
  let I : ChartIdeal Chart (ferrersWords D) := homEquivChartIdeal (AlgHom.id S Chart)
  change I.basis i = _
  rw [I.basis_apply]
  exact (congrArg (Ideal.Quotient.mk TautIdeal) hw).trans (map_pow (Ideal.Quotient.mk TautIdeal) _ _)

private theorem tautologicalY_to_ordered (i : OrderedLabel.{u} n) :
    orderedChartTautologicalQuotientAlgHom S D hn
      (orderedChartLabelledInclusion S D i (tautologicalY S (n := n))) =
      curvilinearReducedChartCoordinate S i true := by
  rw [tautologicalY, orderedChartLabelledInclusion_mk]
  change orderedChartTautologicalQuotient S D hn (Ideal.Quotient.mk _ _) = _
  rw [orderedChartLabelRename, MvPolynomial.rename_X, orderedChartTautologicalQuotient_mk,
    orderedChartPolynomialEval, MvPolynomial.eval₂Hom_X']
  rfl

/-- On the actual curvilinear chart, alternation annihilates every bounded
root monomial except the top one, where it gives the signed basis permutation. -/
theorem curvilinearReducedChart_alternate_rootPowers (a : Reduced →ₗ[Chart] Chart)
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom S D hn).toLinearMap = orderedChartAlternate S D)
    (e : Fin n → ℕ) (τ : Equiv.Perm (Fin n)) (hb : ∀ i, e i ≤ (τ i).val) :
    a (∏ i : OrderedLabel.{u} n, curvilinearReducedChartCoordinate S i true ^ e i.down) =
      if ∀ i, e i = (τ i).val then
        Equiv.Perm.sign (curvilinearExponentPermutation S τ) • (1 : Chart) else 0 := by
  classical
  let v (i : OrderedLabel.{u} n) : Taut := tautologicalY S (n := n) ^ e i.down
  let b := orderedChartTautologicalBasis S D
  let q := orderedChartTautologicalQuotientAlgHom S D hn
  have hq : q (∏ i, orderedChartLabelledInclusion S D i (v i)) =
      ∏ i : OrderedLabel.{u} n, curvilinearReducedChartCoordinate S i true ^ e i.down := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp only [v, map_pow, q, tautologicalY_to_ordered]
  have hAlt : a (∏ i : OrderedLabel.{u} n, curvilinearReducedChartCoordinate S i true ^ e i.down) =
      b.det v := by
    rw [← hq]
    exact (DFunLike.congr_fun ha _).trans (orderedChartAlternate_product S D v)
  rw [hAlt]
  split_ifs with h
  · let σ := curvilinearExponentPermutation S τ
    have hv : v = b ∘ σ := by
      funext i
      change tautologicalY S (n := n) ^ e i.down = orderedChartTautologicalBasis S D (σ i)
      rw [h, columnBasis_apply]
      congr 1
      exact congrArg Fin.val ((curvilinearColumnOrdering.{u} n).apply_symm_apply (τ i.down)).symm
    rw [hv, b.det.map_perm, Module.Basis.det_self]
  · have he : ¬Function.Injective e := fun he ↦ h (eq_of_exponents_le_perm e τ hb he)
    obtain ⟨i, j, hij, hne⟩ := exists_exponents_eq_of_not_injective he
    exact b.det.map_eq_zero_of_eq v (i := (⟨i⟩ : OrderedLabel.{u} n))
      (j := (⟨j⟩ : OrderedLabel.{u} n)) (congrArg (tautologicalY S (n := n) ^ ·) hij)
      (fun h ↦ hne (congrArg ULift.down h))

/-- The same alternation formula with the roots indexed by `Fin n`. -/
theorem curvilinearReducedChart_alternate_rootPowers_fin (a : Reduced →ₗ[Chart] Chart)
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom S D hn).toLinearMap = orderedChartAlternate S D)
    (e : Fin n → ℕ) (τ : Equiv.Perm (Fin n)) (hb : ∀ i, e i ≤ (τ i).val) :
    a (∏ i : Fin n, curvilinearReducedChartCoordinate S (⟨i⟩ : OrderedLabel.{u} n) true ^ e i) =
      if ∀ i, e i = (τ i).val then
        Equiv.Perm.sign (curvilinearExponentPermutation S τ) • (1 : Chart) else 0 := by
  have hProd := (Equiv.ulift : OrderedLabel.{u} n ≃ Fin n).prod_comp
    (fun i : Fin n ↦ curvilinearReducedChartCoordinate S (⟨i⟩ : OrderedLabel.{u} n) true ^ e i)
  rw [← hProd]
  exact curvilinearReducedChart_alternate_rootPowers S hn a ha e τ hb

end Column

end QtSelection.Geometry.Column
