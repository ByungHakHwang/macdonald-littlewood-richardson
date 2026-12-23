import QtSelection.Geometry.RowPolynomial.ParticleFiberSquarefree
import QtSelection.Geometry.RowPolynomial.Shifted

/-!
# Descent of particle divisibility from a split coefficient field

The monic denominator permits descent of the divisibility through any
injective coefficient map. Flatness of the original ordered chart algebra
supplies the injection into the ordered chart over the new field.
-/

open scoped Polynomial TensorProduct

universe u

noncomputable section

namespace QtSelection.Geometry.RowPolynomials

open MvPolynomial
open MonomialChart MonomialChart.Atlas MonomialChart.Representable

set_option quotPrecheck false
set_option hygiene false
local notation "ChartRing" => CoordinateRing S (ferrersWords D)
local notation "ReducedRing" => reducedOrderedChartRing S D
local notation "Orig" => orderedChartFiberRing S D R
local notation "Split" => orderedChartFiberRing S D K
set_option hygiene true

variable (S R K : Type u) [CommRing S] [CommRing R] [Field K] [IsAlgClosed K]
  [Algebra S R] [Algebra S K] [Algebra R K] [IsScalarTower S R K]
variable {height n : ℕ} (D : FerrersIndex.{u} n)
variable [Algebra (CoordinateRing S (ferrersWords D)) R]
  [Algebra (CoordinateRing S (ferrersWords D)) K]
  [IsScalarTower S (CoordinateRing S (ferrersWords D)) R]
  [IsScalarTower S (CoordinateRing S (ferrersWords D)) K]
  [IsScalarTower (CoordinateRing S (ferrersWords D)) R K]

/-- If the actual ordered chart is flat over the row coefficient ring, a
squarefree specialization into an algebraically closed extension field
proves the particle polynomial divisibility over the original ring. -/
theorem orderedChartFiber_dvd_particleNumerator_of_flat_of_squarefree_extension
    [Module.Flat R Orig] (hi : Function.Injective (algebraMap R K))
    (rows : RowPolynomials R height) (hn : 0 < n)
    (hI : (homEquivChartIdeal (IsScalarTower.toAlgHom S ChartRing R)).val = rows.namedIdeal)
    (hs : Squarefree ((rows.polynomial 0).map (algebraMap R K)))
    {m : ℕ} (label : Fin m ↪ OrderedLabel.{u} n) (μ : YoungDiagram) :
    (∏ i : Fin m, (Polynomial.X -
      Polynomial.C (orderedChartFiberCoordinate S D R (label i, false)))) ∣
      Polynomial.C (MvPolynomial.aeval
        (fun i ↦ orderedChartFiberCoordinate S D R (label i, true))
        (TauCeti.diagramSchurPoly m R μ)) *
        ∏ i : Fin m, (rows.polynomial (μ.betaNumber m i.val)).map (algebraMap R Orig) := by
  let f := IsScalarTower.toAlgHom S ChartRing R
  let fK := IsScalarTower.toAlgHom S ChartRing K
  let g := IsScalarTower.toAlgHom S R K
  have hfg : fK = g.comp f := by
    apply AlgHom.ext
    intro c
    exact IsScalarTower.algebraMap_apply ChartRing R K c
  obtain ⟨i, hi0⟩ := ferrersWords_hasOne hn D
  have hI_K : (homEquivChartIdeal fK).val = (rows.map (algebraMap R K)).namedIdeal := by
    rw [hfg, homEquivChartIdeal_comp g f hi0, hI, rows.namedIdeal_map]
    rfl
  have hdK := orderedChartFiber_dvd_particleNumerator_of_squarefree_first_row S
    (rows.map (algebraMap R K)) D hn hI_K hs label μ
  let E := Algebra.TensorProduct.cancelBaseChange ChartRing R R K ReducedRing
  let j : Orig →ₐ[R] Split := E.toAlgHom.comp Algebra.TensorProduct.includeRight
  have hj : Function.Injective j := by
    let hFaithful : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr hi
    exact E.injective.comp (Module.Flat.tensorProduct_mk_injective R Orig K)
  have hCoord (v : OrderedLabel.{u} n × Bool) :
      j (orderedChartFiberCoordinate S D R v) = orderedChartFiberCoordinate S D K v := by
    change E ((1 : K) ⊗ₜ[R] ((1 : R) ⊗ₜ[ChartRing]
      (Ideal.Quotient.mk _ (orderedChartPointHom S D (X v))))) =
      (1 : K) ⊗ₜ[ChartRing] (Ideal.Quotient.mk _ (orderedChartPointHom S D (X v)))
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
  have hCoeffs : j.toRingHom.comp (algebraMap R Orig) =
      (algebraMap K Split).comp (algebraMap R K) := by
    apply RingHom.ext
    intro a
    exact (j.commutes a).trans (IsScalarTower.algebraMap_apply R K Split a)
  let Y (i : Fin m) := orderedChartFiberCoordinate S D R (label i, true)
  let YK (i : Fin m) := orderedChartFiberCoordinate S D K (label i, true)
  have hSchur :
      j (MvPolynomial.aeval Y (TauCeti.diagramSchurPoly m R μ)) =
        MvPolynomial.aeval YK (TauCeti.diagramSchurPoly m K μ) := by
    change j.toRingHom (MvPolynomial.aeval Y (TauCeti.diagramSchurPoly m R μ)) = _
    rw [MvPolynomial.map_aeval, hCoeffs, ← MvPolynomial.eval₂Hom_map_hom,
      TauCeti.map_diagramSchurPoly]
    exact congrArg (fun v ↦ MvPolynomial.aeval v (TauCeti.diagramSchurPoly m K μ))
      (funext fun i ↦ hCoord (label i, true))
  have hRow (i : ℕ) :
      ((rows.polynomial i).map (algebraMap R Orig)).map j.toRingHom =
        ((rows.map (algebraMap R K)).polynomial i).map (algebraMap K Split) := by
    change _ = ((rows.polynomial i).map (algebraMap R K)).map (algebraMap K Split)
    rw [Polynomial.map_map, Polynomial.map_map, hCoeffs]
  apply (Polynomial.map_dvd_map j.toRingHom hj
    (Polynomial.monic_prod_X_sub_C (fun i : Fin m ↦
      orderedChartFiberCoordinate S D R (label i, false)) _)).mp
  simp only [Y, YK] at hSchur
  simp only [AlgHom.toRingHom_eq_coe] at hRow
  simpa only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hCoord, hSchur, hRow] using hdK

end QtSelection.Geometry.RowPolynomials
