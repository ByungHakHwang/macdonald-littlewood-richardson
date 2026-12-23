import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberAlternation

/-!
# Transition of the descended alternating functional

The signed orbit of an element is the alternating functional times the
Ferrers alternant. On an overlap, the ratio of the Ferrers alternants
therefore gives the inverse transition for the functional.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)
variable (T : Type u) [CommRing T] [Algebra (CoordinateRing S (ferrersWords D)) T]

local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing S D
local notation "Fiber" => orderedChartFiberRing S D T
local notation "quot" => orderedChartTautologicalQuotientAlgHom S D hn

/-- The image of the Ferrers alternant after a change of coefficients. -/
def affineOrderedChartFiberVandermonde : Fiber :=
  (1 : T) ⊗ₜ[Chart] reducedOrderedChartVandermonde S D hn

private theorem reducedOrderedChart_signedOrbit_eq
    (a : Reduced →ₗ[Chart] Chart) (ha : a.comp (quot).toLinearMap = orderedChartAlternate S D)
    (x : Reduced) :
    (∑ σ : Equiv.Perm (OrderedLabel.{u} n),
      (Equiv.Perm.sign σ : ℤ) • reducedOrderedChartRelabel S D σ x) =
        a x • reducedOrderedChartVandermonde S D hn := by
  obtain ⟨q, rfl⟩ := orderedChartTautologicalQuotient_surjective S D hn x
  let I := orderedChartTautologicalIdeal S D
  let p : labelledPlaneRing I (OrderedLabel.{u} n) := q
  let f : labelledPlaneRing I (OrderedLabel.{u} n) →ₐ[Chart] Reduced := quot
  have he (σ : Equiv.Perm (OrderedLabel.{u} n)) :
      reducedOrderedChartRelabel S D σ (f p) = f (labelledPlaneRelabel I σ p) :=
    (DFunLike.congr_fun (orderedChartTautologicalQuotientAlgHom_comp_relabel S D hn σ) q).symm
  change (∑ σ : Equiv.Perm (OrderedLabel.{u} n), (Equiv.Perm.sign σ : ℤ) •
      reducedOrderedChartRelabel S D σ (f p)) = a (f p) • reducedOrderedChartVandermonde S D hn
  let b := orderedChartTautologicalBasis S D
  have hp : a (f p) = labelledPlaneAlternate I b p := DFunLike.congr_fun ha q
  rw [hp]
  calc
    _ = f (labelledPlaneSignedOrbit I p) := by
      rw [labelledPlaneSignedOrbit_apply, map_sum]
      exact Finset.sum_congr rfl (fun σ _ ↦ by rw [he, Units.smul_def, map_zsmul])
    _ = _ := (congrArg f (labelledPlaneSignedOrbit_eq I b p)).trans (f.toLinearMap.map_smul _ _)

private def orderedChartFiberSignedOrbit : Fiber →ₗ[T] Fiber :=
  ∑ σ : Equiv.Perm (OrderedLabel.{u} n), (Equiv.Perm.sign σ : ℤ) •
    (orderedChartFiberRelabel S D T σ).toLinearMap

/-- The signed orbit identity persists after arbitrary extension of the
coefficient ring, including extensions where the alternant has a scalar
annihilator. -/
theorem orderedChartFiber_signedOrbit_eq
    (a : Reduced →ₗ[Chart] Chart) (ha : a.comp (quot).toLinearMap = orderedChartAlternate S D)
    (x : Fiber) :
    (∑ σ : Equiv.Perm (OrderedLabel.{u} n), (Equiv.Perm.sign σ : ℤ) •
      orderedChartFiberRelabel S D T σ x) =
        Module.Dual.baseChange T a x • affineOrderedChartFiberVandermonde S D hn T := by
  let v := affineOrderedChartFiberVandermonde S D hn T
  let i : Reduced →ₐ[Chart] Fiber := Algebra.TensorProduct.includeRight
  let m : T →ₗ[T] Fiber := LinearMap.id.smulRight v
  have he : orderedChartFiberSignedOrbit S D T =
      m.comp (Module.Dual.baseChange T a) := by
    apply (TensorProduct.isBaseChange Chart Reduced T).algHom_ext
    intro y
    change orderedChartFiberSignedOrbit S D T (i y) = m (Module.Dual.baseChange T a (i y))
    have haT : Module.Dual.baseChange T a (i y) = algebraMap Chart T (a y) := by
      change Module.Dual.baseChange T a ((1 : T) ⊗ₜ[Chart] y) = _
      rw [Module.Dual.baseChange_apply_tmul, Algebra.smul_def, mul_one]
    rw [haT]
    have hm : m (algebraMap Chart T (a y)) = i (a y • reducedOrderedChartVandermonde S D hn) := by
      change (algebraMap Chart T (a y)) • v = _
      exact (IsScalarTower.algebraMap_smul T (a y) v).trans
        ((i.toLinearMap.map_smul (a y) (reducedOrderedChartVandermonde S D hn)).symm)
    rw [hm, ← reducedOrderedChart_signedOrbit_eq S D hn a ha y, map_sum]
    simp only [orderedChartFiberSignedOrbit, LinearMap.sum_apply, LinearMap.smul_apply,
      AlgHom.toLinearMap_apply, map_zsmul]
    apply Finset.sum_congr rfl
    intro σ _
    have hσ : orderedChartFiberRelabel S D T σ ((1 : T) ⊗ₜ[Chart] y) =
        (1 : T) ⊗ₜ[Chart] reducedOrderedChartRelabel S D σ y := by
      rw [orderedChartFiberRelabel, reducedOrderedChartRelabelBaseChange,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    exact congrArg ((Equiv.Perm.sign σ : ℤ) • ·) hσ
  simpa only [orderedChartFiberSignedOrbit, LinearMap.sum_apply, LinearMap.smul_apply,
    AlgHom.toLinearMap_apply, m, LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.id_apply]
    using DFunLike.congr_fun he x

variable (E : FerrersIndex.{u} n) [Algebra (CoordinateRing S (ferrersWords E)) T]

/-- On a common coefficient ring, an equivariant comparison and the
alternant transition determine the transition of the dual generator. -/
theorem orderedChartFiberAlternate_transition
    (a : Reduced →ₗ[Chart] Chart) (ha : a.comp (quot).toLinearMap = orderedChartAlternate S D)
    (b : reducedOrderedChartRing S E →ₗ[CoordinateRing S (ferrersWords E)]
      CoordinateRing S (ferrersWords E))
    (hb : b.comp (orderedChartTautologicalQuotientAlgHom S E hn).toLinearMap = orderedChartAlternate S E)
    (e : orderedChartFiberRing S E T ≃ₗ[T] Fiber)
    (he : ∀ σ x, e (orderedChartFiberRelabel S E T σ x) = orderedChartFiberRelabel S D T σ (e x))
    (δ : T) (hδ : e (affineOrderedChartFiberVandermonde S E hn T) = δ • affineOrderedChartFiberVandermonde S D hn T)
    (hV : Function.Injective (fun r : T ↦ r • affineOrderedChartFiberVandermonde S D hn T)) :
    (Module.Dual.baseChange T a).comp e.toLinearMap = δ • Module.Dual.baseChange T b := by
  apply LinearMap.ext
  intro x
  change Module.Dual.baseChange T a (e x) = δ • Module.Dual.baseChange T b x
  apply hV
  calc
    _ = ∑ σ : Equiv.Perm (OrderedLabel.{u} n), (Equiv.Perm.sign σ : ℤ) •
        orderedChartFiberRelabel S D T σ (e x) := (orderedChartFiber_signedOrbit_eq S D hn T a ha _).symm
    _ = e (∑ σ : Equiv.Perm (OrderedLabel.{u} n), (Equiv.Perm.sign σ : ℤ) •
        orderedChartFiberRelabel S E T σ x) := by
      simp only [map_sum, map_zsmul, he]
    _ = _ := by
      rw [orderedChartFiber_signedOrbit_eq S E hn T b hb, map_smul, hδ, smul_smul, smul_eq_mul, mul_comm]

end QtSelection.Geometry.Character
