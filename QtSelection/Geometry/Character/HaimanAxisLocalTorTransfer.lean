import QtSelection.Geometry.Column.MonomialAxisRegularity
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FlatCharts
import QtSelection.Geometry.Character.MonomialAxisTorNaturality
import QtSelection.Geometry.Character.TorFieldSchurHom
import QtSelection.Geometry.Character.HaimanAxisKoszulZeroHom

/-!
# The actual Haiman Schur test from regularity and local specialization
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory RingTheory.Sequence AlgebraicGeometry
open scoped TensorProduct TauCeti.DominanceOrder

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

private abbrev axisLabels (μ : YoungDiagram) := OrderedLabel.{0} μ.card
private abbrev index (μ : YoungDiagram) : FerrersIndex.{0} μ.card := diagramFerrersIndex μ

private theorem flat_isospectralTransport {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (e : m = n)
    (h : Flat (isospectralToHilbert QTField hm)) : Flat (isospectralToHilbert QTField hn) := by
  subst n
  exact h

private theorem equivariantHom_finrank_zero_iff {K G : Type} [Field K] [Group G]
    (V W : FDRep K G) : Module.finrank K (V ⟶ W) = 0 ↔
      (Representation.linHom V.ρ W.ρ).invariants = ⊥ := by
  let e := Representation.linHom.invariantsEquivFDRepHom V W
  rw [← e.finrank_eq, Module.finrank_zero_iff, Submodule.subsingleton_iff_eq_bot]

private abbrev residueAlgebra (R : Type) [CommRing R] [IsLocalRing R] :
    Algebra R (IsLocalRing.ResidueField R) := inferInstance

variable (μ : YoungDiagram)
local notation "K" => QTField
local notation "D" => index μ
local notation "C'" => CoordinateRing K (ferrersWords D)
local notation "T" => reducedOrderedChartRing K D
local notation "A" => monomialChartLocalRing K μ
local notation "B" => monomialOrderedLocalRing K μ
local notation "G" => Equiv.Perm (axisLabels μ)

local instance : Algebra A (IsLocalRing.ResidueField A) := residueAlgebra A
local instance localPointAlgebra : Algebra A K := monomialChartLocalPointAlgebra K μ
local instance localBaseAlgebra : Algebra K A := ((algebraMap C' A).comp (algebraMap K C')).toAlgebra
local instance : MonoidalCategory (ModuleCat A) := @ModuleCat.monoidalCategory A _

local instance : @IsScalarTower K A K (localBaseAlgebra μ).toSMul
    (localPointAlgebra μ).toSMul (inferInstance : Algebra K K).toSMul := by
  refine @IsScalarTower.of_algebraMap_eq K A K _ _ _ _ _ _ ?_
  intro k
  change k = monomialChartLocalPoint K μ (algebraMap C' A (algebraMap K C' k))
  exact ((monomialChartLocalPoint_algebraMap K μ (algebraMap K C' k)).trans
    ((monomialChartPoint K μ).commutes k)).symm

set_option maxHeartbeats 3000000 in
/-- In the two axis complexes every forbidden Schur homology test vanishes
once the original and transposed reduced ordered charts are flat. -/
theorem monomialAxisKoszulSchurHom_eq_zero_of_chartFlat [Module.Flat C' T]
    [Module.Flat (CoordinateRing K (ferrersWords (index μ.transpose)))
      (reducedOrderedChartRing K (index μ.transpose))]
    (hμ : 0 < μ.card) {N : ℕ} (hN : μ.card ≤ N) (axis : Bool) (p : ℕ) (q : μ.card.Partition)
    (hq : ¬(if axis then (μ.toPartition rfl).conjugate else μ.toPartition rfl) ≤ q) :
    Module.finrank K (monomialAxisKoszulSchurTestRepresentation μ hN q ⟶
      monomialAxisKoszulHomologyFDRep K μ hμ axis p) = 0 := by
  let U := monomialAxisKoszulSchurTestRepresentation μ hN q
  let V (r : ℕ) := monomialAxisKoszulHomologyFDRep K μ hμ axis r
  let _ : Module.Projective A B := monomialOrderedLocalRing_projective_of_chartFlat K μ hμ
  let _ : Module.Finite A (monomialAxisLocalQuotient K μ axis) := monomialAxisLocalQuotient_finite K μ hμ axis
  let _ : Invertible (Fintype.card G : A) := by
    have hK : IsUnit (Fintype.card G : K) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hA : IsUnit (Fintype.card G : A) := by simpa only [map_natCast] using hK.map (algebraMap K A)
    exact hA.invertible
  have hr : IsWeaklyRegular B (List.ofFn (monomialAxisLocalEquations K μ axis)) :=
    (monomialOrderedLocalAxisEquation_isRegular_of_flat K μ hμ axis).1
  let ρ := monomialAxisLocalQuotientRepresentation K μ hμ axis
  let j (r : ℕ) := monomialAxisLocalTorIso K μ axis hr r
  have h0 := (equivariantHom_finrank_zero_iff U (V 0)).mp
    (monomialAxisKoszulZeroSchurHom_eq_zero μ hμ hN axis q hq)
  let H (r : ℕ) : ModuleCat K := ModuleCat.of K ((monomialAxisKoszulComplex K μ axis).homology r)
  apply (equivariantHom_finrank_zero_iff U (V p)).mpr
  refine fieldLinHom_invariants_eq_bot_of_torZero_of_comp (R := A) («K» := K)
    («G» := G) (U := U) (M := monomialAxisLocalQuotient K μ axis) (VZ := H 0) (VP := H p)
    (monomialChartLocalResidueEquiv K μ).toLinearEquiv U.ρ ρ (V 0).ρ (V p).ρ p (j 0) (j p) ?_ ?_ h0
  · intro g
    have hg := (monomialAxisLocalTorComparisonAtLabel K μ hμ axis hr 0 g).property
    rw [monomialAxisLocalTorComparisonAtLabel_val] at hg
    exact hg
  · intro g
    have hg := (monomialAxisLocalTorComparisonAtLabel K μ hμ axis hr p g).property
    rw [monomialAxisLocalTorComparisonAtLabel_val] at hg
    exact hg

/-- If the original and transposed ordered charts are flat, then the Frobenius coordinates of the
actual monomial fibre are the modified Macdonald coordinates. -/
theorem monomialIsospectralFiberFrobeniusCoordinates_eq_modifiedMacdonaldCoords_of_chartFlat
    [Module.Flat C' T]
    [Module.Flat (CoordinateRing K (ferrersWords (index μ.transpose)))
      (reducedOrderedChartRing K (index μ.transpose))]
    (hμ : 0 < μ.card) {N : ℕ} (hN : μ.card ≤ N) :
    monomialIsospectralFiberFrobeniusCoordinates K μ hμ qParameter tParameter⁻¹ =
      modifiedMacdonaldCoords hN (μ.toPartition rfl) := by
  apply monomialIsospectralFiberFrobeniusCoordinates_eq_modifiedMacdonaldCoords_of_positiveAxisSchurHom_eq_zero μ hμ hN
  intro axis r _ _ q hq
  exact monomialAxisKoszulSchurHom_eq_zero_of_chartFlat μ hμ hN axis r q hq

/-- If the actual finite isospectral projection is flat, then the Frobenius coordinates of the
actual monomial fibre are the modified Macdonald coordinates. -/
theorem monomialIsospectralFiberFrobeniusCoordinates_eq_modifiedMacdonaldCoords_of_flat
    (hμ : 0 < μ.card) {N : ℕ} (hN : μ.card ≤ N) [Flat (isospectralToHilbert K hμ)] :
    monomialIsospectralFiberFrobeniusCoordinates K μ hμ qParameter tParameter⁻¹ =
      modifiedMacdonaldCoords hN (μ.toPartition rfl) := by
  let _ : Module.Flat C' T := reducedOrderedChartRing_flat_of_isospectralToHilbert_flat K hμ D
  have hμT : 0 < μ.transpose.card := by rwa [YoungDiagram.card_transpose]
  let _ : Flat (isospectralToHilbert K hμT) :=
    flat_isospectralTransport hμ hμT (YoungDiagram.card_transpose μ).symm inferInstance
  let _ : Module.Flat (CoordinateRing K (ferrersWords (index μ.transpose)))
      (reducedOrderedChartRing K (index μ.transpose)) :=
    reducedOrderedChartRing_flat_of_isospectralToHilbert_flat K hμT (index μ.transpose)
  exact monomialIsospectralFiberFrobeniusCoordinates_eq_modifiedMacdonaldCoords_of_chartFlat μ hμ hN

end QtSelection.Geometry.Character
