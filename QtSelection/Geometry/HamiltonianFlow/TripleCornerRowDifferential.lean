import QtSelection.Geometry.HamiltonianFlow.FerrersCornerRowDifferential
import QtSelection.Geometry.HamiltonianFlow.YFixedGraphRowObservables

/-!
# Row observables on the three lower corner factors

Taking the three products of row-coordinate observables distinguishes
their corner directions in the ambient affine chart.
-/

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

open Character MonomialChart.Atlas MonomialChart.Representable MonomialTangent Replication
  RowPolynomials TraceBridge

set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 4

private theorem rowLen_pos_of_rowIndex {μ : YoungDiagram} (i : Fin (μ.colLen 0)) :
    0 < μ.rowLen i :=
  YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)

variable {n m : ℕ} (L : FerrersIndex.{0} n) (R : FerrersIndex.{0} m)
variable (O : FerrersIndex.{0} (n + m))

local notation "𝒜" => TripleChartRing ℂ L R O
local notation "eL[" e "]" => AlgHom.comp e hilbertTripleChartLeft
local notation "eR[" e "]" => AlgHom.comp e hilbertTripleChartRight
local notation "eO[" e "]" => AlgHom.comp e hilbertTripleChartOutput
local notation "read" => tripleFerrersRowCoeffObservable L R O
local notation "d" => tripleFerrersRowDegree L R O
local notation "idx" => TripleFerrersRowIndex L R O

/-- All row observables of a triple distinguish ambient derivations whose
three restrictions belong to the corresponding horizontal corner sectors. -/
theorem tripleFerrersRowCoeffObservables_injOn_corner (p : 𝒜 →ₐ[ℂ] ℂ)
    (hL : (pointOfHom eL[p]).toOperators.ideal =
      (diagramIdeal ℂ L.down.val).map (namedPlaneEquiv ℂ).toRingHom)
    (hR : (pointOfHom eR[p]).toOperators.ideal =
      (diagramIdeal ℂ R.down.val).map (namedPlaneEquiv ℂ).toRingHom)
    (hO : (pointOfHom eO[p]).toOperators.ideal =
      (diagramIdeal ℂ O.down.val).map (namedPlaneEquiv ℂ).toRingHom) :
    Set.InjOn (fun v : PointDerivation p ↦ fun k : Σ i, Fin (d i) ↦ v (read k))
      {v | let a := tripleFerrersPointDerivationEquiv L R O p v
           namedDiagramChartDerivationEquiv L.down.val eL[p] hL a.1.1 ∈
             lowerSector ℂ L.down.val 1 0 ∧
           namedDiagramChartDerivationEquiv R.down.val eR[p] hR a.1.2 ∈
             lowerSector ℂ R.down.val 1 0 ∧
           namedDiagramChartDerivationEquiv O.down.val eO[p] hO a.2 ∈
             lowerSector ℂ O.down.val 1 0} := by
  intro v hv w hw h
  let τ := tripleFerrersPointDerivationEquiv L R O p
  obtain ⟨hvL, hvR, hvO⟩ := hv
  obtain ⟨hwL, hwR, hwO⟩ := hw
  have hL' : (τ v).1.1 = (τ w).1.1 := by
    apply ferrersRowCoeffObservables_injOn_corner L eL[p] hL hvL hwL
    funext i
    let k : Σ j : idx, Fin (d j) :=
      ⟨.inl i, ⟨L.down.val.rowLen i - 1, Nat.sub_lt (rowLen_pos_of_rowIndex i) Nat.one_pos⟩⟩
    exact congrFun h k
  have hR' : (τ v).1.2 = (τ w).1.2 := by
    apply ferrersRowCoeffObservables_injOn_corner R eR[p] hR hvR hwR
    funext i
    let k : Σ j : idx, Fin (d j) :=
      ⟨.inr (.inl i), ⟨R.down.val.rowLen i - 1, Nat.sub_lt (rowLen_pos_of_rowIndex i) Nat.one_pos⟩⟩
    exact congrFun h k
  have hO' : (τ v).2 = (τ w).2 := by
    apply ferrersRowCoeffObservables_injOn_corner O eO[p] hO hvO hwO
    funext i
    let k : Σ j : idx, Fin (d j) :=
      ⟨.inr (.inr i), ⟨O.down.val.rowLen i - 1, Nat.sub_lt (rowLen_pos_of_rowIndex i) Nat.one_pos⟩⟩
    exact congrFun h k
  exact τ.injective (Prod.ext (Prod.ext hL' hR') hO')

end QtSelection.Geometry.HamiltonianFlow
