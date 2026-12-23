import QtSelection.Geometry.HamiltonianFlow.TripleCornerRowDifferential

/-!
# Row coordinates on the simultaneous monomial corner sector
-/

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

open Character MonomialChart.Atlas MonomialChart.Representable MonomialTangent Replication
  RowPolynomials TraceBridge

set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 4

variable {n m : ℕ} (L : FerrersIndex.{0} n) (R : FerrersIndex.{0} m)
variable (O : FerrersIndex.{0} (n + m))

local notation "𝒜" => TripleChartRing ℂ L R O
local notation "eL[" e "]" => AlgHom.comp e hilbertTripleChartLeft
local notation "eR[" e "]" => AlgHom.comp e hilbertTripleChartRight
local notation "eO[" e "]" => AlgHom.comp e hilbertTripleChartOutput
local notation "read" => tripleFerrersRowCoeffObservable L R O
local notation "deg" => tripleFerrersRowDegree L R O

set_option maxHeartbeats 450000 in
/-- The whole row coefficient differential is injective on the simultaneous
horizontal corner sector transported from the monomial ideals. -/
theorem tripleFerrersRowCoeffObservables_injOn_diagramCorner (p : 𝒜 →ₐ[ℂ] ℂ)
    (D : Role → YoungDiagram)
    (hL : (pointOfHom eL[p]).toOperators.ideal =
      (diagramIdeal ℂ (D .left)).map (namedPlaneEquiv ℂ).toRingHom)
    (hR : (pointOfHom eR[p]).toOperators.ideal =
      (diagramIdeal ℂ (D .right)).map (namedPlaneEquiv ℂ).toRingHom)
    (hO : (pointOfHom eO[p]).toOperators.ideal =
      (diagramIdeal ℂ (D .output)).map (namedPlaneEquiv ℂ).toRingHom)
    (hShape : D = fun
      | .left => L.down.val
      | .right => R.down.val
      | .output => O.down.val) :
    let τ := (tripleFerrersPointDerivationEquiv L R O p).trans
      (pointTripleTangentEquiv ℂ D eL[p] eR[p] eO[p] hL hR hO)
    Set.InjOn (fun v : PointDerivation p ↦ fun k : Σ i, Fin (deg i) ↦ v (read k))
      {v | τ v ∈ tangentFamilySector ℂ D (-1) 0} := by
  subst D
  apply (tripleFerrersRowCoeffObservables_injOn_corner L R O p hL hR hO).mono
  intro v hv
  let a := tripleFerrersPointDerivationEquiv L R O p v
  let D : Role → YoungDiagram := fun
    | .left => L.down.val
    | .right => R.down.val
    | .output => O.down.val
  let τ := pointTripleTangentEquiv ℂ D eL[p] eR[p] eO[p] hL hR hO
  change τ a ∈ tangentFamilySector ℂ D (-1) 0 at hv
  let h := (mem_tangentFamilySector ℂ D (-1) 0 (τ a)).mp hv
  change _ ∈ lowerSector ℂ L.down.val 1 0 ∧ _ ∈ lowerSector ℂ R.down.val 1 0 ∧
    _ ∈ lowerSector ℂ O.down.val 1 0
  rw [lowerSector_eq_homogeneousSector ℂ L.down.val 1 0,
    lowerSector_eq_homogeneousSector ℂ R.down.val 1 0,
    lowerSector_eq_homogeneousSector ℂ O.down.val 1 0]
  exact ⟨h .left, h .right, h .output⟩

end QtSelection.Geometry.HamiltonianFlow
