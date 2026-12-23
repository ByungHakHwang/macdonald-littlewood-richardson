import QtSelection.Geometry.HamiltonianFlow.AffineGraphQuotientTangent
import QtSelection.Geometry.HamiltonianFlow.MonomialGraphHamiltonianTangent

/-!
# Coordinates for Hamiltonian directions at a monomial graph point
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.HamiltonianFlow

open Character MonomialChart.Atlas MonomialChart.Representable MonomialTangent Replication
  RowPolynomials TraceBridge

set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 4

variable {n m : ℕ} (D : Role → YoungDiagram)
variable (L : FerrersIndex.{0} n) (R : FerrersIndex.{0} m) (O : FerrersIndex.{0} (n + m))
variable (hn : 0 < n) (hm : 0 < m) (hs : GraphDiagramSizes D n m)

local notation "h" => Nat.add_pos_left hn m
local notation "𝒜" => TripleChartRing ℂ L R O
local notation "Y" => globalUnionGraphClosure ℂ hn hm h
local notation "base" => globalUnionGraphClosureToBase ℂ hn hm h
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap ℂ hn hm h)
local notation "ambient" => chartTripleInclusion ℂ L R O hn hm h
local notation "T" => DiagramTangentFamily ℂ D
local notation "eL[" e "]" => AlgHom.comp e hilbertTripleChartLeft
local notation "eR[" e "]" => AlgHom.comp e hilbertTripleChartRight
local notation "eO[" e "]" => AlgHom.comp e hilbertTripleChartOutput

/-- An ambient chart tangent lifts to the actual graph exactly when it
vanishes on the ideal of the affine graph chart. -/
theorem chartDerivation_lifts_iff
    (I : Ideal 𝒜) (b : Spec (CommRingCat.of (𝒜 ⧸ I)) ⟶ Y) [IsOpenImmersion b]
    (hb : b ≫ base = Spec.algebraMap ℂ (𝒜 ⧸ I))
    (hi : b ≫ j = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ ambient)
    (e : (𝒜 ⧸ I) →ₐ[ℂ] ℂ)
    (v : PointDerivation (e.comp (Ideal.Quotient.mkₐ ℂ I)))
    (φ : T)
    (hSpec : Spec.map (CommRingCat.ofHom
      (dualPointOfDerivation (e.comp (Ideal.Quotient.mkₐ ℂ I)) v).toRingHom) ≫ ambient =
        globalGraphTangentFamilyPoint ℂ D hn hm hs φ) :
    (∀ a ∈ I, v a = 0) ↔ GlobalGraphTangentLifts ℂ D hn hm hs φ := by
  let q := Ideal.Quotient.mkₐ ℂ I
  let dv := Spec.map (CommRingCat.ofHom (dualPointOfDerivation (e.comp q) v).toRingHom)
  have hBase (p : Spec (CommRingCat.of (DualNumber ℂ)) ⟶ Y) (hp : p ≫ j = dv ≫ ambient) :
      p ≫ base = Spec.algebraMap ℂ (DualNumber ℂ) := by
    unfold globalUnionGraphClosureToBase
    rw [← Category.assoc, hp, hSpec, globalGraphTangentFamilyPoint,
      familyTripleToFerrers_snd_assoc, familyToFerrers_over_base]
  rw [← quotientDerivation_range_iff I e v]
  have hLift := pointDerivation_mem_range_iff_graphLift base j b ambient hb q hi e v hBase
  rw [hSpec] at hLift
  exact hLift

/-- The three ideals read from the chart point are the named monomial ideals. -/
theorem monomialGraphChart_ideals_eq
    (I : Ideal 𝒜) (b : Spec (CommRingCat.of (𝒜 ⧸ I)) ⟶ Y) [IsOpenImmersion b]
    (hb : b ≫ base = Spec.algebraMap ℂ (𝒜 ⧸ I))
    (hi : b ≫ j = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ ambient)
    (e : (𝒜 ⧸ I) →ₐ[ℂ] ℂ)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ b ≫ j =
      globalGraphMonomialPoint ℂ D hn hm hs) :
    let p := e.comp (Ideal.Quotient.mkₐ ℂ I)
    (pointOfHom eL[p]).toOperators.ideal =
      (diagramIdeal ℂ (D .left)).map (namedPlaneEquiv ℂ).toRingHom ∧
    (pointOfHom eR[p]).toOperators.ideal =
      (diagramIdeal ℂ (D .right)).map (namedPlaneEquiv ℂ).toRingHom ∧
    (pointOfHom eO[p]).toOperators.ideal =
      (diagramIdeal ℂ (D .output)).map (namedPlaneEquiv ℂ).toRingHom := by
  let q := Ideal.Quotient.mkₐ ℂ I
  let p := e.comp q
  let f := q.comp hilbertTripleChartLeft
  let g := q.comp hilbertTripleChartRight
  let k := q.comp hilbertTripleChartOutput
  have hChart : b ≫ j = familyTriplePoint (S := ℂ) hn hm h
      (chartAffineFamily f (by simp)) (chartAffineFamily g (by simp))
      (chartAffineFamily k (by simp)) := hi.trans (specMap_chartTripleInclusion ℂ L R O hn hm h q)
  obtain ⟨hL, hR, hO, _⟩ := exists_pointTripleTangentLiftCoordinates_at_chart ℂ D hn hm hs
    f g k b hChart hb e he
  exact ⟨hL, hR, hO⟩

end QtSelection.Geometry.HamiltonianFlow
