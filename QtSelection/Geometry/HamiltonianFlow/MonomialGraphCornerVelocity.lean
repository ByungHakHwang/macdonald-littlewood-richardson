import QtSelection.Geometry.HamiltonianFlow.CornerHamiltonianDimension
import QtSelection.Geometry.HamiltonianFlow.ChartWedgeBidegree
import QtSelection.Geometry.HamiltonianFlow.MonomialGraphHamiltonianCoordinates

/-!
# A separating monomial Hamiltonian velocity from the corner codimension
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.HamiltonianFlow

open Character MonomialChart.Atlas MonomialTangent Replication TraceBridge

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
local notation "scale" => tripleChartScale ℂ L R O 1
local notation "ω[" e "]" => pointedExactWedgeForm e
  (tripleWedgeSign (K := ℂ) L R O) (tripleWedgeX (K := ℂ) L R O) (tripleWedgeY (K := ℂ) L R O)
local notation "degrees" => tripleFerrersRowDegree L R O
local notation "coords" => tripleFerrersRowCoeffObservable L R O
local notation "T" => DiagramTangentFamily ℂ D
local notation "L₀" => tangentFamilySector ℂ D (-1) 0
local notation "U₀" => tangentFamilySector ℂ D 0 (-1)

set_option maxHeartbeats 450000 in
/-- A codimension of at least two in the upper corner gives a vertically
fixed Hamiltonian velocity orthogonal to the graph tangent and transverse
to the common-translation line of the actual row chart. -/
theorem exists_monomialGraphHamiltonianVelocity_of_cornerCodim
    (I : Ideal 𝒜) (b : Spec (CommRingCat.of (𝒜 ⧸ I)) ⟶ Y) [IsOpenImmersion b]
    (hb : b ≫ base = Spec.algebraMap ℂ (𝒜 ⧸ I))
    (hi : b ≫ j = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ ambient)
    (e : (𝒜 ⧸ I) →ₐ[ℂ] ℂ)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ b ≫ j =
      globalGraphMonomialPoint ℂ D hn hm hs)
    (heTorus : ∀ s t : ℂˣ, (e.comp (Ideal.Quotient.mkₐ ℂ I)).comp
      (tripleChartScale ℂ L R O s t).toAlgHom = e.comp (Ideal.Quotient.mkₐ ℂ I))
    (hShape : D = fun
      | .left => L.down.val
      | .right => R.down.val
      | .output => O.down.val)
    (i : TripleFerrersRowIndex L R O) (hiDeg : 0 < degrees i)
    (V : Submodule ℂ T) (hV : ∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts ℂ D hn hm hs φ)
    (hDim : Module.finrank ℂ (U₀ ⊓ V : Submodule ℂ T) + 1 < Module.finrank ℂ L₀) :
    let p := e.comp (Ideal.Quotient.mkₐ ℂ I)
    ∃ v : PointDerivation p,
      (∀ s a, v (scale s a) = v a) ∧
      (∀ w : PointDerivation p, (∀ a ∈ I, w a = 0) → ω[p] v w = 0) ∧
      (fun k ↦ v (coords k)) ∉
        LinearMap.range (fderiv ℂ (translatedRowCoefficients degrees) 0).toLinearMap := by
  let p := e.comp (Ideal.Quotient.mkₐ ℂ I)
  obtain ⟨hIL, hIR, hIO⟩ := monomialGraphChart_ideals_eq D L R O hn hm hs I b hb hi e he
  let τ₁ := tripleFerrersPointDerivationEquiv L R O p
  let τ₂ := pointTripleTangentEquiv ℂ D (p.comp hilbertTripleChartLeft)
    (p.comp hilbertTripleChartRight) (p.comp hilbertTripleChartOutput) hIL hIR hIO
  let τ := τ₁.trans τ₂
  have hSpec (v : PointDerivation p) :
      Spec.map (CommRingCat.ofHom (dualPointOfDerivation p v).toRingHom) ≫ ambient =
        globalGraphTangentFamilyPoint ℂ D hn hm hs (τ v) :=
    specMap_dualPoint_eq_globalGraphTangentFamilyPoint D L R O hn hm hs p hIL hIR hIO v
  have hRead := tripleFerrersRowCoeffObservables_injOn_diagramCorner L R O p D hIL hIR hIO hShape
  let obs : L₀ →ₗ[ℂ] RowCoefficientSpace degrees :=
    (LinearMap.pi fun k ↦ equationDifferential p (coords k)).comp
      (τ.symm.toLinearMap.comp (L₀).subtype)
  have hSector (x : L₀) : τ (τ.symm x.val) ∈ L₀ := by
    simpa only [τ.apply_symm_apply] using x.prop
  have hObs : Function.Injective obs := by
    intro x y hxy
    have heq := hRead (hSector x) (hSector y) hxy
    exact Subtype.ext (τ.symm.injective heq)
  let line := LinearMap.range (fderiv ℂ (translatedRowCoefficients degrees) 0).toLinearMap
  let A := line.comap obs
  have hA : Module.finrank ℂ A ≤ 1 := by
    rw [(Submodule.equivMapOfInjective obs hObs A).finrank_eq]
    exact (Submodule.finrank_mono (Submodule.map_comap_le obs line)).trans_eq
      (finrank_commonTranslate_tangentSpace degrees i hiDeg 0)
  have hPr (d : ℤ × ℤ) (x : T) (hx : x ∈ V) :
      tangentFamilyDegreeProject ℂ D d x ∈ V :=
    tangentFamilyDegreeProject_mem_of_scaleTangentFamily_stable ℂ D V
      (fun a b y hy => (hV _).mpr
        (GlobalGraphTangentLifts.torus ℂ hn hm D hs a b ((hV y).mp hy))) d hx
  let wedge := diagramChartWedge D L R O p τ
  have hWeight := diagramChartWedge_eq_zero_of_bidegree D L R O hn hm hs p τ hSpec heTorus
  obtain ⟨x, hxOrth, hxLine⟩ :=
    exists_lowerCorner_orthogonal_outside_line_of_weight ℂ D wedge hWeight V hPr hDim A hA
  let v := τ.symm x.val
  refine ⟨v, ?_, ?_, hxLine⟩
  · intro s a
    have hScale : scaleTangentFamily ℂ D 1 s⁻¹ (τ v) = τ v := by
      simpa only [one_zpow, zpow_zero, one_mul, Units.val_one, one_smul] using
        scaleTangentFamily_of_mem_sector ℂ D 1 s⁻¹ (d := (-1, 0)) (hSector x)
    have hAction := chartTangentEquiv_vertical D L R O hn hm hs p τ hSpec s (heTorus 1 s) v
    exact DFunLike.congr_fun (τ.injective (hAction.trans hScale)) a
  · intro w hw
    have hLift := (chartDerivation_lifts_iff D L R O hn hm hs I b hb hi e w (τ w) (hSpec w)).mp hw
    simpa only [wedge, diagramChartWedge_apply, τ.symm_apply_apply] using
      hxOrth (τ w) ((hV _).mpr hLift)

end QtSelection.Geometry.HamiltonianFlow
