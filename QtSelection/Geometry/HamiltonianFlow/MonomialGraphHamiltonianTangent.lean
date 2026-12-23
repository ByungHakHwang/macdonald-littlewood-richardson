import QtSelection.Geometry.Character.ChartScaleOrientation
import QtSelection.Geometry.HamiltonianFlow.MonomialCornerRowCoordinates
import QtSelection.Geometry.HamiltonianFlow.UnionGraphHamiltonianConormal

/-!
# Monomial Hamiltonian directions in the actual affine graph chart

The chart equivalence identifies dual-number points and intertwines the
chart torus action with inverse scaling at the monomial point.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.HamiltonianFlow

open Character MonomialChart.Atlas MonomialChart.Representable MonomialTangent Replication
  RowPolynomials TraceBridge

set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 1500000

variable {n m : ℕ} (D : Role → YoungDiagram)
variable (L : FerrersIndex.{0} n) (R : FerrersIndex.{0} m) (O : FerrersIndex.{0} (n + m))
variable (hn : 0 < n) (hm : 0 < m) (hs : GraphDiagramSizes D n m)

local notation "h" => Nat.add_pos_left hn m
local notation "𝒜" => TripleChartRing ℂ L R O
local notation "ambient" => chartTripleInclusion ℂ L R O hn hm h
local notation "scale" => tripleChartScale ℂ L R O
local notation "T" => DiagramTangentFamily ℂ D
local notation "eL[" e "]" => AlgHom.comp e hilbertTripleChartLeft
local notation "eR[" e "]" => AlgHom.comp e hilbertTripleChartRight
local notation "eO[" e "]" => AlgHom.comp e hilbertTripleChartOutput

/-- The dual-number point of a triple chart derivation is the ambient point
attached to its three diagram ideal tangent maps. -/
theorem specMap_dualPoint_eq_globalGraphTangentFamilyPoint
    (p : 𝒜 →ₐ[ℂ] ℂ)
    (hL : (pointOfHom eL[p]).toOperators.ideal =
      (diagramIdeal ℂ (D .left)).map (namedPlaneEquiv ℂ).toRingHom)
    (hR : (pointOfHom eR[p]).toOperators.ideal =
      (diagramIdeal ℂ (D .right)).map (namedPlaneEquiv ℂ).toRingHom)
    (hO : (pointOfHom eO[p]).toOperators.ideal =
      (diagramIdeal ℂ (D .output)).map (namedPlaneEquiv ℂ).toRingHom)
    (v : PointDerivation p) :
    let τ₁ := tripleFerrersPointDerivationEquiv L R O p
    let τ₂ := pointTripleTangentEquiv ℂ D eL[p] eR[p] eO[p] hL hR hO
    let τ := τ₁.trans τ₂
    Spec.map (CommRingCat.ofHom (dualPointOfDerivation p v).toRingHom) ≫ ambient =
      globalGraphTangentFamilyPoint ℂ D hn hm hs (τ v) := by
  intro τ₁ τ₂ τ
  let ψ := dualPointOfDerivation p v
  let td := τ₁ v
  have h₁ : ψ.comp hilbertTripleChartLeft = dualPointOfDerivation eL[p] td.1.1 := by
    apply AlgHom.ext
    intro a
    exact TrivSqZeroExt.ext rfl rfl
  have h₂ : ψ.comp hilbertTripleChartRight = dualPointOfDerivation eR[p] td.1.2 := by
    apply AlgHom.ext
    intro a
    exact TrivSqZeroExt.ext rfl rfl
  have h₃ : ψ.comp hilbertTripleChartOutput = dualPointOfDerivation eO[p] td.2 := by
    apply AlgHom.ext
    intro a
    exact TrivSqZeroExt.ext rfl rfl
  have hCard (i : ℕ) : Fintype.card (ULift.{0} (Fin i)) = i := by simp
  let A₁ := chartAffineFamily (ψ.comp hilbertTripleChartLeft) (hCard n)
  let A₂ := chartAffineFamily (ψ.comp hilbertTripleChartRight) (hCard m)
  let A₃ := chartAffineFamily (ψ.comp hilbertTripleChartOutput) (hCard (n + m))
  let B₁ : AffineFamily QuadraticChart.PlaneVar (DualNumber ℂ) n :=
    hs.1 ▸ namedTangentAffineFamily ℂ (D .left) (τ v .left)
  let B₂ : AffineFamily QuadraticChart.PlaneVar (DualNumber ℂ) m :=
    hs.2.1 ▸ namedTangentAffineFamily ℂ (D .right) (τ v .right)
  let B₃ : AffineFamily QuadraticChart.PlaneVar (DualNumber ℂ) (n + m) :=
    hs.2.2 ▸ namedTangentAffineFamily ℂ (D .output) (τ v .output)
  have hA₁ : A₁ = B₁ := (congrArg (fun a ↦ chartAffineFamily a (hCard n)) h₁).trans
    (chartAffineFamily_dualPointOfDerivation_eq_namedTangent (D .left) eL[p] hL td.1.1
      (hCard n) hs.1)
  have hA₂ : A₂ = B₂ := (congrArg (fun a ↦ chartAffineFamily a (hCard m)) h₂).trans
    (chartAffineFamily_dualPointOfDerivation_eq_namedTangent (D .right) eR[p] hR td.1.2
      (hCard m) hs.2.1)
  have hA₃ : A₃ = B₃ := (congrArg (fun a ↦ chartAffineFamily a (hCard (n + m))) h₃).trans
    (chartAffineFamily_dualPointOfDerivation_eq_namedTangent (D .output) eO[p] hO td.2
      (hCard (n + m)) hs.2.2)
  calc
    _ = familyTriplePoint hn hm h A₁ A₂ A₃ := specMap_chartTripleInclusion ℂ L R O hn hm h ψ
    _ = familyTriplePoint hn hm h B₁ B₂ B₃ := by rw [hA₁, hA₂, hA₃]
    _ = _ := familyTriplePoint_eq_familyTripleToFerrers ℂ hn hm B₁ B₂ B₃

/-- For an equivalence identifying the ambient dual-number points, the
chart action transports to scaling by the inverse parameters. -/
theorem chartTangentEquiv_torus
    (p : 𝒜 →ₐ[ℂ] ℂ) (τ : PointDerivation p ≃ₗ[ℂ] T)
    (hSpec : ∀ v, Spec.map (CommRingCat.ofHom (dualPointOfDerivation p v).toRingHom) ≫ ambient =
      globalGraphTangentFamilyPoint ℂ D hn hm hs (τ v))
    (s t : ℂˣ) (hp : p.comp (scale s t).toAlgHom = p) (v : PointDerivation p) :
    τ (fixedPointDerivationAction p (scale s t) hp v) = scaleTangentFamily ℂ D s⁻¹ t⁻¹ (τ v) := by
  let v' := fixedPointDerivationAction p (scale s t) hp v
  have hD :
      dualPointOfDerivation p v' = (dualPointOfDerivation p v).comp (scale s t).toAlgHom := by
    apply AlgHom.ext
    intro a
    exact TrivSqZeroExt.ext ((AlgHom.congr_fun hp a).symm) rfl
  apply globalGraphTangentFamilyPoint_injective ℂ D hn hm hs
  let c := Spec.map (CommRingCat.ofHom (scale s t).toRingHom)
  let u := Spec.map (CommRingCat.ofHom (dualPointOfDerivation p v).toRingHom)
  let g := coordinateChangeUnionAmbient hn hm (namedScalePlaneEquiv ℂ s⁻¹ t⁻¹)
  have hc : c ≫ ambient = ambient ≫ g := by
    simpa only [inv_inv, c, g] using
      chartTripleInclusion_torus_inverse_parameters ℂ L R O hn hm s⁻¹ t⁻¹
  have hu : Spec.map (CommRingCat.ofHom (dualPointOfDerivation p v').toRingHom) = u ≫ c :=
    (congrArg (fun d ↦ Spec.map (CommRingCat.ofHom d.toRingHom)) hD).trans
      (Spec.map_comp (CommRingCat.ofHom (scale s t).toRingHom)
        (CommRingCat.ofHom (dualPointOfDerivation p v).toRingHom))
  calc
    _ = Spec.map (CommRingCat.ofHom (dualPointOfDerivation p v').toRingHom) ≫ ambient :=
      (hSpec v').symm
    _ = u ≫ (c ≫ ambient) := (congrArg (· ≫ ambient) hu).trans (Category.assoc _ _ _)
    _ = u ≫ (ambient ≫ g) := congrArg (u ≫ ·) hc
    _ = globalGraphTangentFamilyPoint ℂ D hn hm hs (τ v) ≫ g :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (hSpec v))
    _ = _ := globalGraphTangentFamilyPoint_torus ℂ hn hm D hs s⁻¹ t⁻¹ (τ v)

/-- The vertical chart action transports to inverse vertical scaling on the
ideal tangents. -/
theorem chartTangentEquiv_vertical
    (p : 𝒜 →ₐ[ℂ] ℂ) (τ : PointDerivation p ≃ₗ[ℂ] T)
    (hSpec : ∀ v, Spec.map (CommRingCat.ofHom (dualPointOfDerivation p v).toRingHom) ≫ ambient =
      globalGraphTangentFamilyPoint ℂ D hn hm hs (τ v))
    (s : ℂˣ) (hp : p.comp (scale 1 s).toAlgHom = p) (v : PointDerivation p) :
    τ (fixedPointDerivationAction p (scale 1 s) hp v) = scaleTangentFamily ℂ D 1 s⁻¹ (τ v) := by
  simpa only [inv_one] using chartTangentEquiv_torus D L R O hn hm hs p τ hSpec 1 s hp v

end QtSelection.Geometry.HamiltonianFlow
