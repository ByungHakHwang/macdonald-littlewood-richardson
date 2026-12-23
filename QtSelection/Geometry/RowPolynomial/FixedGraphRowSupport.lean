import QtSelection.Geometry.HamiltonianFlow.YFixedGraphRows
import QtSelection.Geometry.RowPolynomial.ActualGraphPointQuotient
import QtSelection.Geometry.RowPolynomial.ProjectiveGraphRowDivisibility

/-!
# Local LR support of actual vertically fixed graph points
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.HamiltonianFlow

open Character MonomialChart MonomialChart.Atlas MonomialChart.Representable RowPolynomials
open QtSelection.LR.Horn

set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 4

attribute [local instance] tripleChartLeftAlgebra tripleChartMiddleAlgebra tripleChartOutputAlgebra
attribute [local instance] tripleChartLeft_isScalarTower tripleChartMiddle_isScalarTower
  tripleChartOutput_isScalarTower

variable {n m : ℕ} (D : FerrersIndex.{0} n) (E : FerrersIndex.{0} m)
  (F : FerrersIndex.{0} (n + m))
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "A" => TripleChartRing ℂ D E F
local notation "Q" => A ⧸ graphClosureChartIdeal ℂ D E F A hn hm h
local notation "CD" => CoordinateRing ℂ (ferrersWords D)
local notation "CE" => CoordinateRing ℂ (ferrersWords E)
local notation "CF" => CoordinateRing ℂ (ferrersWords F)

private theorem fixedChartRows_natDegree (k : ℕ) (T : FerrersIndex k)
    (p : CoordinateRing ℂ (ferrersWords T) →ₐ[ℂ] ℂ)
    (hp : ∀ t : ℂˣ, p.comp (chartScale ℂ (ferrersWords T) 1 t) = p) (i : ℕ) :
    ((fixedChartRows T p hp).polynomial i).natDegree = T.down.val.rowLen i := by
  rw [← rowLen_degreeDiagram, fixedChartRows_degreeDiagram]

private theorem chartIdeal_eq_fixedChartRows_namedIdeal (k : ℕ) (T : FerrersIndex k)
    (p : CoordinateRing ℂ (ferrersWords T) →ₐ[ℂ] ℂ)
    (hp : ∀ t : ℂˣ, p.comp (chartScale ℂ (ferrersWords T) 1 t) = p) :
    (homEquivChartIdeal (exponents := ferrersWords T) p).val = (fixedChartRows T p hp).namedIdeal :=
  congrArg AffineFamily.ideal (chartAffineFamily_eq_fixedChartRows T p hp)

/-- Every selected Horn row-product divisibility holds for the actual row
families of a vertically fixed affine graph point. -/
theorem fixedGraphRows_hornDivisibilities
    [Flat (isospectralToHilbert ℂ hn)] [Flat (isospectralToHilbert ℂ hm)]
    [Flat (isospectralToHilbert ℂ h)] (hSocle : punctualOrderedFiberSocleOne ℂ)
    (e : A →ₐ[ℂ] ℂ) (hf : ∀ t : ℂˣ, ∀ a, e (tripleChartScale ℂ D E F 1 t a) = e a)
    (z : Spec (CommRingCat.of ℂ) ⟶ globalUnionGraphClosure ℂ hn hm h)
    (hz : z ≫ (globalUnionGraphMap ℂ hn hm h).imageι =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ chartTripleInclusion ℂ D E F hn hm h) :
    AffineHornRowDivisibilities (fixedTripleRowsLeft D E F e hf)
      (fixedTripleRowsRight D E F e hf) (fixedTripleRowsOutput D E F e hf) := by
  let pD : CD →ₐ[ℂ] ℂ := e.comp hilbertTripleChartLeft
  let pE : CE →ₐ[ℂ] ℂ := e.comp hilbertTripleChartRight
  let pF : CF →ₐ[ℂ] ℂ := e.comp hilbertTripleChartOutput
  let : Algebra CD ℂ := pD.toRingHom.toAlgebra
  let : Algebra CE ℂ := pE.toRingHom.toAlgebra
  let : Algebra CF ℂ := pF.toRingHom.toAlgebra
  let : IsScalarTower ℂ CD ℂ := IsScalarTower.of_algebraMap_eq fun c ↦ (pD.commutes c).symm
  let : IsScalarTower ℂ CE ℂ := IsScalarTower.of_algebraMap_eq fun c ↦ (pE.commutes c).symm
  let : IsScalarTower ℂ CF ℂ := IsScalarTower.of_algebraMap_eq fun c ↦ (pF.commutes c).symm
  let q : Q →+* ℂ := Ideal.Quotient.lift _ e.toRingHom (fun a ha ↦
    graphClosureChartIdeal_le_ker_of_graphPoint ℂ D E F hn hm h e z hz ha)
  have hOpen : IsOpenImmersion (hilbertChartTriple ℂ D E F A hn hm h) :=
    (hilbertChartTriple_eq_chartTripleInclusion ℂ D E F hn hm h).symm ▸ inferInstanceAs
      (IsOpenImmersion (chartTripleInclusion ℂ D E F hn hm h))
  apply affineHornRowDivisibilities_on_graph_of_flat_of_socle ℂ D E F A ℂ hn hm h hOpen hSocle q
  · rfl
  · rfl
  · rfl
  · exact fixedChartRows_natDegree n D pD _
  · exact fixedChartRows_natDegree m E pE _
  · exact fixedChartRows_natDegree (n + m) F pF _
  · exact chartIdeal_eq_fixedChartRows_namedIdeal n D pD _
  · exact chartIdeal_eq_fixedChartRows_namedIdeal m E pE _
  · exact chartIdeal_eq_fixedChartRows_namedIdeal (n + m) F pF _

end QtSelection.Geometry.HamiltonianFlow
