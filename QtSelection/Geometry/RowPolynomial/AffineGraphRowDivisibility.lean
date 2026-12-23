import QtSelection.Geometry.RowPolynomial.ActualGraphPointQuotient
import QtSelection.Geometry.RowPolynomial.ProjectiveGraphRowDivisibility

/-!
# Horn row divisibilities at arbitrary affine graph points
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.RowPolynomials

open Character MonomialChart MonomialChart.Atlas MonomialChart.Representable

universe u

set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 4

attribute [local instance] tripleChartLeftAlgebra tripleChartMiddleAlgebra tripleChartOutputAlgebra
attribute [local instance] tripleChartLeft_isScalarTower tripleChartMiddle_isScalarTower
  tripleChartOutput_isScalarTower

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (F : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R] [Nontrivial R] [Algebra K R] [Algebra ℚ R]
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "A" => TripleChartRing K D E F
local notation "Q" => A ⧸ graphClosureChartIdeal K D E F A hn hm h
local notation "CD" => CoordinateRing K (ferrersWords D)
local notation "CE" => CoordinateRing K (ferrersWords E)
local notation "CF" => CoordinateRing K (ferrersWords F)

/-- Every affine graph point in a triple Ferrers chart, with three named
row ideals, satisfies the selected-row Horn divisibilities. -/
theorem affineHornRowDivisibilities_of_graphPoint
    [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
    [Flat (isospectralToHilbert K h)] (hSocle : punctualOrderedFiberSocleOne K)
    (e : A →ₐ[K] R) (z : Spec (CommRingCat.of R) ⟶ globalUnionGraphClosure K hn hm h)
    (hz : z ≫ (globalUnionGraphMap K hn hm h).imageι =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ chartTripleInclusion K D E F hn hm h)
    (left : RowPolynomials R (D.down.val.colLen 0))
    (right : RowPolynomials R (E.down.val.colLen 0))
    (output : RowPolynomials R (F.down.val.colLen 0))
    (hD : ∀ i, (left.polynomial i).natDegree = D.down.val.rowLen i)
    (hE : ∀ i, (right.polynomial i).natDegree = E.down.val.rowLen i)
    (hF : ∀ i, (output.polynomial i).natDegree = F.down.val.rowLen i)
    (hID : (homEquivChartIdeal (exponents := ferrersWords D)
      (e.comp (tripleChartLeftFactor K D E F))).val = left.namedIdeal)
    (hIE : (homEquivChartIdeal (exponents := ferrersWords E)
      (e.comp (tripleChartMiddleFactor K D E F))).val = right.namedIdeal)
    (hIF : (homEquivChartIdeal (exponents := ferrersWords F)
      (e.comp (tripleChartOutputFactor K D E F))).val = output.namedIdeal) :
    AffineHornRowDivisibilities left right output := by
  let pD : CD →ₐ[K] R := e.comp (tripleChartLeftFactor K D E F)
  let pE : CE →ₐ[K] R := e.comp (tripleChartMiddleFactor K D E F)
  let pF : CF →ₐ[K] R := e.comp (tripleChartOutputFactor K D E F)
  let : Algebra CD R := pD.toRingHom.toAlgebra
  let : Algebra CE R := pE.toRingHom.toAlgebra
  let : Algebra CF R := pF.toRingHom.toAlgebra
  let : IsScalarTower K CD R := IsScalarTower.of_algebraMap_eq fun c ↦ (pD.commutes c).symm
  let : IsScalarTower K CE R := IsScalarTower.of_algebraMap_eq fun c ↦ (pE.commutes c).symm
  let : IsScalarTower K CF R := IsScalarTower.of_algebraMap_eq fun c ↦ (pF.commutes c).symm
  let q : Q →+* R := Ideal.Quotient.lift _ e.toRingHom (fun a ha ↦
    graphClosureChartIdeal_le_ker_of_graphPoint K D E F hn hm h e z hz ha)
  have hOpen : IsOpenImmersion (hilbertChartTriple K D E F A hn hm h) :=
    (hilbertChartTriple_eq_chartTripleInclusion K D E F hn hm h).symm ▸ inferInstanceAs
      (IsOpenImmersion (chartTripleInclusion K D E F hn hm h))
  exact affineHornRowDivisibilities_on_graph_of_flat_of_socle K D E F A R hn hm h hOpen hSocle q
    rfl rfl rfl left right output hD hE hF hID hIE hIF

end QtSelection.Geometry.RowPolynomials
