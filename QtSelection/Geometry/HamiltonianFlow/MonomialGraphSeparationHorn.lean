import QtSelection.Geometry.HamiltonianFlow.MonomialGraphSeparationStep
import QtSelection.Geometry.RowPolynomial.FixedGraphRowSupport

/-!
# Horn support for the geometric separation step
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.HamiltonianFlow

open Character MonomialChart MonomialChart.Atlas MonomialChart.Representable Replication
open RowPolynomials TraceBridge QtSelection.LR.Horn

set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 1024

variable (T : DiagramTriple) (hL : 0 < T.left.card) (hR : 0 < T.right.card)
variable (h : T.output.card = T.left.card + T.right.card)

private abbrev hornSeparationSizes : GraphDiagramSizes T.diagram T.left.card T.right.card :=
  ⟨rfl, rfl, h⟩

local notation "hs" => hornSeparationSizes T h
local notation "hsum" => Nat.add_pos_left hL T.right.card
local notation "D" => monomialFerrersIndexOfCard T.left (And.left hs)
local notation "E" => monomialFerrersIndexOfCard T.right (And.left (And.right hs))
local notation "F" => monomialFerrersIndexOfCard T.output (And.right (And.right hs))
local notation "𝒜" => TripleChartRing ℂ D E F
local notation "Y" => globalUnionGraphClosure ℂ hL hR hsum
local notation "base" => globalUnionGraphClosureToBase ℂ hL hR hsum
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap ℂ hL hR hsum)
local notation "ambient" => chartTripleInclusion ℂ D E F hL hR hsum
local notation "scale" => tripleChartScale ℂ D E F 1
local notation "degrees" => tripleFerrersRowDegree D E F
local notation "coords" => tripleFerrersRowCoeffObservable D E F

/-- Flat ordered fibres and the punctual socle theorem give the Horn row
divisibilities at the separated graph point. -/
theorem monomialSeparationStep_of_chartVelocity_of_flat_of_socle
    [Flat (isospectralToHilbert ℂ hL)] [Flat (isospectralToHilbert ℂ hR)]
    [Flat (isospectralToHilbert ℂ hsum)] (hSocle : punctualOrderedFiberSocleOne ℂ)
    (hCone : RessayreSufficiency (T.left.colLen 0) (T.right.colLen 0))
    (I : Ideal 𝒜) (b : Spec (CommRingCat.of (𝒜 ⧸ I)) ⟶ Y) [IsOpenImmersion b]
    (hb : b ≫ base = Spec.algebraMap ℂ (𝒜 ⧸ I))
    (hi : b ≫ j = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ ambient)
    (hStable : ∀ s : ℂˣ, Set.MapsTo (scale s) (I : Set 𝒜) I)
    (e : (𝒜 ⧸ I) →ₐ[ℂ] ℂ) (he : YFixedGraphPoint D E F e)
    (hMon : e.comp (Ideal.Quotient.mkₐ ℂ I) = monomialTripleChartPoint ℂ T.diagram hs)
    (i : TripleFerrersRowIndex D E F) (hiDeg : 0 < degrees i)
    (v : PointDerivation (e.comp (Ideal.Quotient.mkₐ ℂ I)))
    (hFixed : ∀ s a, v (scale s a) = v a)
    (hOrth : ∀ w : PointDerivation (e.comp (Ideal.Quotient.mkₐ ℂ I)),
      (∀ a ∈ I, w a = 0) →
      pointedExactWedgeForm (e.comp (Ideal.Quotient.mkₐ ℂ I))
        (tripleWedgeSign (K := ℂ) D E F) (tripleWedgeX (K := ℂ) D E F)
        (tripleWedgeY (K := ℂ) D E F) v w = 0)
    (hTrans : (fun k ↦ v (coords k)) ∉
      LinearMap.range (fderiv ℂ (translatedRowCoefficients degrees) 0).toLinearMap)
    : MonomialSeparationStep T hL hR h := by
  apply monomialSeparationStep_of_chartVelocity T hL hR h hCone I b hb hi hStable e he hMon
    i hiDeg v hFixed hOrth hTrans
  intro u hu
  let p := u.comp (Ideal.Quotient.mkₐ ℂ I)
  let z := Spec.map (CommRingCat.ofHom u.toRingHom) ≫ b
  have hz : z ≫ j = Spec.map (CommRingCat.ofHom p.toRingHom) ≫ ambient := by
    change (Spec.map (CommRingCat.ofHom u.toRingHom) ≫ b) ≫ j = _
    rw [Category.assoc, hi, ← Category.assoc, ← Spec.map_comp]
    rfl
  exact fixedGraphRows_hornDivisibilities D E F hL hR hsum hSocle p hu z hz

end QtSelection.Geometry.HamiltonianFlow
