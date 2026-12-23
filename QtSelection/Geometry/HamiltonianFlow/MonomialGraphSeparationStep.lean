import QtSelection.Geometry.HamiltonianFlow.MonomialGraphRowCentres
import QtSelection.Geometry.HamiltonianFlow.ShiftedMonomialGraphSmoothness
import QtSelection.Geometry.HamiltonianFlow.UnionGraphHamiltonianConormal
import QtSelection.Geometry.RowPolynomial.RowHornSupport

/-!
# The actual geometric step of the multiplicity-one smoothness induction
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.HamiltonianFlow

open Character MonomialChart MonomialChart.Atlas MonomialChart.Representable Replication
open RowPolynomials TraceBridge QtSelection.LR.Horn

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 1024

private theorem specMap_default_eq_rationalPrime
    {A : Type} [CommRing A] [Algebra ℂ A] (u : A →ₐ[ℂ] ℂ) :
    Spec.map (CommRingCat.ofHom u.toRingHom) (default : PrimeSpectrum ℂ) = rationalPrime u := by
  change PrimeSpectrum.comap u.toRingHom (default : PrimeSpectrum ℂ) = rationalPrime u
  rw [show (default : PrimeSpectrum ℂ) = ⊥ from Subsingleton.elim _ _]
  rfl

variable (T : DiagramTriple) (hL : 0 < T.left.card) (hR : 0 < T.right.card)
variable (h : T.output.card = T.left.card + T.right.card)

private abbrev graphSizes : GraphDiagramSizes T.diagram T.left.card T.right.card :=
  ⟨rfl, rfl, h⟩

local notation "hs" => graphSizes T h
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

/-- For a monomial chart with a transverse Hamiltonian velocity, the Horn
row divisibilities at vertically fixed graph points suffice for the actual
geometric separation step. Their full test gives the total row product, and
bounded-length Horn sufficiency gives local positivity. The separated
smoothness implication is supplied by the finite union of the translated
local graph closures. -/
theorem monomialSeparationStep_of_chartVelocity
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
    (hDiv : ∀ (u : (𝒜 ⧸ I) →ₐ[ℂ] ℂ) (hu : YFixedGraphPoint D E F u),
      let û := u.comp (Ideal.Quotient.mkₐ ℂ I)
      AffineHornRowDivisibilities (fixedTripleRowsLeft D E F û hu)
        (fixedTripleRowsRight D E F û hu) (fixedTripleRowsOutput D E F û hu)) :
    MonomialSeparationStep T hL hR h := by
  have hMonomialCentres (p : 𝒜 →ₐ[ℂ] ℂ) (hp : p = monomialTripleChartPoint ℂ T.diagram hs)
      (hf : ∀ s : ℂˣ, ∀ a, p (scale s a) = p a) :
      tripleCentres (fixedTripleRowsLeft D E F p hf) (fixedTripleRowsRight D E F p hf)
        (fixedTripleRowsOutput D E F p hf) ⊆ {0} := by
    subst p
    exact monomialTripleRows_centres_subset_zero T.diagram hs hL hR hf
  have hInit := hMonomialCentres (e.comp (Ideal.Quotient.mkₐ ℂ I)) hMon he
  obtain ⟨e', he', hFlow, hMany⟩ :=
    exists_yFixedHamiltonian_separated_point_of_orthogonal D E F hL hR hsum I b hb hi hStable
      e he i hiDeg 0 hInit v hFixed hOrth hTrans
  let u := e'.comp (Ideal.Quotient.mkₐ ℂ I)
  let L := fixedTripleRowsLeft D E F u he'
  let R := fixedTripleRowsRight D E F u he'
  let O := fixedTripleRowsOutput D E F u he'
  have hLDeg : ∀ k, (L.polynomial k).natDegree = T.left.rowLen k := fun k ↦ by
    rw [← rowLen_degreeDiagram, fixedChartRows_degreeDiagram]
  have hRDeg : ∀ k, (R.polynomial k).natDegree = T.right.rowLen k := fun k ↦ by
    rw [← rowLen_degreeDiagram, fixedChartRows_degreeDiagram]
  have hODeg : ∀ k, (O.polynomial k).natDegree = T.output.rowLen k := fun k ↦ by
    rw [← rowLen_degreeDiagram, fixedChartRows_degreeDiagram]
  have hDiv' : AffineHornRowDivisibilities L R O := hDiv e' he'
  let S : SeparatedRowTriple T :=
    { heightL := T.left.colLen 0
      heightM := T.right.colLen 0
      heightN := T.output.colLen 0
      left := L
      right := R
      output := O
      degreesLeft := fixedChartRows_degreeDiagram D _ _
      degreesRight := fixedChartRows_degreeDiagram E _ _
      degreesOutput := fixedChartRows_degreeDiagram F _ _
      totalProduct := total_rowProduct_eq_of_affine_horn_row_dvd T.left T.right T.output h
        L R O hLDeg hRDeg hODeg hDiv'
      multiple := hMany
      localPositive := fun a _ ↦ coefficient_pos_localShape_of_affine_horn_row_dvd
        T.left T.right T.output h hCone L R O hLDeg hRDeg hODeg hDiv' a }
  let z₀ := Spec.map (CommRingCat.ofHom e.toRingHom) ≫ b
  let z₁ := Spec.map (CommRingCat.ofHom e'.toRingHom) ≫ b
  have hSpectral (q : (𝒜 ⧸ I) →ₐ[ℂ] ℂ) :
      (Spec.map (CommRingCat.ofHom q.toRingHom) ≫ b) ≫ j =
        Spec.map (CommRingCat.ofHom (q.comp (Ideal.Quotient.mkₐ ℂ I)).toRingHom) ≫ ambient := by
    rw [Category.assoc, hi, ← Category.assoc, ← Spec.map_comp]
    rfl
  refine ⟨S, z₀, z₁, ?_, ?_, ?_⟩
  · change (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ b) ≫ j =
      globalGraphMonomialPoint ℂ T.diagram hL hR hs
    rw [hSpectral e, hMon]
    exact monomialTripleChartPoint_factor ℂ T.diagram hs hL hR
  · change z₁ (default : PrimeSpectrum ℂ) ∈ (base).smoothLocus →
      z₀ (default : PrimeSpectrum ℂ) ∈ (base).smoothLocus
    simpa only [z₁, z₀, Scheme.Hom.comp_apply, specMap_default_eq_rationalPrime] using hFlow.mp
  · intro hLocal
    apply S.smooth_graphPoint_of_local hL hR h hLocal z₁
    change (Spec.map (CommRingCat.ofHom e'.toRingHom) ≫ b) ≫ j = _
    rw [hSpectral e', specMap_chartTripleInclusion, familyTriplePoint_eq_familyTripleToFerrers]
    congr 1
    · exact chartAffineFamily_eq_fixedChartRows D _ (tripleFixed_restrict_left D E F u he')
    · exact chartAffineFamily_eq_fixedChartRows E _ (tripleFixed_restrict_right D E F u he')
    · exact chartAffineFamily_eq_fixedChartRows F _ (tripleFixed_restrict_output D E F u he')

end QtSelection.Geometry.HamiltonianFlow
