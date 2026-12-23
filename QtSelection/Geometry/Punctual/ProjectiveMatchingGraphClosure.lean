import QtSelection.Geometry.Punctual.GraphMatchingChartSections
import QtSelection.Geometry.Punctual.LocalizedSignGraphClosure
import QtSelection.Geometry.Punctual.MatchingSignLocalization
import QtSelection.Geometry.Punctual.ProjectiveMatchingFrame

/-!
# The graph closure ideal from projective ordered input algebras
-/

noncomputable section

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Character QuadraticChart AffineFamily

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "I" => orderedChartMatchingIdeal K D E L R
local notation "c" => hilbertChartTriple K D E L R hn hm h
local notation "U" => A ⊗[R] B
local notation "D₀" => CoordinateRing K (ferrersWords D)
local notation "E₀" => CoordinateRing K (ferrersWords E)
local notation "L₀" => CoordinateRing K (ferrersWords L)
local notation "F" => (chartAffineFamily (IsScalarTower.toAlgHom K D₀ R) (by simp) : AffineFamily PlaneVar R n)
local notation "G" => (chartAffineFamily (IsScalarTower.toAlgHom K E₀ R) (by simp) : AffineFamily PlaneVar R m)
local notation "H" => (chartAffineFamily (IsScalarTower.toAlgHom K L₀ R) (by simp) : AffineFamily PlaneVar R (n + m))
local notation "JΓ" => graphClosureChartIdeal K D E L R hn hm h
set_option hygiene true

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R] [Algebra K R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]

local instance projectiveMatchingGraphClosureInputRing : CommRing (A ⊗[R] B) :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance

/-- The two descended determinant functionals cut out the actual graph
on each disjoint principal open of the Hilbert chart triple. -/
theorem orderedChartProjectedMatchingIdeal_disjointBasic_graphKernel_of_tensorAlternates
    (cOpen : IsOpenImmersion c) (hSocle : punctualOrderedFiberSocleOne K)
    {a : reducedOrderedChartRing K D →ₗ[D₀] D₀} {b : reducedOrderedChartRing K E →ₗ[E₀] E₀}
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D)
    (hb : b.comp (orderedChartTautologicalQuotientAlgHom K E hm).toLinearMap = orderedChartAlternate K E)
    (s : DisjointBasic F G) :
    (globalUnionGraphMap K hn hm h).ker.comap (principalMap s.val ≫ c) =
      Scheme.IdealSheafData.ofIdealTop
        (((SignIdeal.projectedIdeal (R := R) («A» := U)
            (SignIdeal.tensorProjection (Module.Dual.baseChange R a) (Module.Dual.baseChange R b)) I).map
            (algebraMap R (Localization.Away s.val))).map
          (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away s.val))).inv.hom) := by
  have hc : c = familyTriplePoint (S := K) hn hm h F G H :=
    hilbertChartTriple_eq_familyTriplePoint K D E L R hn hm h
  let : IsOpenImmersion (familyTriplePoint (S := K) hn hm h F G H) := hc ▸ cOpen
  rw [hc]
  apply orderedChartProjectedMatchingIdeal_disjointBasic_graphKernel_of_disjointGraphIdeal K D E L R hn hm h s
  intro S F₁ G₁ H₁ hCoprime
  rw [orderedInputLocalizedProjection_tensorAlternates]
  let : Module.Finite S (orderedChartFiberRing K D S) := orderedChartFiberRing_finite K D S hn
  let : Module.Finite S (orderedChartFiberRing K E S) := orderedChartFiberRing_finite K E S hm
  let : Module.Projective S (orderedChartFiberRing K D S) := orderedChartFiberRing_projective_of_flat_of_socle K D S hn
  let : Module.Projective S (orderedChartFiberRing K E S) := orderedChartFiberRing_projective_of_flat_of_socle K E S hm
  exact orderedChartProjectedMatchingIdeal_eq_disjointGraphIdeal_of_finiteProjective K D E L S hn hm
    (orderedChartMatching_tensorAlternates_isPerfect K D E S hn hm hSocle ha hb) hCoprime

variable [Flat (isospectralToHilbert K h)]

/-- Under the flatness and punctual socle hypotheses, the actual graph closure ideal is the sign
projection of the ordered matching ideal by the two descended determinants. -/
theorem graphClosureChartIdeal_eq_projectedMatchingIdeal_of_tensorAlternates
    (cOpen : IsOpenImmersion c) (hSocle : punctualOrderedFiberSocleOne K)
    {a : reducedOrderedChartRing K D →ₗ[D₀] D₀} {b : reducedOrderedChartRing K E →ₗ[E₀] E₀}
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D)
    (hb : b.comp (orderedChartTautologicalQuotientAlgHom K E hm).toLinearMap = orderedChartAlternate K E) :
    JΓ = SignIdeal.projectedIdeal (R := R) («A» := U)
      (SignIdeal.tensorProjection (Module.Dual.baseChange R a) (Module.Dual.baseChange R b)) I := by
  let p := SignIdeal.tensorProjection (Module.Dual.baseChange R a) (Module.Dual.baseChange R b)
  let J := SignIdeal.projectedIdeal (R := R) («A» := U) p I
  obtain ⟨ℓ, hℓ, hStable⟩ := orderedChartMatching_exists_normalizedSignFrame K D hn R E L hm a b ha hb
  have hGraph := graphClosure_chart_ideal_eq_projectedMatchingIdeal_of_disjointLocalizations K D E L R hn hm h
    cOpen (ℓ := ℓ) hℓ hStable
    (orderedChartProjectedMatchingIdeal_disjointBasic_graphKernel_of_tensorAlternates K D E L R hn hm h
      cOpen hSocle ha hb)
  ext x
  let ε := (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
  change ε x ∈ (graphClosureChartIdealSheaf K D E L R hn hm h).ideal ⟨⊤, isAffineOpen_top _⟩ ↔ x ∈ J
  rw [hGraph]
  exact mem_map_ringEquiv_iff ε J x

/-- The actual tensor alternation presentation of the graph closure ideal
holds over arbitrary affine Hilbert chart coefficient algebras. -/
theorem graphClosureChartIdeal_exists_tensorAlternation_of_flat_of_socle
    (cOpen : IsOpenImmersion c) (hSocle : punctualOrderedFiberSocleOne K) :
    ∃ (a : reducedOrderedChartRing K D →ₗ[D₀] D₀) (b : reducedOrderedChartRing K E →ₗ[E₀] E₀),
      a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D ∧
      b.comp (orderedChartTautologicalQuotientAlgHom K E hm).toLinearMap = orderedChartAlternate K E ∧
      JΓ = SignIdeal.projectedIdeal (R := R) («A» := U)
        (SignIdeal.tensorProjection (Module.Dual.baseChange R a) (Module.Dual.baseChange R b)) I := by
  obtain ⟨a, ⟨ha, _⟩, _⟩ := reducedOrderedChart_existsUnique_perfect_alternate_of_flat_of_socle K D hn hSocle
  obtain ⟨b, ⟨hb, _⟩, _⟩ := reducedOrderedChart_existsUnique_perfect_alternate_of_flat_of_socle K E hm hSocle
  exact ⟨a, b, ha, hb, graphClosureChartIdeal_eq_projectedMatchingIdeal_of_tensorAlternates K D E L R hn hm h
    cOpen hSocle ha hb⟩

end QtSelection.Geometry.MonomialChart.Atlas
