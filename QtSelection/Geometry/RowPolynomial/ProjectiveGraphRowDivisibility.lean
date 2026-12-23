import QtSelection.Geometry.RowPolynomial.HornRowProductDivisibility
import QtSelection.Geometry.RowPolynomial.RowHornSupport
import QtSelection.Geometry.Punctual.ProjectiveGraphMatchingSurjection

/-!
# Horn row divisibilities on the affine graph closure

Finite projectivity of the input ordered chart algebras suffices for the
matching map. The monic first-row product gives a canonical localization for
the determinant extraction over any nontrivial coefficient ring.
-/

noncomputable section

open AlgebraicGeometry
open scoped Polynomial TensorProduct

namespace QtSelection.Geometry.RowPolynomials

open MonomialChart MonomialChart.Atlas MonomialChart.Representable

universe u

variable {n m : ℕ}
set_option quotPrecheck false
set_option hygiene false
local notation "CD" => CoordinateRing K (ferrersWords D)
local notation "CE" => CoordinateRing K (ferrersWords E)
local notation "CL" => CoordinateRing K (ferrersWords L)
local notation "Q" => P ⧸ graphClosureChartIdeal K D E L P hn hm h
set_option hygiene true

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (P R : Type u) [CommRing P] [CommRing R] [Nontrivial R]
  [Algebra K P] [Algebra K R] [Algebra ℚ R]

variable [Algebra (CoordinateRing K (ferrersWords D)) P]
  [Algebra (CoordinateRing K (ferrersWords E)) P]
  [Algebra (CoordinateRing K (ferrersWords L)) P]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) P]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) P]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) P]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords E)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]

variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

/-- With flatness and the punctual socle condition, an affine row triple of the
schematic union graph satisfies every Horn row-product divisibility. -/
theorem affineHornRowDivisibilities_on_graph_of_flat_of_socle
    [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
    [Flat (isospectralToHilbert K h)]
    (hOpen : IsOpenImmersion (hilbertChartTriple K D E L P hn hm h))
    (hSocle : Character.punctualOrderedFiberSocleOne K)
    (q : Q →+* R)
    (hqD : q.comp (algebraMap CD Q) = algebraMap CD R)
    (hqE : q.comp (algebraMap CE Q) = algebraMap CE R)
    (hqL : q.comp (algebraMap CL Q) = algebraMap CL R)
    (left : RowPolynomials R (D.down.val.colLen 0))
    (right : RowPolynomials R (E.down.val.colLen 0))
    (output : RowPolynomials R (L.down.val.colLen 0))
    (hD : ∀ i, (left.polynomial i).natDegree = D.down.val.rowLen i)
    (hE : ∀ i, (right.polynomial i).natDegree = E.down.val.rowLen i)
    (hL : ∀ i, (output.polynomial i).natDegree = L.down.val.rowLen i)
    (hID : (homEquivChartIdeal (exponents := ferrersWords D)
      (IsScalarTower.toAlgHom K CD R)).val = left.namedIdeal)
    (hIE : (homEquivChartIdeal (exponents := ferrersWords E)
      (IsScalarTower.toAlgHom K CE R)).val = right.namedIdeal)
    (hIL : (homEquivChartIdeal (exponents := ferrersWords L)
      (IsScalarTower.toAlgHom K CL R)).val = output.namedIdeal) :
    AffineHornRowDivisibilities left right output := by
  obtain ⟨f₀, _, hf₀⟩ :=
    graphClosureChart_exists_surjective_orderedMap_of_projective_of_socle K D E L P hn hm h
      hOpen hSocle
  let : Algebra Q R := q.toAlgebra
  let : IsScalarTower CD Q R := IsScalarTower.of_algebraMap_eq' hqD.symm
  let : IsScalarTower CE Q R := IsScalarTower.of_algebraMap_eq' hqE.symm
  let : IsScalarTower CL Q R := IsScalarTower.of_algebraMap_eq' hqL.symm
  obtain ⟨f, hf⟩ := exists_orderedChartMatching_baseChange K D E L Q R f₀ hf₀
  obtain ⟨aD, ⟨haD, _⟩, _⟩ :=
    Character.reducedOrderedChart_existsUnique_perfect_alternate_of_flat_of_socle K D hn hSocle
  obtain ⟨aE, ⟨haE, _⟩, _⟩ :=
    Character.reducedOrderedChart_existsUnique_perfect_alternate_of_flat_of_socle K E hm hSocle
  let Δ := left.polynomial 0 * right.polynomial 0
  let S := Localization.Away Δ
  have hΔ : Δ.Monic := (left.monic 0).mul (right.monic 0)
  let : Nontrivial S := Function.Injective.nontrivial
    (IsLocalization.injective S (Submonoid.powers_le.mpr hΔ.mem_nonZeroDivisors))
  intro I J H hCard hc
  exact horn_rowProducts_dvd_of_ordered_matching K D E L R S hn hm h f hf
    left right output hD hE hL hID hIE hIL I J H hCard.symm hc aD aE haD haE

end QtSelection.Geometry.RowPolynomials
