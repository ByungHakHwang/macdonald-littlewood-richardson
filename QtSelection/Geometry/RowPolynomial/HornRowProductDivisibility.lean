import QtSelection.Geometry.RowPolynomial.ActualGraphRowDivisibility
import QtSelection.Geometry.RowPolynomial.LocalizedRowSchurFunctional
import QtSelection.Geometry.RowPolynomial.RowHornSelectedRows

/-!
# Horn row divisibility on an affine chart of the graph

The localized actual input determinants supply the scalar extraction for
the particle relation in the ordered input product. The conclusion is
over the original coefficient ring.
-/

noncomputable section

open scoped Polynomial TensorProduct

namespace QtSelection.Geometry.RowPolynomials

open MonomialChart MonomialChart.Atlas MonomialChart.Representable RowPolynomial QtSelection.LR.Horn

universe u

variable {n m : ℕ}
set_option quotPrecheck false
set_option hygiene false
local notation "CD" => CoordinateRing K (ferrersWords D)
local notation "CE" => CoordinateRing K (ferrersWords E)
local notation "OD" => reducedOrderedChartRing K D
local notation "OE" => reducedOrderedChartRing K E
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "C" => orderedChartFiberRing K L R
set_option hygiene true

variable (K : Type u) [Field K] [CharZero K]
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R S : Type u) [CommRing R] [Nontrivial R] [CommRing S] [Nontrivial S]
  [Algebra K R] [Algebra ℚ R] [Algebra K S] [Algebra ℚ S]
  [Algebra R S] [IsScalarTower K R S] [Algebra R[X] S] [IsScalarTower R R[X] S]

variable [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords E)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [Algebra (CoordinateRing K (ferrersWords D)) S]
  [Algebra (CoordinateRing K (ferrersWords E)) S]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) S]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) S]
  [IsScalarTower (CoordinateRing K (ferrersWords D)) R S]
  [IsScalarTower (CoordinateRing K (ferrersWords E)) R S]

local instance : CommRing (A ⊗[R] B) :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance

/-- Consider affine row points with a compatible ordered matching map. Let `I`, `J` and `H`
be row subsets with `|I| + |J| = |H|` and positive Littlewood–Richardson coefficient. Then the
product of the input row products over `I` and `J` divides the output row product over `H`. The
hypotheses on the output projection and input alternation are the isospectral ingredients used in
the proof. -/
theorem horn_rowProducts_dvd_of_ordered_matching
    (hn : 0 < n) (hm : 0 < m) (hnm : 0 < n + m)
    [AlgebraicGeometry.Flat (isospectralToHilbert K hnm)]
    (f : C →ₐ[R] (A ⊗[R] B))
    (hf : f.comp (orderedChartFiberEval K L R) = orderedChartInputEval K D E R)
    (leftRows : RowPolynomials R (D.down.val.colLen 0))
    (rightRows : RowPolynomials R (E.down.val.colLen 0))
    (outputRows : RowPolynomials R (L.down.val.colLen 0))
    (hD : ∀ i, (leftRows.polynomial i).natDegree = D.down.val.rowLen i)
    (hE : ∀ i, (rightRows.polynomial i).natDegree = E.down.val.rowLen i)
    (hL : ∀ i, (outputRows.polynomial i).natDegree = L.down.val.rowLen i)
    (hID : (homEquivChartIdeal (exponents := ferrersWords D)
      (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords D)) R)).val = leftRows.namedIdeal)
    (hIE : (homEquivChartIdeal (exponents := ferrersWords E)
      (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords E)) R)).val = rightRows.namedIdeal)
    (hIL : (homEquivChartIdeal (exponents := ferrersWords L)
      (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords L)) R)).val = outputRows.namedIdeal)
    (I : Finset (Fin (D.down.val.colLen 0))) (J : Finset (Fin (E.down.val.colLen 0)))
    (H : Finset (Fin (D.down.val.colLen 0 + E.down.val.colLen 0)))
    (hCard : I.card + J.card = H.card)
    (hc : 0 < LR.coefficient (pi I) (pi J) (pi H))
    [IsLocalization.Away (leftRows.polynomial 0 * rightRows.polynomial 0) S]
    (aD : Module.Dual CD OD) (aE : Module.Dual CE OE)
    (hAltD : aD.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap =
      orderedChartAlternate K D)
    (hAltE : aE.comp (orderedChartTautologicalQuotientAlgHom K E hm).toLinearMap =
      orderedChartAlternate K E) :
    leftRows.rowProduct (I.map Fin.valEmbedding) * rightRows.rowProduct (J.map Fin.valEmbedding) ∣
      outputRows.rowProduct (H.map Fin.valEmbedding) := by
  let Δ := leftRows.polynomial 0 * rightRows.polynomial 0
  have hΔD : leftRows.polynomial 0 ∣ Δ := dvd_mul_right _ _
  have hΔE : rightRows.polynomial 0 ∣ Δ := dvd_mul_left _ _
  obtain ⟨leftLabel, fixedD, wD, a, hwD, ha, detD⟩ :=
    localizedOrderedChart_exists_schurFunctional K D hn R S leftRows hID hD Δ hΔD
      aD hAltD (selectedHornRows I) (pi I) (pi_colLen_zero_le I)
      (selectedHornRows_val I) (selectedHornRows_degree_pos D.down.val leftRows hD I)
  obtain ⟨rightLabel, fixedE, wE, b, hwE, hb, detE⟩ :=
    localizedOrderedChart_exists_schurFunctional K E hm R S rightRows hIE hE Δ hΔE
      aE hAltE (selectedHornRows J) (pi J) (pi_colLen_zero_le J)
      (selectedHornRows_val J) (selectedHornRows_degree_pos E.down.val rightRows hE J)
  have hMonic : Δ.Monic := (leftRows.monic 0).mul (rightRows.monic 0)
  have hDiv := orderedChart_rowProducts_dvd_of_determinant K D E L R S hnm f hf
    leftRows rightRows outputRows hL hIL leftLabel rightLabel (pi I) (pi J) (pi H) hc
    Δ hMonic aD aE fixedD fixedE wD wE hwD hwE a b 1 1
    (by simpa only [Units.val_one, map_one] using ha)
    (by simpa only [Units.val_one, map_one] using hb) detD detE
  simpa only [hCard, prod_polynomial_betaNumber_pi_eq_rowProduct] using hDiv

end QtSelection.Geometry.RowPolynomials
