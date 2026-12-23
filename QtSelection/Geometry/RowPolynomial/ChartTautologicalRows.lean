import QtSelection.Geometry.RowPolynomial.AtlasCycle
import QtSelection.Geometry.AffineFamily.ResidualSocleCoordinates
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalFiberKernel

/-!
# The row presentation of the base-changed tautological quotient

The named row ideal presents the tautological quotient over a compatible
row chart. The equivalence preserves every monomial of the Ferrers basis.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.RowPolynomials

open MonomialChart MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

variable (K : Type u) [CommRing K] {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)
set_option quotPrecheck false
set_option hygiene false
local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "I" => orderedChartTautologicalIdeal K D
local notation "Taut" => Plane (R := Chart) ⧸ I
set_option hygiene true

variable (R : Type u) [CommRing R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]

variable {height : ℕ} (rows : RowPolynomials R height)

include hn in
private theorem tautologicalIdeal_map_eq_named :
    (homEquivChartIdeal (exponents := ferrersWords D)
      (IsScalarTower.toAlgHom K Chart R)).val = rows.namedIdeal →
      (I).map (MvPolynomial.map (algebraMap Chart R)) = rows.namedIdeal := by
  intro hI
  obtain ⟨j, hj⟩ := ferrersWords_hasOne hn D
  have h := homEquivChartIdeal_comp (exponents := ferrersWords D)
    (IsScalarTower.toAlgHom K Chart R) (AlgHom.id K Chart) hj
  rw [AlgHom.comp_id, hI] at h
  exact h.symm

variable (hI : (homEquivChartIdeal (exponents := ferrersWords D)
  (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords D)) R)).val = rows.namedIdeal)

/-- The scalar-extended tautological quotient is the quotient by the named
row-polynomial ideal. -/
def tautologicalRowQuotientEquiv :
    R ⊗[Chart] Taut ≃ₐ[R] (Plane (R := R) ⧸ rows.namedIdeal) :=
  (AffineFamily.quotientBaseChangeEquiv (S := R) I).trans
    (Ideal.quotientEquivAlgOfEq R (tautologicalIdeal_map_eq_named K D hn R rows hI))

/-- On the class of a plane polynomial the equivalence changes the
coefficients and passes to the row quotient. -/
theorem tautologicalRowQuotientEquiv_one_tmul_mk (p : Plane (R := Chart)) :
    tautologicalRowQuotientEquiv K D hn R rows hI (1 ⊗ₜ[Chart] Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk rows.namedIdeal (MvPolynomial.map (algebraMap Chart R) p) := by
  rw [tautologicalRowQuotientEquiv, AlgEquiv.trans_apply,
    AffineFamily.quotientBaseChangeEquiv_one_tmul_mk, Ideal.quotientEquivAlgOfEq_mk]

/-- The equivalence takes the extended Ferrers basis to the Ferrers
monomials of the named row quotient. -/
theorem tautologicalRowQuotientEquiv_ferrersBasis (i : OrderedLabel.{u} n) :
    tautologicalRowQuotientEquiv K D hn R rows hI ((orderedChartTautologicalBasis K D).baseChange R i) =
      Ideal.Quotient.mk rows.namedIdeal (word (ferrersWords D i)) := by
  rw [Module.Basis.baseChange_apply, orderedChartTautologicalBasis, ChartIdeal.basis_apply,
    tautologicalRowQuotientEquiv_one_tmul_mk K D hn R rows hI]
  congr 1
  simp [word]

/-- A labelled tautological evaluation agrees with evaluation in the named
row quotient, after transporting the class of the plane polynomial. -/
theorem tautologicalRowQuotientEquiv_symm_mk_eval
    (i : OrderedLabel.{u} n) (p : Plane (R := R)) :
    reducedOrderedChartLabelMapBaseChange K D R hn i
        ((tautologicalRowQuotientEquiv K D hn R rows hI).symm
          (Ideal.Quotient.mk rows.namedIdeal p)) =
      orderedChartFiberLabelEval K D R i p := by
  rw [tautologicalRowQuotientEquiv, AlgEquiv.symm_trans_apply, Ideal.quotientEquivAlgOfEq_symm,
    Ideal.quotientEquivAlgOfEq_mk]
  exact (DFunLike.congr_fun (orderedChartFiberLabelEval_factor K D R hn i) p).symm

end QtSelection.Geometry.RowPolynomials
