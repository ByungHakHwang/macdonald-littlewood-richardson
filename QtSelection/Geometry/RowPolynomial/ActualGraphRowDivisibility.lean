import QtSelection.Geometry.RowPolynomial.GraphParticleIdentity
import QtSelection.Geometry.RowPolynomial.RowChartAlternationBaseChange

/-!
# Row-product divisibility in the actual ordered chart

The output particle identity and determinant values on the two scalar-extended
input charts give the row-polynomial divisibility over the original base.
-/

noncomputable section

open scoped Polynomial TensorProduct

namespace QtSelection.Geometry.RowPolynomials

open MonomialChart MonomialChart.Atlas MonomialChart.Representable RowPolynomial Classical

universe u

variable {n m s t : ℕ}
set_option quotPrecheck false
set_option hygiene false
local notation "CD" => CoordinateRing K (ferrersWords D)
local notation "CE" => CoordinateRing K (ferrersWords E)
local notation "CL" => CoordinateRing K (ferrersWords L)
local notation "OD" => reducedOrderedChartRing K D
local notation "OE" => reducedOrderedChartRing K E
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "C" => orderedChartFiberRing K L R
local notation "AS" => orderedChartFiberRing K D S
local notation "BS" => orderedChartFiberRing K E S
local notation "ED" => Algebra.TensorProduct.cancelBaseChange CD R S S OD
local notation "EE" => Algebra.TensorProduct.cancelBaseChange CE R S S OE
local notation "u₀" => (algebraMap R[X] S (Polynomial.X : R[X]))
local notation "iS" => (algebraMap R[X] S)
local notation "iR" => (algebraMap R S)
set_option hygiene true

variable (K : Type u) [Field K] [CharZero K]
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R S : Type u) [CommRing R] [Nontrivial R] [CommRing S] [Algebra K R] [Algebra ℚ R]
  [Algebra R S] [Algebra R[X] S] [IsScalarTower R R[X] S]

variable [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords E)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
  [Algebra (CoordinateRing K (ferrersWords D)) S]
  [Algebra (CoordinateRing K (ferrersWords E)) S]
  [IsScalarTower (CoordinateRing K (ferrersWords D)) R S]
  [IsScalarTower (CoordinateRing K (ferrersWords E)) R S]

local instance : CommRing (A ⊗[R] B) :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance

private abbrev rowFactors {P : Type*} [CommRing P] {height : ℕ}
    (rows : RowPolynomials P height) (k : ℕ) (shape : YoungDiagram) : P[X] :=
  ∏ i : Fin k, rows.polynomial (shape.betaNumber k i.val)

/-- Over the actual ordered chart, the base-compatible output-to-input map and
the localized one-block determinant identities imply the required row
divisibility. The coefficient ring can have nilpotents. -/
theorem orderedChart_rowProducts_dvd_of_determinant (hnm : 0 < n + m)
    [AlgebraicGeometry.Flat (isospectralToHilbert K hnm)]
    (f : C →ₐ[R] (A ⊗[R] B))
    (hf : f.comp (orderedChartFiberEval K L R) = orderedChartInputEval K D E R)
    (leftRows : RowPolynomials R (D.down.val.colLen 0))
    (rightRows : RowPolynomials R (E.down.val.colLen 0))
    (outputRows : RowPolynomials R (L.down.val.colLen 0))
    (hDegree : ∀ i, (outputRows.polynomial i).natDegree = L.down.val.rowLen i)
    (hI : (homEquivChartIdeal (IsScalarTower.toAlgHom K CL R)).val = outputRows.namedIdeal)
    (leftLabel : Fin s ↪ OrderedLabel.{u} n) (rightLabel : Fin t ↪ OrderedLabel.{u} m)
    (left right output : YoungDiagram) (hc : 0 < LR.coefficient left right output)
    (Δ : R[X]) (hΔ : Δ.Monic) [IsLocalization.Away Δ S]
    (aD : OD →ₗ[CD] CD) (aE : OE →ₗ[CE] CE)
    (fixedD : A) (fixedE : B) (wD : AS) (wE : BS)
    (hwD : wD * ∏ i : Fin s, (algebraMap S AS u₀ -
      orderedChartFiberCoordinate K D S (leftLabel i, false)) = 1)
    (hwE : wE * ∏ i : Fin t, (algebraMap S BS u₀ -
      orderedChartFiberCoordinate K E S (rightLabel i, false)) = 1)
    (a b : S) (signD signE : Rˣ)
    (ha : iS (rowFactors leftRows s left) * a = iR (signD : R))
    (hb : iS (rowFactors rightRows t right) * b = iR (signE : R))
    (hD : ∀ shape, Module.Dual.baseChange S aD ((ED ((1 : S) ⊗ₜ[R] fixedD) * wD) *
        rowSchurValue S (fun i ↦ orderedChartFiberCoordinate K D S (leftLabel i, true)) shape) =
      if shape = left then a else 0)
    (hE : ∀ shape, Module.Dual.baseChange S aE ((EE ((1 : S) ⊗ₜ[R] fixedE) * wE) *
        rowSchurValue S (fun i ↦ orderedChartFiberCoordinate K E S (rightLabel i, true)) shape) =
      if shape = right then b else 0) :
    (rowFactors leftRows s left) * (rowFactors rightRows t right) ∣
      rowFactors outputRows (s + t) output := by
  obtain ⟨ξ, hξ⟩ := exists_orderedChartMatching_particleIdentity_of_isospectralFlat
    K D E L R hnm outputRows hDegree hI f hf leftLabel rightLabel output
  let φ : A →ₗ[R] R := (Module.Dual.baseChange R aD).comp (LinearMap.mul R A fixedD)
  let ψ : B →ₗ[R] R := (Module.Dual.baseChange R aE).comp (LinearMap.mul R B fixedE)
  exact dvd_rowProducts_of_tensor_alternation R A B S Δ hΔ _ _ _ left right output hc
    (fun i ↦ orderedChartFiberCoordinate K D R (leftLabel i, false))
    (fun i ↦ orderedChartFiberCoordinate K D R (leftLabel i, true))
    (fun i ↦ orderedChartFiberCoordinate K E R (rightLabel i, false))
    (fun i ↦ orderedChartFiberCoordinate K E R (rightLabel i, true))
    φ ψ ((ED).symm wD) ((EE).symm wE)
    (orderedChartFiberLocalizedDenominator_inv_cancelBaseChange K D R S leftLabel wD hwD)
    (orderedChartFiberLocalizedDenominator_inv_cancelBaseChange K E R S rightLabel wE hwE)
    a b signD signE ha hb
    (fun shape ↦ (orderedChartFiberAlternate_baseChange_comp_mul_schur
      K D R S aD fixedD wD leftLabel shape).trans (hD shape))
    (fun shape ↦ (orderedChartFiberAlternate_baseChange_comp_mul_schur
      K E R S aE fixedE wE rightLabel shape).trans (hE shape))
    ξ hξ

end QtSelection.Geometry.RowPolynomials
