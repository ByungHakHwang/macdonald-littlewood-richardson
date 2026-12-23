import QtSelection.Geometry.RowPolynomial.TanisakiDivisibility
import QtSelection.Geometry.RowPolynomial.MonomialRows
import QtSelection.Geometry.Column.MonomialTransposeFiber
import QtSelection.Geometry.Column.TanisakiQuotient

/-!
# The Tanisaki relations on the actual ordered monomial fibre

Flatness along the universal row deformation allows the row-tail
divisibility to specialize at the monomial point. Exchanging axes gives
the elementary symmetric relations for the vertical ordered coordinates,
and hence for the quotient by the horizontal coordinates.
-/

noncomputable section

open scoped Polynomial TensorProduct

namespace QtSelection.Geometry.RowPolynomials

open MvPolynomial MonomialChart MonomialChart.Atlas MonomialChart.Representable

universe u

variable (μ : YoungDiagram) (K : Type u) [Field K]

private abbrev monomialRowsDiagram (_ : Type u) (ν : YoungDiagram) : FerrersIndex.{u} ν.card :=
  diagramFerrersIndex ν

local notation "D" => monomialRowsDiagram K μ
local notation "C'" => CoordinateRing K (ferrersWords D)
local notation "R" => MonomialRowCoefficientRing μ K
local notation "Reduced'" => reducedOrderedChartRing K D
local notation "F" => monomialIsospectralFiberRing K μ
local notation "coeffZero" => monomialRowCoefficientsZero μ K

/-- The coefficient algebra of the universal row family on the diagram chart. -/
abbrev monomialUniversalRowAlgebra : Algebra C' R :=
  (monomialUniversalRowChartPoint μ K).toRingHom.toAlgebra

/-- The actual reduced ordered chart ring pulled back along the universal row family. -/
abbrev monomialUniversalRowFiberRing :=
  @orderedChartFiberRing K _ μ.card D R _ (monomialUniversalRowAlgebra μ K)

local notation "A" => monomialUniversalRowFiberRing μ K

private abbrev rowFibreCoordinate (i : OrderedLabel.{u} μ.card × Bool) : A :=
  @orderedChartFiberCoordinate K _ μ.card D R _ (monomialUniversalRowAlgebra μ K) i

private abbrev rowPointScalarTower :
    let _ : Algebra C' R := monomialUniversalRowAlgebra μ K
    IsScalarTower K C' R := by
  let _ : Algebra C' R := monomialUniversalRowAlgebra μ K
  exact IsScalarTower.of_algebraMap_eq fun a ↦ ((monomialUniversalRowChartPoint μ K).commutes a).symm

section Specialization

local instance : Algebra C' R := monomialUniversalRowAlgebra μ K

local instance : Algebra C' K := monomialChartPointAlgebra K μ

private theorem rowCoefficientsZeroOverChart (hμ : 0 < μ.card) :
    (coeffZero).toRingHom.comp (algebraMap C' R) = (algebraMap C' K).comp (RingHom.id C') :=
  congrArg AlgHom.toRingHom (zeroCoefficients_comp_monomialUniversalRowChartPoint μ K hμ)

private theorem identityOverChart :
    (RingHom.id Reduced').comp (algebraMap C' Reduced') =
      (algebraMap C' Reduced').comp (RingHom.id C') := by simp

/-- Setting the universal row coefficients to zero specializes the actual
ordered algebra to the monomial isospectral fibre. -/
def monomialRowFiberSpecialization (hμ : 0 < μ.card) : A →+* F :=
  Algebra.TensorProduct.mapRingHom (RingHom.id C') (coeffZero).toRingHom (RingHom.id Reduced')
    (rowCoefficientsZeroOverChart μ K hμ) (identityOverChart μ K)

theorem monomialRowFiberSpecialization_coordinate (hμ : 0 < μ.card)
    (i : OrderedLabel.{u} μ.card × Bool) :
    monomialRowFiberSpecialization μ K hμ (rowFibreCoordinate μ K i) =
      monomialIsospectralFiberCoordinate K μ i := by
  unfold monomialRowFiberSpecialization
  exact DFunLike.congr_fun (Algebra.TensorProduct.mapRingHom_comp_includeRight
    (RingHom.id C') (coeffZero).toRingHom (RingHom.id Reduced')
    (rowCoefficientsZeroOverChart μ K hμ) (identityOverChart μ K))
    (Ideal.Quotient.mk _ (orderedChartPointHom K D (MvPolynomial.X i)))

theorem monomialRowFiberSpecialization_algebraMap (hμ : 0 < μ.card) (r : R) :
    monomialRowFiberSpecialization μ K hμ (algebraMap R A r) =
      algebraMap K F (coeffZero r) := by
  unfold monomialRowFiberSpecialization
  exact DFunLike.congr_fun (Algebra.TensorProduct.mapRingHom_comp_includeLeftRingHom
    (RingHom.id C') (coeffZero).toRingHom (RingHom.id Reduced')
    (rowCoefficientsZeroOverChart μ K hμ) (identityOverChart μ K)) r

end Specialization

/-- In the monomial fibre, the selected horizontal polynomial is divisible
by the precise power of `X` given by the uncut rows. -/
theorem monomialFiber_horizontal_selectedPolynomial_pow_dvd_of_flat [CharZero K]
    [Module.Flat (MonomialRowCoefficientRing μ K) (monomialUniversalRowFiberRing μ K)]
    (hμ : 0 < μ.card) (s : Finset (OrderedLabel.{u} μ.card)) :
    (Polynomial.X : Polynomial F) ^
      (∑ j ∈ Finset.Ico (μ.card - s.card) (μ.colLen 0), μ.rowLen j) ∣
    ∏ i ∈ s, (Polynomial.X - Polynomial.C (monomialIsospectralFiberCoordinate K μ (i, false))) := by
  let _ : Algebra C' R := monomialUniversalRowAlgebra μ K
  let _ : IsScalarTower K C' R := rowPointScalarTower μ K
  have hI : (homEquivChartIdeal (IsScalarTower.toAlgHom K C' R)).val =
      (monomialUniversalRows μ K).namedIdeal :=
    monomialUniversalRowChartPoint_ideal μ K
  have h := universalRows_tail_dvd_selectedPolynomial_of_flat K (monomialRowFactorDegree μ) D hμ hI s
  let j := monomialRowFiberSpecialization μ K hμ
  have hMap := map_dvd (Polynomial.mapRingHom j) h
  have hCoeffs : j.comp (algebraMap R A) = (algebraMap K F).comp (coeffZero).toRingHom := by
    apply RingHom.ext
    intro a
    exact monomialRowFiberSpecialization_algebraMap μ K hμ a
  have hRow (i : ℕ) :
      (((monomialUniversalRows μ K).polynomial i).map (algebraMap R A)).map j =
        (Polynomial.X : Polynomial F) ^ μ.rowLen i := by
    rw [Polynomial.map_map, hCoeffs, ← Polynomial.map_map,
      monomialUniversalRows_polynomial_zeroCoefficients, Polynomial.map_pow, Polynomial.map_X]
  simp only [Polynomial.coe_mapRingHom, rowProduct, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, hRow, j, monomialRowFiberSpecialization_coordinate,
    Finset.prod_pow_eq_pow_sum] at hMap
  exact hMap

/-- In the actual monomial fibre, the selected vertical polynomial is
divisible by the power of `X` given by the uncut columns. -/
theorem monomialFiber_vertical_selectedPolynomial_pow_dvd_of_flat [CharZero K]
    [Module.Flat (MonomialRowCoefficientRing μ.transpose K) (monomialUniversalRowFiberRing μ.transpose K)]
    (hμ : 0 < μ.card) (s : Finset (OrderedLabel.{u} μ.card)) :
    (Polynomial.X : Polynomial F) ^
      (∑ j ∈ Finset.Ico (μ.card - s.card) (μ.rowLen 0), μ.colLen j) ∣
    ∏ i ∈ s, (Polynomial.X - Polynomial.C (monomialIsospectralFiberCoordinate K μ (i, true))) := by
  let e := diagramTransposeLabelEquiv K μ
  let t := s.map e.symm.toEmbedding
  let g := (monomialIsospectralFiberTransposeEquiv K μ).toRingHom
  have hPos : 0 < μ.transpose.card := by rwa [YoungDiagram.card_transpose]
  have h := monomialFiber_horizontal_selectedPolynomial_pow_dvd_of_flat μ.transpose K hPos t
  have hMap := map_dvd (Polynomial.mapRingHom g) h
  have hCoordinate (i : OrderedLabel.{u} μ.transpose.card) :
      g (monomialIsospectralFiberCoordinate K μ.transpose (i, false)) =
        monomialIsospectralFiberCoordinate K μ (e i, true) :=
    monomialIsospectralFiberTransposeEquiv_coordinate K μ i false
  simpa only [Polynomial.coe_mapRingHom, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_prod,
    Polynomial.map_sub, Polynomial.map_C, hCoordinate, t, Finset.prod_map, Finset.card_map,
    Equiv.coe_toEmbedding, Equiv.apply_symm_apply, YoungDiagram.card_transpose, YoungDiagram.rowLen_transpose,
    YoungDiagram.colLen_transpose] using hMap

/-- The Tanisaki elementary symmetric relations on the actual vertical label
coordinates, under flatness of the universal row deformation of the transpose. -/
theorem monomialFiber_vertical_tanisaki_esymm_eq_zero_of_flat [CharZero K]
    [Module.Flat (MonomialRowCoefficientRing μ.transpose K) (monomialUniversalRowFiberRing μ.transpose K)]
    (hμ : 0 < μ.card) (s : Finset (OrderedLabel.{u} μ.card)) {r : ℕ} (hr : r ≤ s.card)
    (hr' : s.card - (∑ j ∈ Finset.Ico (μ.card - s.card) (μ.rowLen 0), μ.colLen j) < r) :
    (s.val.map fun i ↦ monomialIsospectralFiberCoordinate K μ (i, true)).esymm r = 0 :=
  multiset_esymm_eq_zero_of_pow_dvd_selectedPolynomial _ s
    (monomialFiber_vertical_selectedPolynomial_pow_dvd_of_flat μ K hμ s) hr hr'

/-- Flatness of the actual transposed chart implies the Tanisaki relations
after specialization to the ordering fibre. -/
theorem monomialFiber_vertical_tanisaki_esymm_eq_zero_of_chartFlat [CharZero K]
    [Module.Flat (CoordinateRing K (ferrersWords (diagramFerrersIndex μ.transpose)))
      (reducedOrderedChartRing K (diagramFerrersIndex μ.transpose))]
    (hμ : 0 < μ.card) (s : Finset (OrderedLabel.{u} μ.card)) {r : ℕ} (hr : r ≤ s.card)
    (hr' : s.card - (∑ j ∈ Finset.Ico (μ.card - s.card) (μ.rowLen 0), μ.colLen j) < r) :
    (s.val.map fun i ↦ monomialIsospectralFiberCoordinate K μ (i, true)).esymm r = 0 := by
  let _ : Algebra (CoordinateRing K (ferrersWords (diagramFerrersIndex μ.transpose)))
      (MonomialRowCoefficientRing μ.transpose K) := monomialUniversalRowAlgebra μ.transpose K
  let _ : Module.Flat (MonomialRowCoefficientRing μ.transpose K) (monomialUniversalRowFiberRing μ.transpose K) :=
    Module.Flat.baseChange (CoordinateRing K (ferrersWords (diagramFerrersIndex μ.transpose)))
      (MonomialRowCoefficientRing μ.transpose K) (reducedOrderedChartRing K (diagramFerrersIndex μ.transpose))
  exact monomialFiber_vertical_tanisaki_esymm_eq_zero_of_flat μ K hμ s hr hr'

/-- Flatness on the transposed chart supplies all the Tanisaki relations on
the actual monomial fibre. -/
theorem tanisakiRelationsHold_of_chartFlat [CharZero K]
    [Module.Flat (CoordinateRing K (ferrersWords (diagramFerrersIndex μ.transpose)))
      (reducedOrderedChartRing K (diagramFerrersIndex μ.transpose))]
    (hμ : 0 < μ.card) : Column.TanisakiRelationsHold K μ := by
  intro s r hr hb
  exact monomialFiber_vertical_tanisaki_esymm_eq_zero_of_chartFlat μ K hμ s hr hb

end QtSelection.Geometry.RowPolynomials
