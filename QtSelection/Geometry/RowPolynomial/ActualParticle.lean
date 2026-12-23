import QtSelection.Geometry.RowPolynomial.TanisakiFiber
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FlatCharts

/-!
# Particle divisibility on arbitrary affine row charts

An affine family with the prescribed monic row relations is a specialization
of the universal row deformation on the same Ferrers chart. The specialization
of ordered algebras preserves the coordinates of each label.
-/

noncomputable section

open AlgebraicGeometry
open scoped Polynomial TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing S D

variable {P R : Type u} [CommRing P] [CommRing R]
  [Algebra (CoordinateRing S (ferrersWords D)) P] [Algebra (CoordinateRing S (ferrersWords D)) R]

/-- A change of coefficients over the same Ferrers chart induces a map on the
actual ordered algebras. -/
def orderedChartFiberMap (f : P →ₐ[Chart] R) :
    orderedChartFiberRing S D P →ₐ[Chart] orderedChartFiberRing S D R :=
  Algebra.TensorProduct.map f (AlgHom.id Chart Reduced)

@[simp] theorem orderedChartFiberMap_coordinate (f : P →ₐ[Chart] R)
    (v : OrderedLabel.{u} n × Bool) :
    orderedChartFiberMap S D f (orderedChartFiberCoordinate S D P v) =
      orderedChartFiberCoordinate S D R v := by
  change (orderedChartFiberMap S D f) ((1 : P) ⊗ₜ[Chart] _) = (1 : R) ⊗ₜ[Chart] _
  simp [orderedChartFiberMap]

@[simp] theorem orderedChartFiberMap_algebraMap (f : P →ₐ[Chart] R) (a : P) :
    orderedChartFiberMap S D f (algebraMap P (orderedChartFiberRing S D P) a) =
      algebraMap R (orderedChartFiberRing S D R) (f a) := by
  change orderedChartFiberMap S D f (a ⊗ₜ[Chart] (1 : Reduced)) = f a ⊗ₜ[Chart] (1 : Reduced)
  simp [orderedChartFiberMap]

end QtSelection.Geometry.MonomialChart.Atlas

namespace QtSelection.Geometry.RowPolynomials

open MonomialChart MonomialChart.Atlas MonomialChart.Representable

universe u

variable (K : Type u) [Field K] [CharZero K]
variable {n : ℕ} (D : FerrersIndex.{u} n) (R : Type u) [CommRing R] [Algebra K R]

local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing K D
local notation "μ" => (D.down.val)

private def specializeRows [Nontrivial R] (ν : YoungDiagram)
    (rows : RowPolynomials R (ν.colLen 0))
    (hDegree : ∀ i, (rows.polynomial i).natDegree = ν.rowLen i) :
    MonomialRowCoefficientRing ν K →ₐ[K] R :=
  evaluateRowFactors (monomialRowFactorDegree ν) (fun i ↦
    Polynomial.MonicDegreeEq.mk (rows.adjacentFactor i) (rows.adjacentFactor_monic i) (by
      have h := congrArg Polynomial.natDegree (rows.polynomial_eq_next_mul_adjacentFactor i)
      simp only [(rows.monic (i + 1)).natDegree_mul (rows.adjacentFactor_monic i), hDegree] at h
      change _ = ν.rowLen i - ν.rowLen (i.val + 1)
      omega))

omit [CharZero K] in
private theorem map_monomialUniversalRows_specializeRows [Nontrivial R] (ν : YoungDiagram)
    (rows : RowPolynomials R (ν.colLen 0))
    (hDegree : ∀ i, (rows.polynomial i).natDegree = ν.rowLen i) :
    (monomialUniversalRows ν K).map (specializeRows K R ν rows hDegree).toRingHom = rows := by
  unfold specializeRows
  rw [map_universalRows]
  exact factorsEquiv.left_inv rows

private theorem diagramChart_particleDivisibility_of_chartFlat (ν : YoungDiagram)
    (R : Type u) [CommRing R] [Nontrivial R] [Algebra K R]
    [Algebra (CoordinateRing K (ferrersWords (diagramFerrersIndex.{u} ν))) R]
    [IsScalarTower K (CoordinateRing K (ferrersWords (diagramFerrersIndex.{u} ν))) R]
    [Module.Flat (CoordinateRing K (ferrersWords (diagramFerrersIndex.{u} ν)))
      (reducedOrderedChartRing K (diagramFerrersIndex.{u} ν))]
    (hn : 0 < ν.card) (rows : RowPolynomials R (ν.colLen 0))
    (hDegree : ∀ i, (rows.polynomial i).natDegree = ν.rowLen i)
    (hI : (homEquivChartIdeal (IsScalarTower.toAlgHom K
      (CoordinateRing K (ferrersWords (diagramFerrersIndex.{u} ν))) R)).val = rows.namedIdeal)
    {m : ℕ} (label : Fin m ↪ OrderedLabel.{u} ν.card) (θ : YoungDiagram) :
    (∏ i : Fin m, (Polynomial.X -
      Polynomial.C (orderedChartFiberCoordinate K (diagramFerrersIndex.{u} ν) R (label i, false)))) ∣
      Polynomial.C (MvPolynomial.aeval
        (fun i ↦ orderedChartFiberCoordinate K (diagramFerrersIndex.{u} ν) R (label i, true))
        (TauCeti.diagramSchurPoly m R θ)) *
        ∏ i : Fin m, (rows.polynomial (θ.betaNumber m i.val)).map
          (algebraMap R (orderedChartFiberRing K (diagramFerrersIndex.{u} ν) R)) := by
  let D : FerrersIndex.{u} ν.card := diagramFerrersIndex ν
  let C := CoordinateRing K (ferrersWords D)
  let B := reducedOrderedChartRing K D
  let P := MonomialRowCoefficientRing ν K
  let universal : RowPolynomials P (ν.colLen 0) := monomialUniversalRows ν K
  let g : C →ₐ[K] P := monomialUniversalRowChartPoint ν K
  let e : P →ₐ[K] R := specializeRows K R ν rows hDegree
  have hRows : universal.map e.toRingHom = rows :=
    map_monomialUniversalRows_specializeRows K R ν rows hDegree
  have hComp : e.comp g = IsScalarTower.toAlgHom K C R := by
    obtain ⟨i, hi⟩ := ferrersWords_hasOne hn D
    apply homEquivChartIdeal.injective
    apply Subtype.ext
    rw [homEquivChartIdeal_comp _ _ hi, monomialUniversalRowChartPoint_ideal,
      namedIdeal_map, hRows, hI]
  let : Algebra C P := g.toRingHom.toAlgebra
  let : IsScalarTower K C P := IsScalarTower.of_algebraMap_eq fun a ↦ (g.commutes a).symm
  let : Module.Flat P (orderedChartFiberRing K D P) := Module.Flat.baseChange C P B
  let A := orderedChartFiberRing K D P
  let T := orderedChartFiberRing K D R
  let f : P →ₐ[C] R := ⟨e.toRingHom, DFunLike.congr_fun hComp⟩
  let j : A →+* T := (orderedChartFiberMap K D f).toRingHom
  have hCoord (v : OrderedLabel.{u} ν.card × Bool) :
      j (orderedChartFiberCoordinate K D P v) = orderedChartFiberCoordinate K D R v :=
    orderedChartFiberMap_coordinate K D f v
  have hCoeffs : j.comp (algebraMap P A) = (algebraMap R T).comp e.toRingHom :=
    RingHom.ext (orderedChartFiberMap_algebraMap K D f)
  let Y (i : Fin m) := orderedChartFiberCoordinate K D P (label i, true)
  let YR (i : Fin m) := orderedChartFiberCoordinate K D R (label i, true)
  have hEval : j.comp (MvPolynomial.aeval (R := P) Y).toRingHom =
      (MvPolynomial.aeval (R := R) YR).toRingHom.comp (MvPolynomial.map e.toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change j (MvPolynomial.aeval Y (MvPolynomial.C a)) =
        MvPolynomial.aeval YR (MvPolynomial.map e.toRingHom (MvPolynomial.C a))
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      exact DFunLike.congr_fun hCoeffs a
    · intro i
      change j (MvPolynomial.aeval Y (MvPolynomial.X i)) =
        MvPolynomial.aeval YR (MvPolynomial.map e.toRingHom (MvPolynomial.X i))
      rw [MvPolynomial.map_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      exact hCoord (label i, true)
  have hSchur :
      j (MvPolynomial.aeval Y (TauCeti.diagramSchurPoly m P θ)) =
        MvPolynomial.aeval YR (TauCeti.diagramSchurPoly m R θ) := by
    rw [← TauCeti.map_diagramSchurPoly e.toRingHom]
    exact DFunLike.congr_fun hEval _
  have hRow (i : ℕ) : ((universal.polynomial i).map (algebraMap P A)).map j =
      (rows.polynomial i).map (algebraMap R T) := by
    rw [Polynomial.map_map, hCoeffs, ← Polynomial.map_map]
    exact congrArg (fun p ↦ (p.polynomial i).map (algebraMap R T)) hRows
  have hUniv : (homEquivChartIdeal (IsScalarTower.toAlgHom K C P)).val = universal.namedIdeal :=
    monomialUniversalRowChartPoint_ideal ν K
  have hu : (∏ i : Fin m, (Polynomial.X -
      Polynomial.C (orderedChartFiberCoordinate K D P (label i, false)))) ∣
      Polynomial.C (MvPolynomial.aeval Y (TauCeti.diagramSchurPoly m P θ)) *
        ∏ i : Fin m, (universal.polynomial (θ.betaNumber m i.val)).map (algebraMap P A) :=
    universalRows_particleDivisibility_of_flat K (monomialRowFactorDegree ν) D hn hUniv label θ
  have hd := map_dvd (Polynomial.mapRingHom j) hu
  have hMapDenominator (i : Fin m) :
      (Polynomial.C (orderedChartFiberCoordinate K D P (label i, false))).map j =
        Polynomial.C (orderedChartFiberCoordinate K D R (label i, false)) := by
    rw [Polynomial.map_C, hCoord]
  have hMapSchur : (Polynomial.C (MvPolynomial.aeval Y (TauCeti.diagramSchurPoly m P θ))).map j =
      Polynomial.C (MvPolynomial.aeval YR (TauCeti.diagramSchurPoly m R θ)) := by
    rw [Polynomial.map_C, hSchur]
  change (∏ i : Fin m, (Polynomial.X -
      Polynomial.C (orderedChartFiberCoordinate K D R (label i, false)))) ∣
      Polynomial.C (MvPolynomial.aeval YR (TauCeti.diagramSchurPoly m R θ)) *
        ∏ i : Fin m, (rows.polynomial (θ.betaNumber m i.val)).map (algebraMap R T)
  simpa only [Polynomial.coe_mapRingHom, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_mul, hMapDenominator, hMapSchur, hRow] using hd

/-- The particle identity holds after any affine specialization of the row
polynomials, including over nonreduced coefficient rings. -/
theorem orderedChartFiber_dvd_particleNumerator_of_chartFlat
    [Nontrivial R] [a : Algebra Chart R] [tower : IsScalarTower K Chart R]
    [flat : Module.Flat Chart Reduced]
    (hn : 0 < n) (rows : RowPolynomials R ((μ).colLen 0))
    (hDegree : ∀ i, (rows.polynomial i).natDegree = (μ).rowLen i)
    (hI : (homEquivChartIdeal (IsScalarTower.toAlgHom K Chart R)).val = rows.namedIdeal)
    {m : ℕ} (label : Fin m ↪ OrderedLabel.{u} n) (θ : YoungDiagram) :
    (∏ i : Fin m, (Polynomial.X -
      Polynomial.C (orderedChartFiberCoordinate K D R (label i, false)))) ∣
      Polynomial.C (MvPolynomial.aeval
        (fun i ↦ orderedChartFiberCoordinate K D R (label i, true))
        (TauCeti.diagramSchurPoly m R θ)) *
        ∏ i : Fin m, (rows.polynomial (θ.betaNumber m i.val)).map
          (algebraMap R (orderedChartFiberRing K D R)) := by
  obtain ⟨⟨ν, rfl⟩⟩ := D
  exact @diagramChart_particleDivisibility_of_chartFlat K _ _ ν R _ _ _ a tower flat
    hn rows hDegree hI m label θ

/-- The flat isospectral projection provides particle divisibility on every
compatible affine row point of the actual ordered Ferrers chart. -/
theorem orderedChartFiber_dvd_particleNumerator_of_isospectralFlat
    [Nontrivial R] [Algebra Chart R] [IsScalarTower K Chart R]
    (hn : 0 < n) [Flat (isospectralToHilbert K hn)]
    (rows : RowPolynomials R ((μ).colLen 0))
    (hDegree : ∀ i, (rows.polynomial i).natDegree = (μ).rowLen i)
    (hI : (homEquivChartIdeal (IsScalarTower.toAlgHom K Chart R)).val = rows.namedIdeal)
    {m : ℕ} (label : Fin m ↪ OrderedLabel.{u} n) (θ : YoungDiagram) :
    (∏ i : Fin m, (Polynomial.X -
      Polynomial.C (orderedChartFiberCoordinate K D R (label i, false)))) ∣
      Polynomial.C (MvPolynomial.aeval
        (fun i ↦ orderedChartFiberCoordinate K D R (label i, true))
        (TauCeti.diagramSchurPoly m R θ)) *
        ∏ i : Fin m, (rows.polynomial (θ.betaNumber m i.val)).map
          (algebraMap R (orderedChartFiberRing K D R)) := by
  let : Module.Flat Chart Reduced :=
    reducedOrderedChartRing_flat_of_isospectralToHilbert_flat K hn D
  exact orderedChartFiber_dvd_particleNumerator_of_chartFlat K D R hn rows hDegree hI label θ

end QtSelection.Geometry.RowPolynomials
