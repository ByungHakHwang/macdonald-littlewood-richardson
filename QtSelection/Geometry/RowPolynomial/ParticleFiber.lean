import QtSelection.Geometry.Column.SplitParticle
import QtSelection.Geometry.CycleForm.BlockPencil
import QtSelection.Geometry.CycleForm.DisjointUnion
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberCycle
import QtSelection.Geometry.RowPolynomial.ParticleRelations

/-!
# Particle divisibility in the split row fibre

The cycle equations and the labelled tautological equations hold in the
actual isospectral fibre algebra, including its nilpotents. When the rows
are products of distinct linear factors, these equations give the split
coordinate hypotheses for particle divisibility.
-/

open scoped Polynomial

universe u

noncomputable section

namespace QtSelection.Geometry.RowPolynomials

open MvPolynomial
open QuadraticChart (Plane PlaneVar)
open MonomialChart MonomialChart.Atlas MonomialChart.Representable
open CycleForm (pencilSpecialization)

variable {K : Type u} [Field K] {height n : ℕ}

variable {S : Type u} [CommRing S] [Algebra S K] in
private theorem rowChartPoint_cycleForm_eq (rows : RowPolynomials K height)
    (D : FerrersIndex.{u} n) (f : CoordinateRing S (ferrersWords D) →ₐ[S] K)
    (hI : (homEquivChartIdeal f).val = rows.namedIdeal) :
    (pointOfHom f).cycleForm = rows.chartCycleForm := by
  let P := pointOfHom f
  let e := Ideal.quotientEquivAlg rows.planeIdeal P.toOperators.ideal (namedPlaneEquiv K) hI
  let x := Ideal.Quotient.mk rows.planeIdeal (X (0 : Fin 2))
  let y := Ideal.Quotient.mk rows.planeIdeal (X (1 : Fin 2))
  have hx : e x = Ideal.Quotient.mk P.toOperators.ideal (X .x) := by
    change Ideal.Quotient.mk P.toOperators.ideal (namedPlaneEquiv K (X 0)) = _
    rw [namedPlaneEquiv_X_zero]
  have hy : e y = Ideal.Quotient.mk P.toOperators.ideal (X .y) := by
    change Ideal.Quotient.mk P.toOperators.ideal (namedPlaneEquiv K (X 1)) = _
    rw [namedPlaneEquiv_X_one]
  change P.cycleForm = rows.chartCycleForm
  rw [P.cycleForm_eq_quotient, ← hx, ← hy,
    CycleForm.formOfAlgebra_eq_of_frames _ (rows.planeQuotientBasis.map e.toLinearEquiv),
    CycleForm.formOfAlgebra_mapEquiv]
  rfl

private theorem split_rowProduct (rows : RowPolynomials K height)
    {ι : Type*} [Fintype ι] (z : ι → K) (h : ι → ℕ) (hh : ∀ j, h j ≤ height)
    (hRows : ∀ i, rows.polynomial i =
      ∏ j ∈ Finset.univ.filter (fun j ↦ i < h j), (Polynomial.X - Polynomial.C (z j))) :
    rows.rowProduct (Finset.range height) =
      ∏ j, (Polynomial.X - Polynomial.C (z j)) ^ h j := by
  classical
  change (∏ i ∈ Finset.range height, rows.polynomial i) = _
  simp_rw [hRows, Finset.prod_filter]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Finset.prod_filter]
  have hFilter : (Finset.range height).filter (fun i ↦ i < h j) = Finset.range (h j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hi ↦ ⟨hi.trans_le (hh j), hi⟩⟩
  rw [hFilter, Finset.prod_const, Finset.card_range]

private theorem blockPolynomial_slope_eq_zero_of_vertical_zero {C : Multiset (K × K)}
    (hz : ∀ p ∈ C, p.2 = 0) (t : K) :
    CycleForm.blockPolynomial C t = CycleForm.blockPolynomial C 0 := by
  unfold CycleForm.blockPolynomial
  congr 1
  apply Multiset.map_congr rfl
  intro p hp
  simp [CycleForm.pencilValue, hz p hp]

variable {S : Type u} [CommRing S] [Algebra S K] in
private theorem rowChartPoint_pencil_one_eq [IsAlgClosed K]
    (rows : RowPolynomials K height) (D : FerrersIndex.{u} n)
    (f : CoordinateRing S (ferrersWords D) →ₐ[S] K)
    (hI : (homEquivChartIdeal f).val = rows.namedIdeal) :
    (pointOfHom f).cycleForm.map (pencilSpecialization (1 : K)) =
      rows.rowProduct (Finset.range height) := by
  let P := pointOfHom f
  let x := Ideal.Quotient.mk P.toOperators.ideal (X PlaneVar.x)
  let y := Ideal.Quotient.mk P.toOperators.ideal (X PlaneVar.y)
  have hyI : X PlaneVar.y ^ height ∈ P.toOperators.ideal := by
    change X PlaneVar.y ^ height ∈ (homEquivChartIdeal f).val
    rw [hI]
    exact rows.X_y_pow_mem_namedIdeal
  have hyNil : IsNilpotent y := ⟨height, by
    rw [show y = Ideal.Quotient.mk P.toOperators.ideal (X PlaneVar.y) from rfl, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hyI⟩
  obtain ⟨C, _, hC⟩ := CycleForm.exists_cycle_of_commute P.x P.y P.commute
  change P.cycleForm = CycleForm.cyclePolynomial C at hC
  have hZero (p : K × K) (hp : p ∈ C) : p.2 = 0 := by
    obtain ⟨e, _, hey⟩ := CycleForm.exists_algHom_of_mem_cyclePolynomial P.toOperators.quotientBasis
      x y (P.cycleForm_eq_quotient.symm.trans hC) hp
    exact hey.symm.trans ((hyNil.map e).eq_zero)
  change P.cycleForm.map (pencilSpecialization (1 : K)) = _
  calc
    _ = P.cycleForm.map (pencilSpecialization (0 : K)) := by
      rw [hC, CycleForm.cyclePolynomial_map_pencilSpecialization,
        CycleForm.cyclePolynomial_map_pencilSpecialization]
      exact blockPolynomial_slope_eq_zero_of_vertical_zero hZero _
    _ = _ := by
      rw [show P.cycleForm = rows.chartCycleForm from rowChartPoint_cycleForm_eq rows D f hI]
      exact rows.chartCycleForm_map_horizontal

private theorem pencil_one_map_commutes {A : Type*} [CommRing A] (a : K →+* A) :
    (pencilSpecialization (1 : A)).comp (MvPolynomial.map a) =
      a.comp (pencilSpecialization (1 : K)) := by
  apply MvPolynomial.ringHom_ext
  · intro k
    simp [pencilSpecialization]
  · intro b
    simp [pencilSpecialization]

/-- The particle denominator divides the particle numerator in the actual
isospectral fibre over a split row chart. Row indices of the input chain are
zero-based, so the factor selected by beta-number `b` is `rows.polynomial b`. -/
theorem orderedChartFiber_dvd_particleNumerator_of_split_rows_over [IsAlgClosed K]
    (S : Type u) [CommRing S] [Algebra S K]
    (rows : RowPolynomials K height) (D : FerrersIndex.{u} n)
    [Algebra (CoordinateRing S (ferrersWords D)) K]
    [IsScalarTower S (CoordinateRing S (ferrersWords D)) K] (hn : 0 < n)
    (hI : (homEquivChartIdeal (IsScalarTower.toAlgHom S (CoordinateRing S (ferrersWords D)) K)).val =
      rows.namedIdeal)
    {ι : Type*} [Fintype ι] (z : ι → K) (h : ι → ℕ)
    (hsep : Function.Injective z) (hPos : ∀ j, 0 < h j) (hh : ∀ j, h j ≤ height)
    (hRows : ∀ i, rows.polynomial i =
      ∏ j ∈ Finset.univ.filter (fun j ↦ i < h j), (Polynomial.X - Polynomial.C (z j)))
    {m : ℕ} (label : Fin m ↪ OrderedLabel.{u} n) (μ : YoungDiagram) :
    (∏ i : Fin m, (Polynomial.X -
      Polynomial.C (orderedChartFiberCoordinate S D K (label i, false)))) ∣
      Polynomial.C (MvPolynomial.aeval
        (fun i ↦ orderedChartFiberCoordinate S D K (label i, true))
        (TauCeti.diagramSchurPoly m K μ)) *
        ∏ i : Fin m, (rows.polynomial (μ.betaNumber m i.val)).map
          (algebraMap K (orderedChartFiberRing S D K)) := by
  classical
  let R := orderedChartFiberRing S D K
  let a : K →+* R := algebraMap K R
  let f := IsScalarTower.toAlgHom S (CoordinateRing S (ferrersWords D)) K
  let x (i : OrderedLabel.{u} n) := orderedChartFiberCoordinate S D K (i, false)
  let y (i : OrderedLabel.{u} n) := orderedChartFiberCoordinate S D K (i, true)
  let z' (j : ι) := a (z j)
  have hx (i : OrderedLabel.{u} n) : (∏ j, (x i - z' j)) = 0 := by
    have hq : Polynomial.aeval (X PlaneVar.x : Plane (R := K)) (rows.polynomial 0) ∈
        (homEquivChartIdeal f).val := hI.symm ▸ rows.aeval_X_x_polynomial_zero_mem_namedIdeal
    have hEval := orderedChartFiberLabelEval_zero_of_mem S D K hn i hq
    have hFirst : rows.polynomial 0 = ∏ j, (Polynomial.X - Polynomial.C (z j)) := by
      rw [hRows, Finset.filter_true_of_mem (fun j _ ↦ hPos j)]
    rw [← Polynomial.aeval_algHom_apply, hFirst, map_prod] at hEval
    simpa only [map_sub, Polynomial.aeval_C, Polynomial.aeval_X, orderedChartFiberLabelEval,
      MvPolynomial.aeval_X, x, z', a] using hEval
  have hy (i : OrderedLabel.{u} n) : IsNilpotent (y i) := by
    have hq : (X PlaneVar.y : Plane (R := K)) ^ height ∈ (homEquivChartIdeal f).val :=
      hI.symm ▸ rows.X_y_pow_mem_namedIdeal
    refine ⟨height, ?_⟩
    simpa only [map_pow, orderedChartFiberLabelEval, MvPolynomial.aeval_X, y] using
      orderedChartFiberLabelEval_zero_of_mem S D K hn i hq
  have hz {j k : ι} (hne : j ≠ k) : IsUnit (z' j - z' k) := by
    change IsUnit (a (z j) - a (z k))
    rw [← map_sub]
    exact (sub_ne_zero.mpr (hsep.ne hne)).isUnit.map a.toMonoidHom
  have hC : (∏ i, (Polynomial.X - Polynomial.C (x i + y i))) =
      ∏ j, (Polynomial.X - Polynomial.C (z' j)) ^ h j := by
    have h := congrArg (fun p : Polynomial (MvPolynomial Bool R) ↦
      p.map (pencilSpecialization (1 : R))) (orderedChartFiber_cycleForm S D K)
    change (orderedPointForm (fun i ↦ (x i, y i))).map (pencilSpecialization (1 : R)) =
      ((pointOfHom f).cycleForm.map (MvPolynomial.map a)).map (pencilSpecialization (1 : R)) at h
    rw [Polynomial.map_map, pencil_one_map_commutes a, ← Polynomial.map_map,
      rowChartPoint_pencil_one_eq rows D f hI, split_rowProduct rows z _ hh hRows] at h
    rw [orderedPointForm, CycleForm.cyclePolynomial_map_pencilSpecialization] at h
    simpa only [CycleForm.blockPolynomial, orderedCycle, Multiset.map_map, Function.comp_def,
      CycleForm.pencilValue, one_mul, Finset.prod_eq_multiset_prod, Polynomial.map_multiset_prod,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, z'] using h
  have hrow (j : ι) (i : ℕ) (hi : 0 < i) (hij : i ≤ h j) :
      Polynomial.X - Polynomial.C (z' j) ∣ (rows.polynomial (i - 1)).map a := by
    have hp : Polynomial.X - Polynomial.C (z j) ∣ rows.polynomial (i - 1) := by
      rw [hRows]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    simpa only [Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, z'] using map_dvd (Polynomial.mapRingHom a) hp
  have hDvd := Column.dvd_particleNumerator_of_split_coordinates (K := K)
    x y z' h hx hy hz hC label μ (fun i ↦ (rows.polynomial (i - 1)).map a) hrow
  simpa only [Nat.add_sub_cancel, a, x, y] using hDvd

end QtSelection.Geometry.RowPolynomials
