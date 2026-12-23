import QtSelection.Geometry.Column.ColumnMonomialPoint
import QtSelection.Geometry.Column.UnionParameterGraph
import QtSelection.Geometry.Column.UnionCoefficientRecovery

/-!
# The actual punctual point for a triple of columns
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Polynomial

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas MonomialChart.Representable QuadraticChart Replication

universe u

variable (K : Type u) [Field K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

private abbrev columnAt (_ : Type u) (k : ℕ) : FerrersIndex.{u} k := curvilinearColumnIndex k

private def zeroColumnPoint {d : ℕ} (hd : 0 < d) :
    CoordinateRing K (ferrersWords (columnAt K d)) →ₐ[K] K :=
  curvilinearColumnPolynomialPoint hd (S := K) 0 0

private theorem zeroColumnPoint_coefficients {d : ℕ} (hd : 0 < d) :
    curvilinearColumnHomEquiv K hd (zeroColumnPoint K hd) = (0, 0) := by
  apply Prod.ext <;> funext i
  · rw [curvilinearColumnHomEquiv_left, zeroColumnPoint, curvilinearColumnPolynomialPoint_x_first]
  · rw [curvilinearColumnHomEquiv_right, zeroColumnPoint, curvilinearColumnPolynomialPoint_neg_y_last]

private theorem zeroColumnPoint_family {d : ℕ} (hd : 0 < d) :
    chartAffineFamily (n := d) (zeroColumnPoint K hd) (by simp) =
      (curvilinearColumnDiagram_card d ▸
        namedDiagramAffineFamily K (curvilinearColumnDiagram d) : AffineFamily PlaneVar K d) := by
  rw [namedDiagramAffineFamily_column_eq K hd]
  apply AffineFamily.ext
  rw [columnFamily_ideal_eq_span K d 0 hd]
  change (homEquivChartIdeal (zeroColumnPoint K hd)).val = _
  rw [zeroColumnPoint, curvilinearColumnPolynomialPoint_ideal]
  simp [curvilinearPlaneIdeal, curvilinearMonicPolynomial, curvilinearPolynomial,
    planeVerticalPolynomial]

/-- The three standard monomial column families of lengths `n`, `m`, and
`n + m` determine an actual point of the union graph closure. -/
theorem exists_monomialColumns_globalUnionGraphClosure :
    ∃ p : Spec (CommRingCat.of K) ⟶ globalUnionGraphClosure K hn hm h,
      p ≫ (globalUnionGraphMap K hn hm h).imageι =
        familyTriplePoint (S := K) hn hm h
          (curvilinearColumnDiagram_card n ▸ namedDiagramAffineFamily K (curvilinearColumnDiagram n))
          (curvilinearColumnDiagram_card m ▸ namedDiagramAffineFamily K (curvilinearColumnDiagram m))
          (curvilinearColumnDiagram_card (n + m) ▸
            namedDiagramAffineFamily K (curvilinearColumnDiagram (n + m))) := by
  let f := zeroColumnPoint K hn
  let g := zeroColumnPoint K hm
  let k := zeroColumnPoint K h
  have hf := zeroColumnPoint_coefficients K hn
  have hg := zeroColumnPoint_coefficients K hm
  have hk := zeroColumnPoint_coefficients K h
  obtain ⟨t, ht⟩ := exists_unionCoefficientLift hn hm h f g k
    (by rw [hk, hf, hg]; simp [curvilinearMonicPolynomial, curvilinearPolynomial, pow_add])
    (by rw [hk, hf]; simp [curvilinearPolynomial])
    (by rw [hk, hg]; simp [curvilinearPolynomial])
  obtain ⟨a, ha⟩ := exists_curvilinearUnionParameterToGraph K hn hm h
  let s := Spec.map (CommRingCat.ofHom t.toRingHom)
  have hs : s ≫ curvilinearUnionParameterImmersion K hn hm h =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.productMap
        (Algebra.TensorProduct.productMap f g) k).toRingHom) := by
    rw [curvilinearUnionParameterImmersion, spec_algHom_comp, ht]
  refine ⟨s ≫ a, ?_⟩
  rw [Category.assoc, ha, ← Category.assoc, hs, curvilinearColumnChartTriple_toAmbient,
    zeroColumnPoint_family, zeroColumnPoint_family, zeroColumnPoint_family]

/-- The monomial triple belongs to the actual graph restriction over the
three column charts. -/
theorem exists_monomialColumns_curvilinearGraphRestriction :
    ∃ p : Spec (CommRingCat.of K) ⟶ CurvilinearGraphRestriction K hn hm h,
      p ≫ pullback.snd _ _ ≫ (globalUnionGraphMap K hn hm h).imageι =
        familyTriplePoint (S := K) hn hm h
          (curvilinearColumnDiagram_card n ▸ namedDiagramAffineFamily K (curvilinearColumnDiagram n))
          (curvilinearColumnDiagram_card m ▸ namedDiagramAffineFamily K (curvilinearColumnDiagram m))
          (curvilinearColumnDiagram_card (n + m) ▸
            namedDiagramAffineFamily K (curvilinearColumnDiagram (n + m))) := by
  obtain ⟨p, hp⟩ := exists_monomialColumns_globalUnionGraphClosure K hn hm h
  let f := zeroColumnPoint K hn
  let g := zeroColumnPoint K hm
  let k := zeroColumnPoint K h
  let q := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.productMap
    (Algebra.TensorProduct.productMap f g) k).toRingHom)
  have hq : q ≫ curvilinearTripleToAmbient K hn hm h =
      p ≫ (globalUnionGraphMap K hn hm h).imageι := by
    rw [hp, show q ≫ curvilinearTripleToAmbient K hn hm h = _ from
      curvilinearColumnChartTriple_toAmbient K hn hm h f g k,
      zeroColumnPoint_family, zeroColumnPoint_family, zeroColumnPoint_family]
  let a := pullback.lift q p hq
  exact ⟨a, (pullback.lift_snd_assoc q p hq _).trans hp⟩

end QtSelection.Geometry.Column
