import QtSelection.Geometry.Column.CurvilinearUnionIdeal
import QtSelection.Geometry.Column.SplittingCurvilinearChartData
import QtSelection.Geometry.Column.UnionParameterAmbient
import QtSelection.Geometry.Column.UnionResultant

/-!
# The curvilinear parameter space maps into the actual union graph
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Polynomial

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

private theorem curvilinearColumnPolynomialPoint_coefficients {S R : Type u}
    [CommRing S] [CommRing R] [Algebra S R] {n : ℕ} (hn : 0 < n) (a b : Fin n → R) :
    curvilinearColumnHomEquiv S hn (curvilinearColumnPolynomialPoint hn (S := S) a b) = (a, b) := by
  apply Prod.ext <;> funext i
  · rw [curvilinearColumnHomEquiv_left, curvilinearColumnPolynomialPoint_x_first]
  · rw [curvilinearColumnHomEquiv_right, curvilinearColumnPolynomialPoint_neg_y_last]

private theorem polynomialPoint_baseChange {S R A : Type u} [CommRing S] [CommRing R] [CommRing A]
    [Algebra S R] [Algebra S A] {n : ℕ} (hn : 0 < n) (a b : Fin n → R) (t : R →ₐ[S] A) :
    (chartAffineFamily (n := n) (curvilinearColumnPolynomialPoint hn (S := S) a b) (by simp)).baseChange
      t.toRingHom =
      chartAffineFamily (n := n) (curvilinearColumnPolynomialPoint hn (S := S) (t ∘ a) (t ∘ b)) (by simp) := by
  obtain ⟨i, hi⟩ := ferrersWords_hasOne hn (curvilinearColumnIndex n : FerrersIndex.{u} n)
  rw [← chartAffineFamily_comp t _ _ hi]
  congr 1
  apply (curvilinearColumnHomEquiv S hn).injective
  rw [curvilinearColumnHomEquiv_natural, curvilinearColumnPolynomialPoint_coefficients,
    curvilinearColumnPolynomialPoint_coefficients]

variable (K : Type u) [Field K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "R" => CurvilinearUnionRing K n m
local notation "c" => curvilinearUniversalUnion (n := n) (m := m) K
private abbrev columnIndexAt (_ : Type u) (d : ℕ) : FerrersIndex.{u} d := curvilinearColumnIndex d
local notation "D" => columnIndexAt K n
local notation "E" => columnIndexAt K m

/-- The entire parameter space factors through the actual schematic union
graph closure, including parameter points with coincident vertical roots. -/
theorem exists_curvilinearUnionParameterToGraph :
    ∃ a : Spec (CommRingCat.of R) ⟶ globalUnionGraphClosure K hn hm h,
      a ≫ (globalUnionGraphMap K hn hm h).imageι =
        curvilinearUnionParameterImmersion K hn hm h ≫ curvilinearTripleToAmbient K hn hm h := by
  let Δ := curvilinearUnionResultant K (n := n) (m := m)
  let B := Localization.Away Δ
  have hΔ : Δ ≠ 0 := curvilinearUnionResultant_ne_zero K
  let hDom : IsDomain B := Localization.Away.isDomain hΔ
  let hAlg : Algebra K B := ((algebraMap R B).comp (algebraMap K R)).toAlgebra
  let t : R →ₐ[K] B := ⟨algebraMap R B, fun _ ↦ rfl⟩
  let F := chartAffineFamily (n := n) (curvilinearUnionFirstPoint K (m := m) hn) (by simp)
  let G := chartAffineFamily (n := m) (curvilinearUnionSecondPoint K (n := n) hm) (by simp)
  let H := chartAffineFamily (n := n + m) (curvilinearUnionOutputPoint K h) (by simp)
  let F' := chartAffineFamily (n := n) (curvilinearColumnPolynomialPoint hn (S := K)
    (t ∘ (c).firstHorizontal) (t ∘ (c).firstVertical)) (by simp)
  let G' := chartAffineFamily (n := m) (curvilinearColumnPolynomialPoint hm (S := K)
    (t ∘ (c).secondHorizontal) (t ∘ (c).secondVertical)) (by simp)
  let H' := chartAffineFamily (n := n + m) (curvilinearColumnPolynomialPoint h (S := K)
    (t ∘ (c).outputHorizontal) (t ∘ (c).outputVertical)) (by simp)
  let P := (c).firstPolynomial.map t.toRingHom
  let Q := (c).secondPolynomial.map t.toRingHom
  let a := (c).horizontalPolynomial.map t.toRingHom
  have hMonicP : ((c).firstPolynomial).Monic := curvilinearMonicPolynomial_monic R _
  have hMonicQ : ((c).secondPolynomial).Monic := curvilinearMonicPolynomial_monic R _
  have hPQ : IsCoprime P Q :=
    curvilinearUnionResultant_coprime_after_map K t.toRingHom
      (IsLocalization.Away.algebraMap_isUnit Δ)
  have hF : F'.ideal = curvilinearPlaneIdeal (a %ₘ P) P := by
    change (homEquivChartIdeal (curvilinearColumnPolynomialPoint hn (S := K)
      (t.toRingHom ∘ (c).firstHorizontal) (t.toRingHom ∘ (c).firstVertical))).val = _
    rw [curvilinearColumnPolynomialPoint_ideal, ← curvilinearPolynomial_map,
      ← curvilinearMonic_map, (c).firstHorizontal_polynomial hn,
      Polynomial.map_modByMonic t.toRingHom hMonicP]
    rfl
  have hG : G'.ideal = curvilinearPlaneIdeal (a %ₘ Q) Q := by
    change (homEquivChartIdeal (curvilinearColumnPolynomialPoint hm (S := K)
      (t.toRingHom ∘ (c).secondHorizontal) (t.toRingHom ∘ (c).secondVertical))).val = _
    rw [curvilinearColumnPolynomialPoint_ideal, ← curvilinearPolynomial_map,
      ← curvilinearMonic_map, (c).secondHorizontal_polynomial hm,
      Polynomial.map_modByMonic t.toRingHom hMonicQ]
    rfl
  have hH : H'.ideal = curvilinearPlaneIdeal a (P * Q) := by
    change (homEquivChartIdeal (curvilinearColumnPolynomialPoint h (S := K)
      (t.toRingHom ∘ (c).outputHorizontal) (t.toRingHom ∘ (c).outputVertical))).val = _
    rw [curvilinearColumnPolynomialPoint_ideal, ← curvilinearPolynomial_map,
      ← curvilinearMonic_map, (c).outputVertical_polynomial, Polynomial.map_mul]
    rfl
  have hc : IsCoprime F'.ideal G'.ideal := by
    rw [hF, hG]
    exact curvilinearPlaneIdeal_isCoprime _ _ _ _ hPQ
  have hDisjoint : H' = F'.disjointUnion G' hc := by
    apply AffineFamily.ext
    rw [AffineFamily.disjointUnion_ideal, hF, hG, hH, curvilinearPlaneIdeal_inf_eq _ _ _ hPQ]
  obtain ⟨q, hq⟩ := exists_familyTriplePoint_factor_disjointUnion (S := K) hn hm h
    F' G' D E (homEquivChartIdeal _).property (homEquivChartIdeal _).property hc
  have hLeft : F.baseChange t.toRingHom = F' := polynomialPoint_baseChange hn _ _ t
  have hRight : G.baseChange t.toRingHom = G' := polynomialPoint_baseChange hm _ _ t
  have hOut : H.baseChange t.toRingHom = H' := polynomialPoint_baseChange h _ _ t
  have hNat := familyTriplePoint_natural (S := K) hn hm h F G H t
  rw [hLeft, hRight, hOut, hDisjoint] at hNat
  let j := principalMap Δ
  let hDense : IsSchemeTheoreticallyDominant j := principalMap_isSchemeTheoreticallyDominant hΔ
  rw [curvilinearUnionParameterImmersion_toAmbient]
  exact exists_factor_globalUnionGraphClosure_of_dominant (S := K) hn hm h
    j (familyTriplePoint hn hm h F G H) q (hq.trans hNat)

/-- The actual restriction of the graph closure to the three column charts. -/
abbrev CurvilinearGraphRestriction : Scheme.{u} :=
  pullback (curvilinearTripleToAmbient K hn hm h) (globalUnionGraphMap K hn hm h).imageι

/-- The parameter space embeds as a closed subscheme of this actual chart
restriction of the union graph. -/
theorem exists_curvilinearParameterIntoGraphRestriction :
    ∃ a : Spec (CommRingCat.of R) ⟶ CurvilinearGraphRestriction K hn hm h,
      IsClosedImmersion a ∧ a ≫ pullback.fst _ _ = curvilinearUnionParameterImmersion K hn hm h := by
  obtain ⟨b, hb⟩ := exists_curvilinearUnionParameterToGraph K hn hm h
  let f := curvilinearUnionParameterImmersion K hn hm h
  let g := curvilinearTripleToAmbient K hn hm h
  let i := (globalUnionGraphMap K hn hm h).imageι
  let a := pullback.lift f b hb.symm
  have ha : a ≫ pullback.fst g i = f := pullback.lift_fst _ _ _
  let : IsClosedImmersion (a ≫ pullback.fst g i) := ha ▸ inferInstanceAs (IsClosedImmersion f)
  exact ⟨a, IsClosedImmersion.of_comp_isClosedImmersion a (pullback.fst g i), ha⟩

end QtSelection.Geometry.Column
