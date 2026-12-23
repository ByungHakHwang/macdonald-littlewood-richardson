import QtSelection.Geometry.Column.SplittingCurvilinearPresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.Rank

/-!
# The isospectral rank over the curvilinear Hilbert chart
-/

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart MonomialChart.Atlas MonomialChart.Representable
open Polynomial
open scoped Polynomial

universe u

private abbrev columnIndexAt (_ : Type u) (n : ℕ) : FerrersIndex.{u} n := curvilinearColumnIndex n

variable (S : Type u) [CommRing S] {n : ℕ} (hn : 0 < n)

local notation "D" => columnIndexAt S n
local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing S D
local notation "P" => CurvilinearOrderedPolynomialRing S n

private def chartMonic : Chart[X] :=
  curvilinearMonicPolynomial Chart (curvilinearColumnVerticalCoefficients S hn)

private def horizontal (i : Fin n) : P := MvPolynomial.X (.inl i)
private def rootVariable (i : Fin n) : P := MvPolynomial.X (.inr i)
private def lower (i : Fin n) : P := (splittingProduct (rootVariable S)).coeff i.val

private theorem chartMonic_map :
    (chartMonic S hn).map (curvilinearOrderedChartEval S hn).toRingHom =
      splittingProduct (rootVariable S) := by
  have he : (curvilinearOrderedChartEval S hn).toRingHom ∘
      curvilinearColumnVerticalCoefficients S hn = lower S := by
    funext i
    exact curvilinearColumnPolynomialPoint_apply_vertical hn (S := S) (horizontal S) (lower S) i
  have hMap : (chartMonic S hn).map (curvilinearOrderedChartEval S hn).toRingHom =
      curvilinearMonicPolynomial P ((curvilinearOrderedChartEval S hn).toRingHom ∘
        curvilinearColumnVerticalCoefficients S hn) := by
    simp only [chartMonic, curvilinearMonicPolynomial, curvilinearPolynomial, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Function.comp_apply]
  exact hMap.trans ((congrArg (curvilinearMonicPolynomial P) he).trans
    (curvilinearMonic_coeff_splittingProduct (rootVariable S)))

/-- The polynomial coordinates on the ordered chart realize the universal
splitting algebra of the actual monic relation. -/
private def parameterSplittingEquiv :
    letI := curvilinearOrderedChartAlgebra S hn
    SplittingAlgebra n (chartMonic S hn) ≃ₐ[Chart] P := by
  letI := curvilinearOrderedChartAlgebra S hn
  let p := chartMonic S hn
  let T := SplittingAlgebra n p
  letI : IsScalarTower S Chart P := IsScalarTower.of_algebraMap_eq fun c ↦
    ((curvilinearOrderedChartEval S hn).commutes c).symm
  let u := splittingCoordinate (n := n) p
  let forward : T →ₐ[Chart] P := splittingLift p (rootVariable S) (chartMonic_map S hn)
  let π := IsScalarTower.toAlgHom S Chart T
  let a := curvilinearColumnHorizontalCoefficients S hn
  let b := curvilinearColumnVerticalCoefficients S hn
  let back : P →ₐ[S] T := MvPolynomial.aeval (Sum.elim (π ∘ a) u)
  have hBackA (i : Fin n) : back (horizontal S i) = π (a i) := MvPolynomial.aeval_X _ _
  have hBackU (i : Fin n) : back (rootVariable S i) = u i := MvPolynomial.aeval_X _ _
  have hBackB (i : Fin n) : back (lower S i) = π (b i) := by
    have hY : back.toRingHom ∘ rootVariable S = u := funext hBackU
    change back.toRingHom ((splittingProduct (rootVariable S)).coeff i.val) = _
    rw [← Polynomial.coeff_map, splittingProduct_map, hY, ← map_eq_splittingProduct_coordinate,
      Polynomial.coeff_map]
    change algebraMap Chart T ((curvilinearMonicPolynomial Chart b).coeff i.val) =
      algebraMap Chart T (b i)
    exact congrArg (algebraMap Chart T) (curvilinearMonicPolynomial_coeff b i)
  have hBack : back.comp (curvilinearOrderedChartEval S hn) = π := by
    apply (curvilinearColumnHomEquiv S hn (A := T)).injective
    have hL := curvilinearColumnHomEquiv_natural S hn (curvilinearOrderedChartEval S hn) back
    have hR := curvilinearColumnHomEquiv_natural S hn (AlgHom.id S Chart) π
    rw [AlgHom.comp_id] at hR
    rw [hL, hR, curvilinearOrderedChartEval_coefficients]
    apply Prod.ext <;> funext i
    · change back (horizontal S i) = _
      rw [hBackA]
      exact congrArg π (curvilinearColumnHomEquiv_left S hn (AlgHom.id S Chart) i).symm
    · change back (lower S i) = _
      rw [hBackB]
      exact congrArg π (curvilinearColumnHomEquiv_right S hn (AlgHom.id S Chart) i).symm
  let backward : P →ₐ[Chart] T :=
    { __ := back.toRingHom
      commutes' := fun c ↦ DFunLike.congr_fun hBack c }
  refine AlgEquiv.ofAlgHom forward backward ?_ ?_
  · have hId : (forward.restrictScalars S).comp back = AlgHom.id S P := by
      apply MvPolynomial.algHom_ext
      rintro (i | i)
      · change forward (back (horizontal S i)) = horizontal S i
        rw [hBackA]
        change forward (algebraMap Chart T (a i)) = _
        rw [forward.commutes]
        exact curvilinearColumnPolynomialPoint_apply_horizontal hn (S := S) (horizontal S) (lower S) i
      · change forward (back (rootVariable S i)) = rootVariable S i
        rw [hBackU]
        exact splittingLift_coordinate p (rootVariable S) (chartMonic_map S hn) i
    exact AlgHom.ext fun z ↦ DFunLike.congr_fun hId z
  · apply splittingAlgHom_ext
    intro i
    change back (forward (u i)) = u i
    rw [show forward (u i) = rootVariable S i from
      splittingLift_coordinate p (rootVariable S) (chartMonic_map S hn) i, hBackU]

variable [IsDomain S]

include hn

/-- The reduced ordered curvilinear chart is the ordered splitting algebra of
the monic vertical relation over the actual Hilbert chart. -/
def curvilinearReducedChartSplittingEquiv :
    SplittingAlgebra n (curvilinearMonicPolynomial Chart (curvilinearColumnVerticalCoefficients S hn)) ≃ₐ[Chart]
      Reduced :=
  let _ := curvilinearOrderedChartAlgebra S hn
  (parameterSplittingEquiv S hn).trans (curvilinearReducedChartPolynomialEquiv S hn).symm

@[simp]
theorem curvilinearReducedChartSplittingEquiv_coordinate (i : Fin n) :
    curvilinearReducedChartSplittingEquiv S hn
      (splittingCoordinate (n := n)
        (curvilinearMonicPolynomial Chart (curvilinearColumnVerticalCoefficients S hn)) i) =
      curvilinearReducedChartCoordinate S (Equiv.ulift.symm i) true := by
  let _ := curvilinearOrderedChartAlgebra S hn
  let e := curvilinearReducedChartPolynomialEquiv S hn
  apply e.injective
  have he : e (curvilinearReducedChartCoordinate S (Equiv.ulift.symm i) true) = rootVariable S i :=
    curvilinearReducedChartPolynomialEquiv_apply_y S hn _
  rw [he]
  change e (e.symm ((parameterSplittingEquiv S hn) (splittingCoordinate (chartMonic S hn) i))) = _
  rw [AlgEquiv.apply_symm_apply]
  unfold parameterSplittingEquiv
  exact splittingLift_coordinate (chartMonic S hn) (rootVariable S) (chartMonic_map S hn) i

/-- The actual reduced isospectral ring over the curvilinear chart is finite free,
with `n!` basis vectors over the Hilbert chart. -/
theorem curvilinearReducedChart_hasBasis : Nonempty (Module.Basis (Fin n.factorial) Chart Reduced) := by
  let c : Chart ≃ₐ[S] P := curvilinearColumnChartRingEquiv S hn
  let : Nontrivial Chart := c.symm.injective.nontrivial
  have hm : (chartMonic S hn).Monic := curvilinearMonicPolynomial_monic _ _
  have hd : (chartMonic S hn).natDegree = n := by
    rw [chartMonic, curvilinearMonicPolynomial, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    rw [degree_X_pow]
    exact curvilinearPolynomial_degree_lt _ _
  obtain ⟨b⟩ := splittingAlgebra_hasBasis n Chart (chartMonic S hn) hm hd
  let : Algebra Chart P := curvilinearOrderedChartAlgebra S hn
  let e := (parameterSplittingEquiv S hn).trans (curvilinearReducedChartPolynomialEquiv S hn).symm
  exact ⟨b.map e.toLinearEquiv⟩

theorem curvilinearReducedChart_free : Module.Free Chart Reduced := by
  obtain ⟨b⟩ := curvilinearReducedChart_hasBasis S hn
  exact Module.Free.of_basis b

theorem curvilinearReducedChart_finite : Module.Finite Chart Reduced := by
  obtain ⟨b⟩ := curvilinearReducedChart_hasBasis S hn
  exact Module.Finite.of_basis b

theorem curvilinearReducedChart_rankAtStalk (p : PrimeSpectrum Chart) :
    Module.rankAtStalk (R := Chart) Reduced p = n.factorial := by
  obtain ⟨b⟩ := curvilinearReducedChart_hasBasis S hn
  let : Module.Free Chart Reduced := Module.Free.of_basis b
  let : Module.Finite Chart Reduced := Module.Finite.of_basis b
  let : Nontrivial Chart := p.nontrivial
  rw [Module.rankAtStalk_eq_finrank_of_free, Module.finrank_eq_card_basis b, Fintype.card_fin]
  rfl

end QtSelection.Geometry.Column
