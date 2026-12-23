import QtSelection.Geometry.Column.LengthThreeHookChart
import QtSelection.Geometry.Column.LengthThreeHookSpan
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalStabilizerImage

/-!
# The six generators span the actual ordered length-three hook algebra
-/

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart MonomialChart.Atlas MonomialChart.Representable QuadraticChart
open MvPolynomial

universe u

private abbrev hookIndexAt (_ : Type u) : FerrersIndex.{u} 3 := lengthThreeHookIndex

variable (S : Type u) [CommRing S]

local notation "D" => hookIndexAt S
local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing S D
local notation "Taut" => Plane (R := Chart) ⧸ orderedChartTautologicalIdeal S D

/-- Ordered point coordinates on the hook, labelled by the order `1,x,y`. -/
def lengthThreeHookCoordinates (i : Fin 3) (b : Bool) : Reduced :=
  reducedOrderedChartPolynomialMap S D (by decide) (X (lengthThreeHookOrdering.symm i, b))

/-- The two elements of the tautological quotient represented by the plane variables. -/
def lengthThreeHookTautologicalCoordinates (b : Bool) : Taut :=
  Ideal.Quotient.mk _ (X (if b then PlaneVar.y else PlaneVar.x))

/-- The hook quotient basis in the order `1,x,y`. -/
def lengthThreeHookTautologicalBasis : Module.Basis (Fin 3) Chart Taut :=
  (orderedChartTautologicalBasis S D).reindex lengthThreeHookOrdering

theorem lengthThreeHookTautologicalBasis_apply (i : Fin 3) :
    lengthThreeHookTautologicalBasis S i =
      ![1, lengthThreeHookTautologicalCoordinates S false, lengthThreeHookTautologicalCoordinates S true] i := by
  rw [lengthThreeHookTautologicalBasis, Module.Basis.reindex_apply]
  let f : CoordinateRing S (ferrersWords D) →ₐ[S] Chart := AlgHom.id S Chart
  change (homEquivChartIdeal f).basis (lengthThreeHookOrdering.symm i) = _
  rw [ChartIdeal.basis_apply, ferrersWords_lengthThreeHook, Equiv.apply_symm_apply]
  fin_cases i <;> simp [lengthThreeHookWords, lengthThreeHookTautologicalCoordinates, word] <;> rfl

theorem lengthThreeHookLabelMap_coordinate (i : Fin 3) (b : Bool) :
    reducedOrderedChartLabelMap S D (by decide) (lengthThreeHookOrdering.symm i)
      (lengthThreeHookTautologicalCoordinates S b) = lengthThreeHookCoordinates S i b := by
  cases b
  all_goals
    change orderedChartTautologicalQuotientAlgHom S D (by decide)
        (orderedChartLabelledInclusion S D (lengthThreeHookOrdering.symm i)
          (Ideal.Quotient.mk _ (X _))) =
      orderedChartTautologicalQuotientAlgHom S D (by decide) (Ideal.Quotient.mk _ (X _))
    rw [orderedChartLabelledInclusion_mk, orderedChartLabelRename, rename_X]
    rfl

/-- A product at one label is a scalar plus a linear combination of its coordinates. -/
theorem lengthThreeHookCoordinates_same_label_mul (i : Fin 3) (b c : Bool) :
    ∃ r x y : Chart, lengthThreeHookCoordinates S i b * lengthThreeHookCoordinates S i c =
      algebraMap Chart Reduced r +
        x • lengthThreeHookCoordinates S i false + y • lengthThreeHookCoordinates S i true := by
  let t := lengthThreeHookTautologicalCoordinates S b * lengthThreeHookTautologicalCoordinates S c
  let B := lengthThreeHookTautologicalBasis S
  let F := reducedOrderedChartLabelMap S D (by decide) (lengthThreeHookOrdering.symm i)
  refine ⟨B.repr t 0, B.repr t 1, B.repr t 2, ?_⟩
  have ht : t = (B.repr t 0) • B 0 + (B.repr t 1) • B 1 + (B.repr t 2) • B 2 := by
    simpa only [Fin.sum_univ_three] using (B.sum_repr t).symm
  calc
    _ = F t := by
      change _ = F (lengthThreeHookTautologicalCoordinates S b * lengthThreeHookTautologicalCoordinates S c)
      rw [map_mul, lengthThreeHookLabelMap_coordinate, lengthThreeHookLabelMap_coordinate]
    _ = F ((B.repr t 0) • B 0 + (B.repr t 1) • B 1 + (B.repr t 2) • B 2) := congrArg F ht
    _ = _ := by
      have h0 : B 0 = 1 := lengthThreeHookTautologicalBasis_apply S 0
      have h1 : B 1 = lengthThreeHookTautologicalCoordinates S false :=
        lengthThreeHookTautologicalBasis_apply S 1
      have h2 : B 2 = lengthThreeHookTautologicalCoordinates S true :=
        lengthThreeHookTautologicalBasis_apply S 2
      dsimp only [F]
      simp only [map_add, map_smul, h0, h1, h2, map_one, lengthThreeHookLabelMap_coordinate]
      rw [Algebra.smul_def (B.repr t 0) (1 : Reduced), mul_one]

variable [Algebra ℚ S]

/-- The total of each coordinate is a scalar on the hook chart. -/
theorem lengthThreeHookCoordinates_trace (b : Bool) :
    ∃ s : Chart, lengthThreeHookCoordinates S 0 b + lengthThreeHookCoordinates S 1 b +
      lengthThreeHookCoordinates S 2 b = algebraMap Chart Reduced s := by
  let F := reducedOrderedChartPolynomialMap S D (by decide)
  have hsum : ∃ s : Chart, (∑ j : OrderedLabel.{u} 3, F (X (j, b))) = algebraMap Chart Reduced s := by
    cases b
    · obtain ⟨r, hr⟩ := reducedOrderedChartPolynomialMap_powerSum_eq_scalar S D (by decide) 1 0
      exact ⟨r, by simpa only [polarizedPowerSum, pow_one, pow_zero, mul_one, map_sum] using hr⟩
    · obtain ⟨r, hr⟩ := reducedOrderedChartPolynomialMap_powerSum_eq_scalar S D (by decide) 0 1
      exact ⟨r, by simpa only [polarizedPowerSum, pow_one, pow_zero, one_mul, map_sum] using hr⟩
  obtain ⟨s, hs⟩ := hsum
  refine ⟨s, ?_⟩
  calc
    _ = ∑ j : Fin 3, lengthThreeHookCoordinates S j b := (Fin.sum_univ_three _).symm
    _ = ∑ j : OrderedLabel.{u} 3, F (X (j, b)) :=
      Fintype.sum_equiv lengthThreeHookOrdering.symm _ _ (fun _ ↦ rfl)
    _ = _ := hs

/-- The six indicated elements span the actual reduced ordered hook ring. -/
theorem lengthThreeHook_span_eq_top :
    Submodule.span Chart (Set.range (lengthThreeHookGenerators (lengthThreeHookCoordinates S))) = ⊤ := by
  let : Algebra ℚ Chart := ((algebraMap S Chart).comp (algebraMap ℚ S)).toAlgebra
  choose s hs using lengthThreeHookCoordinates_trace S
  let e : (Fin 3 × Bool) ≃ (OrderedLabel.{u} 3 × Bool) :=
    lengthThreeHookOrdering.symm.prodCongr (Equiv.refl Bool)
  let F := reducedOrderedChartPolynomialMap S D (by decide)
  let f := F.comp (MvPolynomial.renameEquiv Chart e).toAlgHom
  have hF : f = MvPolynomial.aeval (fun k : Fin 3 × Bool ↦ lengthThreeHookCoordinates S k.1 k.2) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, b⟩
    change F (MvPolynomial.rename (R := Chart) e (X (i, b))) =
      MvPolynomial.aeval (fun k : Fin 3 × Bool ↦ lengthThreeHookCoordinates S k.1 k.2)
        (X (i, b))
    rw [rename_X, aeval_X]
    rfl
  have hsurj : Function.Surjective f :=
    (reducedOrderedChartPolynomialMap_surjective S D (by decide)).comp
      (MvPolynomial.renameEquiv Chart e).surjective
  apply top_unique
  intro z _
  obtain ⟨p, rfl⟩ := hsurj z
  rw [hF]
  exact lengthThreeHook_aeval_mem_span (lengthThreeHookCoordinates S) s hs
    (lengthThreeHookCoordinates_same_label_mul S) p

end QtSelection.Geometry.Column
