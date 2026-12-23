import QtSelection.Geometry.Column.LengthThreeHookActualSpan

/-!
# Moments of determinant alternation on the length-three hook

In the basis order `1,x₀,y₀,x₁,y₁,x₀y₁-x₁y₀`, the entries of the
multiplication pairing below the antidiagonal vanish, and the antidiagonal
has entries `2,1,-1,-1,1,2`.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.Column

open MonomialChart MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

private abbrev hookIndexAt (_ : Type u) : FerrersIndex.{u} 3 := lengthThreeHookIndex

variable (S : Type u) [CommRing S]

local notation "D" => hookIndexAt S
local notation "positiveThree" => (show 0 < 3 by decide)
local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing S D
local notation "Taut" => Plane (R := Chart) ⧸ orderedChartTautologicalIdeal S D
local notation "qMap" => orderedChartTautologicalQuotientAlgHom S D positiveThree
local notation "B" => lengthThreeHookTautologicalBasis S
local notation "coords" => lengthThreeHookCoordinates S
local notation "coordTaut" => lengthThreeHookTautologicalCoordinates S
local notation "g" => lengthThreeHookGenerators coords

private abbrev hookLabelMap (i : Fin 3) : Taut →ₐ[Chart] Reduced :=
  reducedOrderedChartLabelMap S D positiveThree (lengthThreeHookOrdering.symm i)

private theorem lengthThreeHook_alternate_pure (τ : Reduced →ₗ[Chart] Chart)
    (hτ : τ.comp (qMap).toLinearMap = orderedChartAlternate S D) (x y z : Taut) :
    τ (hookLabelMap S 0 x * hookLabelMap S 1 y * hookLabelMap S 2 z) = (B).det ![x, y, z] := by
  let w : Fin 3 → Taut := ![x, y, z]
  let e : OrderedLabel.{u} 3 ≃ Fin 3 := lengthThreeHookOrdering
  let f (i : OrderedLabel.{u} 3) := orderedChartLabelledInclusion S D i (w (e i))
  have hprod : qMap (∏ i, f i) = hookLabelMap S 0 x * hookLabelMap S 1 y * hookLabelMap S 2 z := by
    rw [map_prod]
    calc
      _ = ∏ i : Fin 3, qMap (f (e.symm i)) :=
        (Fintype.prod_equiv e.symm (fun i : Fin 3 ↦ qMap (f (e.symm i)))
          (fun i : OrderedLabel.{u} 3 ↦ qMap (f i)) (fun _ ↦ rfl)).symm
      _ = ∏ i : Fin 3, hookLabelMap S i (w i) := by
        apply Finset.prod_congr rfl
        intro i _
        change qMap (orderedChartLabelledInclusion S D (e.symm i) (w (e (e.symm i)))) = _
        rw [Equiv.apply_symm_apply]
        rfl
      _ = _ := Fin.prod_univ_three _
  rw [← hprod]
  calc
    _ = orderedChartAlternate S D (∏ i, f i) := DFunLike.congr_fun hτ _
    _ = (orderedChartTautologicalBasis S D).det (w ∘ lengthThreeHookOrdering) :=
      orderedChartAlternate_product S D _
    _ = _ := (Module.Basis.det_reindex _ w lengthThreeHookOrdering).symm

private theorem lengthThreeHook_alternate_first (τ : Reduced →ₗ[Chart] Chart)
    (hτ : τ.comp (qMap).toLinearMap = orderedChartAlternate S D) (x : Taut) : τ (hookLabelMap S 0 x) = 0 := by
  have h := lengthThreeHook_alternate_pure S τ hτ x 1 1
  rw [map_one, map_one, mul_one, mul_one] at h
  exact h.trans ((B).det.map_eq_zero_of_eq ![x, 1, 1] (i := 1) (j := 2) rfl (by decide))

private theorem lengthThreeHook_alternate_second (τ : Reduced →ₗ[Chart] Chart)
    (hτ : τ.comp (qMap).toLinearMap = orderedChartAlternate S D) (y : Taut) : τ (hookLabelMap S 1 y) = 0 := by
  have h := lengthThreeHook_alternate_pure S τ hτ 1 y 1
  rw [map_one, map_one, one_mul, mul_one] at h
  exact h.trans ((B).det.map_eq_zero_of_eq ![1, y, 1] (i := 0) (j := 2) rfl (by decide))

private theorem lengthThreeHook_alternate_one (τ : Reduced →ₗ[Chart] Chart)
    (hτ : τ.comp (qMap).toLinearMap = orderedChartAlternate S D) : τ 1 = 0 := by
  simpa only [map_one] using lengthThreeHook_alternate_first S τ hτ 1

private theorem lengthThreeHook_alternate_coord_first (τ : Reduced →ₗ[Chart] Chart)
    (hτ : τ.comp (qMap).toLinearMap = orderedChartAlternate S D) (b : Bool) : τ (coords 0 b) = 0 := by
  rw [← lengthThreeHookLabelMap_coordinate]
  exact lengthThreeHook_alternate_first S τ hτ _

private theorem lengthThreeHook_alternate_coord_second (τ : Reduced →ₗ[Chart] Chart)
    (hτ : τ.comp (qMap).toLinearMap = orderedChartAlternate S D) (b : Bool) : τ (coords 1 b) = 0 := by
  rw [← lengthThreeHookLabelMap_coordinate]
  exact lengthThreeHook_alternate_second S τ hτ _

private theorem lengthThreeHook_alternate_same_label (τ : Reduced →ₗ[Chart] Chart)
    (hτ : τ.comp (qMap).toLinearMap = orderedChartAlternate S D) (b c : Bool) : τ (coords 0 b * coords 0 c) = 0 := by
  rw [← lengthThreeHookLabelMap_coordinate S 0 b, ← lengthThreeHookLabelMap_coordinate S 0 c, ← map_mul]
  exact lengthThreeHook_alternate_first S τ hτ _

private theorem lengthThreeHook_alternate_same_axis (τ : Reduced →ₗ[Chart] Chart)
    (hτ : τ.comp (qMap).toLinearMap = orderedChartAlternate S D) (b : Bool) : τ (coords 0 b * coords 1 b) = 0 := by
  rw [← lengthThreeHookLabelMap_coordinate S 0 b, ← lengthThreeHookLabelMap_coordinate S 1 b]
  have h := lengthThreeHook_alternate_pure S τ hτ (coordTaut b) (coordTaut b) 1
  rw [map_one, mul_one] at h
  exact h.trans ((B).det.map_eq_zero_of_eq ![coordTaut b, coordTaut b, 1] (i := 0) (j := 1) rfl (by decide))

private theorem lengthThreeHook_alternate_xy (τ : Reduced →ₗ[Chart] Chart)
    (hτ : τ.comp (qMap).toLinearMap = orderedChartAlternate S D) : τ (coords 0 false * coords 1 true) = 1 := by
  rw [← lengthThreeHookLabelMap_coordinate S 0 false, ← lengthThreeHookLabelMap_coordinate S 1 true]
  have h := lengthThreeHook_alternate_pure S τ hτ (coordTaut false) (coordTaut true) 1
  rw [map_one, mul_one] at h
  refine h.trans ?_
  have h0 : B 0 = 1 := lengthThreeHookTautologicalBasis_apply S 0
  have h1 : B 1 = coordTaut false := lengthThreeHookTautologicalBasis_apply S 1
  have h2 : B 2 = coordTaut true := lengthThreeHookTautologicalBasis_apply S 2
  rw [← h0, ← h1, ← h2]
  simp [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply, Module.Basis.repr_self]

private theorem lengthThreeHook_alternate_yx (τ : Reduced →ₗ[Chart] Chart)
    (hτ : τ.comp (qMap).toLinearMap = orderedChartAlternate S D) : τ (coords 0 true * coords 1 false) = -1 := by
  rw [← lengthThreeHookLabelMap_coordinate S 0 true, ← lengthThreeHookLabelMap_coordinate S 1 false]
  have h := lengthThreeHook_alternate_pure S τ hτ (coordTaut true) (coordTaut false) 1
  rw [map_one, mul_one] at h
  refine h.trans ?_
  have h0 : B 0 = 1 := lengthThreeHookTautologicalBasis_apply S 0
  have h1 : B 1 = coordTaut false := lengthThreeHookTautologicalBasis_apply S 1
  have h2 : B 2 = coordTaut true := lengthThreeHookTautologicalBasis_apply S 2
  rw [← h0, ← h1, ← h2]
  simp [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply, Module.Basis.repr_self]

private theorem lengthThreeHook_alternate_det (τ : Reduced →ₗ[Chart] Chart)
    (hτ : τ.comp (qMap).toLinearMap = orderedChartAlternate S D) : τ (g 5) = 2 := by
  change τ (coords 0 false * coords 1 true - coords 1 false * coords 0 true) = _
  rw [map_sub, lengthThreeHook_alternate_xy S τ hτ, mul_comm (coords 1 false),
    lengthThreeHook_alternate_yx S τ hτ]
  ring

private theorem generator_pairing_below_zero {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (a : Fin 3 → Bool → A) (tr : A →ₗ[R] R) (hOne : tr 1 = 0)
    (hFirst : ∀ b, tr (a 0 b) = 0) (hSecond : ∀ b, tr (a 1 b) = 0)
    (hSameLabel : ∀ b c, tr (a 0 b * a 0 c) = 0)
    (hSameAxis : ∀ b, tr (a 0 b * a 1 b) = 0)
    (i j : Fin 6) (hij : i.val + j.val < 5) :
    tr (lengthThreeHookGenerators a i * lengthThreeHookGenerators a j) = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals simp [lengthThreeHookGenerators]
  all_goals first
    | exact hOne
    | exact hFirst _
    | exact hSecond _
    | exact hSameLabel _ _
    | exact hSameAxis _
    | rw [mul_comm]; exact hSameAxis _

/-- Entries below the antidiagonal of the hook generator pairing vanish. -/
theorem lengthThreeHook_pairing_below_antidiagonal (τ : Reduced →ₗ[Chart] Chart)
    (hτ : τ.comp (qMap).toLinearMap = orderedChartAlternate S D) (i j : Fin 6) (hij : i.val + j.val < 5) :
    τ (g i * g j) = 0 :=
  generator_pairing_below_zero coords τ (lengthThreeHook_alternate_one S τ hτ)
    (lengthThreeHook_alternate_coord_first S τ hτ) (lengthThreeHook_alternate_coord_second S τ hτ)
    (lengthThreeHook_alternate_same_label S τ hτ) (lengthThreeHook_alternate_same_axis S τ hτ) i j hij

/-- The antidiagonal entries of the hook generator pairing are units when two is a unit. -/
theorem lengthThreeHook_pairing_antidiagonal_isUnit (τ : Reduced →ₗ[Chart] Chart)
    (hτ : τ.comp (qMap).toLinearMap = orderedChartAlternate S D) (hTwo : IsUnit (2 : Chart)) (i : Fin 6) :
    IsUnit (τ (g i * g i.rev)) := by
  fin_cases i
  · change IsUnit (τ (1 * g 5))
    rw [one_mul, lengthThreeHook_alternate_det S τ hτ]
    exact hTwo
  · change IsUnit (τ (coords 0 false * coords 1 true))
    rw [lengthThreeHook_alternate_xy S τ hτ]
    exact isUnit_one
  · change IsUnit (τ (coords 0 true * coords 1 false))
    rw [lengthThreeHook_alternate_yx S τ hτ]
    exact (isUnit_one : IsUnit (1 : Chart)).neg
  · change IsUnit (τ (coords 1 false * coords 0 true))
    rw [mul_comm, lengthThreeHook_alternate_yx S τ hτ]
    exact (isUnit_one : IsUnit (1 : Chart)).neg
  · change IsUnit (τ (coords 1 true * coords 0 false))
    rw [mul_comm, lengthThreeHook_alternate_xy S τ hτ]
    exact isUnit_one
  · change IsUnit (τ (g 5 * 1))
    rw [mul_one, lengthThreeHook_alternate_det S τ hτ]
    exact hTwo

end QtSelection.Geometry.Column
