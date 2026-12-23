import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalActualCoefficient
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedChartCanonicalDual

/-!
# Classification of the smaller family on an affine nested refinement
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u


variable (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
  (hn : 0 < n) {T : Type u} [CommRing T] [Algebra K T] (f : nestedChartRing K D E →ₐ[K] T)

local notation "B" => CoordinateRing K (ferrersWords D)
local notation "R" => nestedChartRing K D E
local notation "F[" g "]" => nestedHilbertFirstFamily K n (n + 1)
  ((Spec.map (CommRingCat.ofHom (AlgHom.toRingHom g)) ≫ nestedChartToGlobal K D E hn (Nat.succ_pos n)) ≫
    nestedHilbertInclusion K n (n + 1))

/-- The smaller member of the actual nested refinement is the original
smaller chart family evaluated at the composite coefficient map. -/
theorem nestedChartRefinement_smallFamily_eq_chartAffineFamily :
    F[f] = chartAffineFamily (f.comp (nestedChartSmallerCoeffHom K D E)) (by simp) := by
  let v := nestedChartSmallerCoeffHom K D E
  let F₀ := chartAffineFamily (n := n) (AlgHom.id K B) (by simp)
  have hR : F[AlgHom.id K (R)] = F₀.baseChange v.toRingHom := by
    rw [Category.assoc]
    exact nestedChartFirstFamily_eq_baseChange K D E hn
  obtain ⟨i, hi⟩ := ferrersWords_hasOne hn D
  calc
    F[f] = (F[AlgHom.id K (R)]).baseChange f.toRingHom :=
      (nestedChartRefinement_smallFamily K D E hn f).symm
    _ = F₀.baseChange (f.comp v).toRingHom := by
      rw [hR, AffineFamily.baseChange_comp]
      rfl
    _ = _ := (chartAffineFamily_eq_baseChange (f.comp v) (by simp) hi).symm

end QtSelection.Geometry.MonomialChart.Atlas
