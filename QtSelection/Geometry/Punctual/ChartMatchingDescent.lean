import QtSelection.Geometry.Punctual.ChartBaseMatching

/-!
# Descent of the output presentation along ordered matching
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open MvPolynomial Representable

universe u

variable (K : Type u) [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]

local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "C" => orderedChartFiberRing K L R
local notation "Labels" => MvPolynomial (OrderedLabel (n + m) × Bool) R

/-- Vanishing of all matching relations gives a unique label-compatible map
from the ordered output algebra. -/
theorem orderedChartMatchingIdeal_eq_bot_iff :
    orderedChartMatchingIdeal K D E L R = ⊥ ↔
      ∃! f : C →ₐ[R] A ⊗[R] B,
        f.comp (orderedChartFiberEval K L R) = orderedChartInputEval K D E R := by
  let input : Labels →ₐ[R] A ⊗[R] B := orderedChartInputEval K D E R
  let output : Labels →ₐ[R] C := orderedChartFiberEval K L R
  let hSurj : Function.Surjective output := orderedChartFiberEval_surjective K L R
  have hh := @orderedRelationMap_eq_bot_iff_existsUnique_descent R Labels (A ⊗[R] B) C
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
  exact hh input output hSurj

end QtSelection.Geometry.MonomialChart.Atlas
