import QtSelection.Geometry.Character.TripleChartGermScale
import QtSelection.Geometry.Punctual.OrderedTripleHilbertChart

/-!
# Matching charts in the canonical triple Ferrers coordinates
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

set_option maxSynthPendingDepth 4

variable (K : Type u) [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))

local notation "R" => TripleChartRing K D E L
local notation "D₀" => CoordinateRing K (ferrersWords D)
local notation "E₀" => CoordinateRing K (ferrersWords E)
local notation "L₀" => CoordinateRing K (ferrersWords L)

@[instance_reducible]
def tripleChartLeftAlgebra : Algebra D₀ R :=
  (tripleChartLeftFactor K D E L).toRingHom.toAlgebra

@[instance_reducible]
def tripleChartMiddleAlgebra : Algebra E₀ R :=
  (tripleChartMiddleFactor K D E L).toRingHom.toAlgebra

@[instance_reducible]
def tripleChartOutputAlgebra : Algebra L₀ R :=
  (tripleChartOutputFactor K D E L).toRingHom.toAlgebra

attribute [local instance] tripleChartLeftAlgebra tripleChartMiddleAlgebra tripleChartOutputAlgebra

theorem tripleChartLeft_isScalarTower :
    @IsScalarTower K D₀ R (inferInstance : Algebra K D₀).toSMul
      (tripleChartLeftAlgebra K D E L).toSMul (inferInstance : Algebra K R).toSMul :=
  IsScalarTower.of_algebraMap_eq fun k ↦ ((tripleChartLeftFactor K D E L).commutes k).symm

theorem tripleChartMiddle_isScalarTower :
    @IsScalarTower K E₀ R (inferInstance : Algebra K E₀).toSMul
      (tripleChartMiddleAlgebra K D E L).toSMul (inferInstance : Algebra K R).toSMul :=
  IsScalarTower.of_algebraMap_eq fun k ↦ ((tripleChartMiddleFactor K D E L).commutes k).symm

theorem tripleChartOutput_isScalarTower :
    @IsScalarTower K L₀ R (inferInstance : Algebra K L₀).toSMul
      (tripleChartOutputAlgebra K D E L).toSMul (inferInstance : Algebra K R).toSMul :=
  IsScalarTower.of_algebraMap_eq fun k ↦ ((tripleChartOutputFactor K D E L).commutes k).symm

attribute [local instance] tripleChartLeft_isScalarTower tripleChartMiddle_isScalarTower tripleChartOutput_isScalarTower

/-- The triple of matching families over the canonical tensor ring defines
the original open inclusion of the three Ferrers charts. -/
theorem hilbertChartTriple_eq_chartTripleInclusion (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m) :
    hilbertChartTriple K D E L R hn hm h = chartTripleInclusion K D E L hn hm h := by
  let c := chartTripleInclusion K D E L hn hm h
  have hc := specMap_chartTripleInclusion K D E L hn hm h (AlgHom.id K R)
  change Spec.map (𝟙 (CommRingCat.of R)) ≫ c = _ at hc
  rw [Spec.map_id, Category.id_comp] at hc
  rw [hilbertChartTriple_eq_familyTriplePoint]
  change _ = c
  rw [hc]
  rfl

section LocalScale

variable {T : Type u} [CommRing T] [Algebra (TripleChartRing K D E L) T] (σ : T →+* T)
variable (a b : Kˣ)
variable (hσ : σ.comp (algebraMap (TripleChartRing K D E L) T) =
  (algebraMap (TripleChartRing K D E L) T).comp (tripleChartScale K D E L a b).toRingHom)

include hσ in
/-- The restriction of a semilinear coefficient map on the triple ring
to its first chart factor. -/
theorem tripleChartScale_local_left :
    σ.comp ((algebraMap R T).comp (tripleChartLeftFactor K D E L).toRingHom) =
      ((algebraMap R T).comp (tripleChartLeftFactor K D E L).toRingHom).comp
        (chartScale K (ferrersWords D) a b).toRingHom := by
  apply RingHom.ext
  intro x
  have hx := DFunLike.congr_fun hσ (tripleChartLeftFactor K D E L x)
  exact hx.trans (congrArg (algebraMap R T)
    (DFunLike.congr_fun (tripleChartScale_comp_leftFactor K D E L a b) x))

include hσ in
/-- The restriction of a semilinear coefficient map on the triple ring
to its second chart factor. -/
theorem tripleChartScale_local_middle :
    σ.comp ((algebraMap R T).comp (tripleChartMiddleFactor K D E L).toRingHom) =
      ((algebraMap R T).comp (tripleChartMiddleFactor K D E L).toRingHom).comp
        (chartScale K (ferrersWords E) a b).toRingHom := by
  apply RingHom.ext
  intro x
  have hx := DFunLike.congr_fun hσ (tripleChartMiddleFactor K D E L x)
  exact hx.trans (congrArg (algebraMap R T)
    (DFunLike.congr_fun (tripleChartScale_comp_middleFactor K D E L a b) x))

include hσ in
/-- The restriction of a semilinear coefficient map on the triple ring
to its output chart factor. -/
theorem tripleChartScale_local_output :
    σ.comp ((algebraMap R T).comp (tripleChartOutputFactor K D E L).toRingHom) =
      ((algebraMap R T).comp (tripleChartOutputFactor K D E L).toRingHom).comp
        (chartScale K (ferrersWords L) a b).toRingHom := by
  apply RingHom.ext
  intro x
  have hx := DFunLike.congr_fun hσ (tripleChartOutputFactor K D E L x)
  exact hx.trans (congrArg (algebraMap R T)
    (DFunLike.congr_fun (tripleChartScale_comp_outputFactor K D E L a b) x))

end LocalScale

end QtSelection.Geometry.Character
