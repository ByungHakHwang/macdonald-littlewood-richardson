import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualChartCoordinates
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedLargerDeterminantChartEvaluation

/-!
# The native target coordinates preserve the intrinsic determinant evaluation
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character Cohomology QuadraticChart Representable

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "Z" => orderedNestedFirstScheme K k
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "c" => orderedNestedTensorChartInclusion K k D E
local notation "b" => Spec.algebraMap R A
local notation "a" => orderedNestedFirstToNested K k
local notation "g" => orderedNestedFirstToLarge K k ≫ isospectralToHilbert K hm
local notation "L" => (Scheme.Modules.pullback (g)).obj (hilbertTautologicalDeterminantDualSheaf K ((k + 1) + 1))
local notation "O" => SheafOfModules.unit (Z).ringCatSheaf
local notation "G" => orderedNestedLargerDeterminantDirectImage K k
local notation "P" => (Scheme.Modules.pushforward (a)).obj (O)
local notation "res" => Scheme.Modules.restrictFunctor (j)
local notation "pb" => Scheme.Modules.pushforward (b)
local notation "pa" => Scheme.Modules.pushforward (a)
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  [IsAlgClosed K] [Flat (isospectralToHilbert K (Nat.succ_pos k))]

/-- The target chart comparison factors through the native larger
determinant pullback before taking its finite direct image. -/
theorem orderedCanonicalDualTargetChartCoordinates_eq_pullback :
    orderedCanonicalDualTargetChartCoordinates K k D E =
    orderedNestedTensorChartPushforwardRestrictIso K k D E (L) ≪≫
      (pb).mapIso (orderedNestedLargerDeterminantChartPullbackIso K k D E) :=
  orderedCanonicalDualTargetChartCoordinates_def K k D E

omit [Algebra ℚ K] [IsAlgClosed K] [Flat (isospectralToHilbert K hn)] in
/-- The intrinsic evaluation of the larger determinant as a map to the
actual ordered structure direct image. -/
def orderedNestedLargerDeterminantDirectImagePolynomialEvaluation
    (v : Fin ((k + 1) + 1) → Plane («R» := K)) : G ⟶ P :=
  (pa).map (orderedNestedLargerDeterminantPolynomialPullback K k v)

/-- In each actual Ferrers target chart, the intrinsic global polynomial
evaluation is the native affine larger-family evaluation. -/
theorem orderedCanonicalDualTargetChartCoordinates_hom_polynomialEvaluation
    (v : Fin ((k + 1) + 1) → Plane («R» := K)) :
    (res).map (orderedNestedLargerDeterminantDirectImagePolynomialEvaluation K k v) ≫
      (orderedNestedTensorChartPushforwardUnitIso K k D E).hom =
    (orderedCanonicalDualTargetChartCoordinates K k D E).hom ≫
      (pb).map (orderedNestedLargerDeterminantChartPolynomialEvaluation K k D E v) := by
  let f := orderedNestedLargerDeterminantPolynomialPullback K k v
  let e₀ := orderedNestedTensorChartPushforwardRestrictIso K k D E (O)
  let e₁ := orderedNestedTensorChartPushforwardRestrictIso K k D E (L)
  let u := (Scheme.Modules.restrictUnitIso (c)).hom
  let t := orderedNestedLargerDeterminantChartPolynomialEvaluation K k D E v
  let q := orderedNestedLargerDeterminantChartPullbackIso K k D E
  have ht := orderedNestedLargerDeterminantChartPullbackIso_hom_polynomialEvaluation K k D E v
  have he := congrArg Iso.hom (orderedCanonicalDualTargetChartCoordinates_eq_pullback K k D E)
  calc
    _ = (((res).map ((pa).map f)) ≫ e₀.hom) ≫ (pb).map u := by simp only [Category.assoc]; rfl
    _ = (e₁.hom ≫ (pb).map ((Scheme.Modules.restrictFunctor (c)).map f)) ≫ (pb).map u := by
      rw [orderedNestedTensorChartPushforwardRestrictIso_naturality K k D E]
    _ = e₁.hom ≫ (pb).map (q.hom ≫ t) := by
      rw [Category.assoc, ← Functor.map_comp, ht]
    _ = _ := by
      rw [he]
      change e₁.hom ≫ (pb).map (q.hom ≫ t) = (e₁.hom ≫ (pb).map q.hom) ≫ (pb).map t
      exact (congrArg (e₁.hom ≫ ·) ((pb).map_comp q.hom t)).trans
        (Category.assoc e₁.hom ((pb).map q.hom) ((pb).map t)).symm

end QtSelection.Geometry.MonomialChart.Atlas
