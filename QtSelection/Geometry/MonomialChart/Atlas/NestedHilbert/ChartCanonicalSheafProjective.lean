import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalSheafAffine
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedCanonicalProjective

/-!
# The canonical sheaf on a compatible affine chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open NestedCommutator QtSelection.Algebra

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
  (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
  (hs : ∀ i : ULift.{u} (Fin n), ferrersWords E (ix (some i)) = ferrersWords D i)
  (hn : 0 < n)

local notation "C" => nestedChartRing S D E
local notation "idC" => AlgHom.id S C
local notation "j" => nestedChartToGlobal S D E hn (Nat.succ_pos n)
local notation "jPoint" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (idC))) ≫ (j)
local notation "AmbientPoint" => (jPoint) ≫ nestedHilbertInclusion S n (n + 1)
local notation "SmallFamily" => nestedHilbertFirstFamily S n (n + 1) (AmbientPoint)
local notation "LargeFamily" => nestedHilbertSecondFamily S n (n + 1) (AmbientPoint)
local notation "Contained" => nestedHilbert_affinePoint_containment S n (jPoint)
local notation "ResidualModule" => AffineFamily.containmentKernel (SmallFamily) (LargeFamily) (Contained)

local notation "P" => universalAdaptedNestedPoint S D E ix hs hn (Nat.succ_pos n)
local notation "d₀" => 2 * (n + 1)

include hDE in
/-- The native cotangent coordinate on the entire compatible Ferrers chart. -/
def chartUniversalCotangentEquiv :
    KaehlerDifferential S C ≃ₗ[C] Module.Dual C (AdaptedDirectionSlice P) := by
  let _ : Algebra C C := (idC).toRingHom.toAlgebra
  exact (TensorProduct.lid C (KaehlerDifferential S C)).symm.trans
    (chartPointKaehlerEquivDualSlice S D E hDE ix hs hn (idC))

/-- The top exterior degree in the index type of a compatible chart. -/
abbrev chartCanonicalDegree {ι κ : Type u} [Fintype ι] (_ : Option ι ≃ κ) :=
  2 * (1 + Fintype.card ι)

theorem chartCanonicalDegree_eq (p : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1))) :
    d₀ = chartCanonicalDegree p := by simp [Nat.add_comm]

include hDE in
/-- A top differential form on the chart evaluates on its native residual quotient. -/
def chartUniversalCanonicalEquiv :
    ⋀[C]^d₀ (KaehlerDifferential S C) ≃ₗ[C] Module.Dual C (AdaptedResidualLine P) :=
  (projectiveExteriorDegreeIso (chartCanonicalDegree_eq ix)).trans
    ((exteriorMapEquiv (chartCanonicalDegree ix)
      (chartUniversalCotangentEquiv S D E hDE ix hs hn)).trans
      (adaptedCotangentDeterminantProjective P))

/-- The linear comparison from top forms on a compatible chart to the
dual of its actual residual kernel. -/
def nestedCanonicalSheafChartModuleEquiv :
    (⋀[C]^d₀ (KaehlerDifferential S C)) ≃ₗ[C] Module.Dual C (ResidualModule) :=
  (chartUniversalCanonicalEquiv S D E hDE ix hs hn).trans
    (chartPointResidualLineEquivFamily S D E ix hs hn (idC)).symm.dualMap

include hDE in
/-- On every compatible affine chart, the restriction of the actual
canonical sheaf is the sheaf associated to the dual residual kernel. -/
def nestedCanonicalSheafChartIso :
    (nestedHilbertCanonicalSheaf S n).restrict (j) ≅ tilde (ModuleCat.of C (Module.Dual C (ResidualModule))) := by
  have hj := nestedChartToGlobal_over_base S D E hn (Nat.succ_pos n)
  exact Canonical.relativeExteriorCotangentChartIsoTilde S (nestedHilbertToBase S n (n + 1))
    (CommRingCat.of C) (j) hj (2 * (n + 1)) ≪≫
      (tilde.functor (CommRingCat.of C)).mapIso
        (nestedCanonicalSheafChartModuleEquiv S D E hDE ix hs hn).toModuleIso

end QtSelection.Geometry.MonomialChart.Atlas
