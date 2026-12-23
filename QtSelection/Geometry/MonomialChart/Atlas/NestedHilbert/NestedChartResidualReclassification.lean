import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalActualOverlap
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualKernelEqualFamilies

/-!
# Reclassifying the actual residual module of an affine point
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u


variable (S T : Type u) [CommRing S] [CommRing T] {n : ℕ}
  {q q' : Spec (CommRingCat.of T) ⟶ nestedHilbertScheme S n (n + 1)}

local notation "F[" q "]" => nestedHilbertFirstFamily S n (n + 1)
  ((q) ≫ nestedHilbertInclusion S n (n + 1))
local notation "G[" q "]" => nestedHilbertSecondFamily S n (n + 1)
  ((q) ≫ nestedHilbertInclusion S n (n + 1))
local notation "h[" q "]" => nestedHilbert_affinePoint_containment S n (q)

/-- Transporting the residual module along equality of affine points uses
the same kernel equivalence as reclassifying their embedded families. -/
theorem nestedChartResidualModuleAt_eqToHom_apply (hq : q = q')
    (x : nestedChartResidualModuleAt S T q) :
    (eqToHom (congrArg (nestedChartResidualModuleAt S T) hq)) x =
    containmentKernelCongr (h[q]) (h[q']) (congrArg (fun t ↦ F[t]) hq)
      (congrArg (fun t ↦ G[t]) hq) x := by
  cases hq
  simp only [eqToHom_refl, ModuleCat.id_apply]
  rfl

end QtSelection.Geometry.MonomialChart.Atlas
