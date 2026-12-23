import QtSelection.Geometry.Canonical.SmoothClosedImmersionAdjunctionNaturality
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalActualOverlap

/-!
# Universal properties of the two chart coefficient maps
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open QtSelection.Algebra

universe u

variable (S : Type u) [CommRing S] {n : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1)) (hn : 0 < n)
  {T : Type u} [CommRing T] [Algebra S T] (f : nestedChartRing S D E →ₐ[S] T)

local notation "C" => nestedChartRing S D E
local notation "X" => nestedHilbertScheme S n (n + 1)
local notation "a" => nestedHilbertInclusion S n (n + 1)
local notation "pt[" f "]" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f)) ≫
  nestedChartToGlobal S D E hn (Nat.succ_pos n)
local notation "F[" q "]" => nestedHilbertFirstFamily S n (n + 1) (q ≫ (a))
local notation "G[" q "]" => nestedHilbertSecondFamily S n (n + 1) (q ≫ (a))
local notation "h[" q "]" => nestedHilbert_affinePoint_containment S n q
local notation "L[" q "]" => AffineFamily.containmentKernel (F[q]) (G[q]) (h[q])

/-- The coefficient map of actual quotient kernels exhibits the kernel
on the affine refinement as scalar extension of the original kernel. -/
theorem nestedChartResidualCoefficientMap_isBaseChange :
    let : Algebra C T := f.toRingHom.toAlgebra
    IsBaseChange T (nestedChartResidualCoefficientMap S D E hn f) := by
  let : Algebra C T := f.toRingHom.toAlgebra
  unfold nestedChartResidualCoefficientMap
  exact AffineFamily.containmentKernelCoefficientMapOfEq_isBaseChange _ _ _ _

/-- The dual coefficient map of the chart residual kernel, for any spelling `q` of the
universal point of the chart. -/
theorem nestedChartResidualCoefficientMap_toDual_of_eq
    (q : Spec (CommRingCat.of C) ⟶ X) (hq : pt[AlgHom.id S C] = q)
    (hF : (F[q]).baseChange f.toRingHom = F[pt[f]]) (hG : (G[q]).baseChange f.toRingHom = G[pt[f]])
    {η : Module.Dual C L[pt[AlgHom.id S C]]} {η' : Module.Dual C L[q]} (h : HEq η η') :
    letI : Algebra C T := f.toRingHom.toAlgebra
    (nestedChartResidualCoefficientMap_isBaseChange S D E hn f).toDual η =
      (AffineFamily.containmentKernelCoefficientMapOfEq_isBaseChange (h[q]) (h[pt[f]])
        hF hG).toDual η' := by
  subst hq
  obtain rfl := eq_of_heq h
  rfl

end QtSelection.Geometry.MonomialChart.Atlas
