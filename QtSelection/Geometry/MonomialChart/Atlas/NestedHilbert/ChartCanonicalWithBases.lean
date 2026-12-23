import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedCanonicalOverlap
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalActual

/-!
# The relative determinant on a trivialization of the adapted complex
-/

noncomputable section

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
  {R : Type u} [CommRing R] [Algebra S R]
  (f : AlgHom S (nestedChartRing S D E) R)

local notation "C" => nestedChartRing S D E
local notation "P" => adaptedNestedChartPointEquiv S D E ix hs hn (Nat.succ_pos n) (R := R) f

include hDE in
/-- The relative cotangent module at any algebra-valued point is the dual
of the adapted infinitesimal slice. -/
def chartPointKaehlerEquivDualSlice :
    let _ : Algebra C R := f.toRingHom.toAlgebra
    (R ⊗[C] KaehlerDifferential S C) ≃ₗ[R] Module.Dual R (AdaptedDirectionSlice P) := by
  let _ : Algebra C R := f.toRingHom.toAlgebra
  let _ : Algebra.FormallySmooth S C := nestedChart_formallySmooth_of_compatible S hn D E hDE
  let M := R ⊗[C] KaehlerDifferential S C
  let _ : Module.Finite R M := by dsimp [M]; infer_instance
  let _ : Module.Projective R M := by dsimp [M]; infer_instance
  let E := chartPointKaehlerDualEquivSlice S D E ix hs hn (Nat.succ_pos n) f
  exact (Module.evalEquiv R M).trans E.symm.dualMap

end QtSelection.Geometry.MonomialChart.Atlas
