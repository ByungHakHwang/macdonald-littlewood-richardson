import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedFixedResidualScheme
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedResidualOpenCover

/-!
# Exact dimension of the ordered projective residual fibre
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)
open AffineFamily

universe u

/-- A nonempty residual fibre has dimension exactly one less than its
distinguished residual socle dimension. -/
theorem orderedNestedFirstFiber_topologicalKrullDim_eq_socle
    (S : Type u) [CommRing S] [Algebra ℚ S] {K : Type u} [Field K] [Algebra S K] (k : ℕ)
    (x : Spec (CommRingCat.of K) ⟶ isospectralHilbertScheme S (Nat.succ_pos (k + 1)))
    (G : AffineFamily PlaneVar K (k + 2)) (c : PlaneVar → K)
    (h : x ≫ isospectralToResidualAmbient S (k + 1) =
      fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap S K (k + 1) ≫
        (nestedHilbertResidualAmbientIsoPlane S (k + 1)).hom)
    (hSocle : 0 < Module.finrank K (residualPointSocle G c)) :
    topologicalKrullDim (pullback x (orderedNestedFirstToLarge S k) : Scheme.{u}) =
      ((Module.finrank K (residualPointSocle G c) - 1 : ℕ) : WithBot ℕ∞) := by
  classical
  let d := Module.finrank K (residualPointSocle G c)
  let b := (Module.finBasis K (residualPointSocle G c)).reindex Equiv.ulift.{u}.symm
  let : Nonempty (ULift.{u} (Fin d)) := ⟨⟨⟨0, hSocle⟩⟩⟩
  let j := orderedNestedFirstFiberIso_fixedResidual S k x G c h
  rw [j.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _]
  simpa only [Fintype.card_ulift, Fintype.card_fin] using fixedNestedResidualFiber_topologicalKrullDim_eq G c b

end QtSelection.Geometry.MonomialChart.Atlas
