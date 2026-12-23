import QtSelection.Geometry.Polygraph.RankTwoBasisIndependence
import QtSelection.Geometry.Polygraph.RankTwoSpan

/-!
# Haiman's rank-two basis over the vertical polynomial ring
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph.RankTwo

universe u

variable (R : Type u) [CommRing R] [IsDomain R] (l : ℕ)

/-- The canonical basis in Haiman's Lemma 4.6.1, over the original vertical coefficients. -/
def canonicalBasis : Module.Basis (BasisIndex l) (VerticalRing R (Fin 2))
    (CoordinateRing R (Fin 2) (Fin l)) :=
  Module.Basis.mk (linearIndependent_basisElements (l := l) R) (basisFamily_span_eq_top (l := l) R).ge

@[simp] theorem canonicalBasis_apply (i : BasisIndex l) :
    canonicalBasis R l i = basisFamily R i := Module.Basis.mk_apply _ _ _

end QtSelection.Geometry.Polygraph.RankTwo
