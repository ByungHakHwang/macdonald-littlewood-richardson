import QtSelection.Geometry.Canonical.AffineCoinduction

/-!
# Bilinearity of coinduction evaluation over a coefficient ring
-/

noncomputable section

namespace QtSelection.Geometry.Canonical

variable {S R A W V : Type*} [CommRing S] [CommRing R] [Algebra S R]
  [CommRing A] [Algebra R A] [Module S A] [IsScalarTower S R A]
  [AddCommGroup W] [Module R W] [Module S W] [IsScalarTower S R W]
  [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower S R V]

/-- Coinduction evaluated against an algebra element is bilinear over
any scalar ring through which both arguments and the value are restricted. -/
def affineCoinducedBilinearEvaluation (e : V →ₗ[R] AffineCoinduced R A W) :
    V →ₗ[S] A →ₗ[S] W :=
  let E := (AffineCoinduced.linearEquiv R A W).toLinearMap.comp e
  (LinearMap.restrictScalarsₗ S R A W S).comp (E.restrictScalars S)

@[simp]
theorem affineCoinducedBilinearEvaluation_apply (e : V →ₗ[R] AffineCoinduced R A W)
    (z : V) (a : A) :
    affineCoinducedBilinearEvaluation (S := S) e z a = (e z).eval a := rfl

end QtSelection.Geometry.Canonical
