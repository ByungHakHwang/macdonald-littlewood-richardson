import QtSelection.Geometry.AffineFamily.ResidualPoint

/-!
# Reclassification of embedded incidence kernels
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u v

/-- Reclassifying equal affine families identifies their incidence kernels. -/
def containmentKernelCongr {σ : Type v} {R : Type u} [CommRing R] {n m : ℕ}
    {F F' : AffineFamily σ R n} {G G' : AffineFamily σ R m}
    (h : G.ideal ≤ F.ideal) (h' : G'.ideal ≤ F'.ideal) (hF : F = F') (hG : G = G') :
    AffineFamily.containmentKernel F G h ≃ₗ[R] AffineFamily.containmentKernel F' G' h' := by
  subst F'
  subst G'
  exact LinearEquiv.refl R _

end QtSelection.Geometry.MonomialChart.Atlas
