import QtSelection.Geometry.Character.PointTorSplitScalarTrace
import QtSelection.Geometry.Character.PointTorWeightedQuotientBaseChange

/-!
# The ordinary point-Tor trace of weighted quotient modules
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace QtSelection.Geometry.Koszul

universe u


variable {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]

/-- Weighted quotient actions before and after flat scalar extension have
the same trace on ordinary point Tor restricted to the point coefficients. -/
theorem trace_pointTor_weightedQuotient_flatBaseChange
    (f : R →+* S) (g : S →+* A) (hf : f.Flat)
    (sR : A →+* R) (sS : A →+* S) (hsR : (g.comp f).comp sR = RingHom.id A) (hsS : g.comp sS = RingHom.id A)
    (α : R ≃+* R) (β : S ≃+* S) (h : ∀ r, f (α r) = β (f r))
    (hR : ∀ r, (g.comp f) (α r) = (g.comp f) r) (hS : ∀ s, g (β s) = g s)
    (I : Ideal R) (hI : I.map α.toRingHom ≤ I) (c : R) (d : ℕ) :
    let : Algebra R A := (g.comp f).toAlgebra
    let : Algebra S A := g.toAlgebra
    let v := quotientWeightedSemilinear I α hI c
    let w := quotientWeightedSemilinear (I.map f) β (quotient_map_stable f α β h I hI) (f c)
    let U := ((Tor (ModuleCat.{u} R) d).obj (ModuleCat.of R A)).obj (ModuleCat.of R (R ⧸ I))
    let V := ((Tor (ModuleCat.{u} S) d).obj (ModuleCat.of S A)).obj (ModuleCat.of S (S ⧸ I.map f))
    LinearMap.trace A ((ModuleCat.restrictScalars sR).obj U)
        ((ModuleCat.restrictScalars sR).map (pointTorSemilinearAction A α hR v d)).hom =
      LinearMap.trace A ((ModuleCat.restrictScalars sS).obj V)
        ((ModuleCat.restrictScalars sS).map (pointTorSemilinearAction A β hS w d)).hom := by
  let v := quotientWeightedSemilinear I α hI c
  let w := quotientWeightedSemilinear (I.map f) β (quotient_map_stable f α β h I hI) (f c)
  exact (trace_pointTorSplitScalar_eq_over (g.comp f) sR hsR α hR v d).trans
    ((trace_pointTorOver_weightedQuotient_flatBaseChange f α β h I hI c g hf hR hS d).trans
      (trace_pointTorSplitScalar_eq_over g sS hsS β hS w d).symm)

end QtSelection.Geometry.Koszul
