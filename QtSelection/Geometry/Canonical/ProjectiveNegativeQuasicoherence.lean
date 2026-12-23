import QtSelection.Geometry.Cohomology.FramedQuasicoherence
import QtSelection.Geometry.Canonical.ProjectiveNegativeSections

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace
open QtSelection.Geometry.Cohomology

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

variable (R : Type u) [CommRing R] (n d : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The negative twisting sheaf is quasi-coherent by its local coordinate frames. -/
instance negativeTwistingSheaf_isQuasicoherent : (negativeTwistingSheaf R n d).IsQuasicoherent :=
  isQuasicoherent_glueOfCocycle (negativeTwistingCocycle R n d) (iSup_twistingCover R n)

end QtSelection.Geometry.Canonical.ProjectiveSpace
