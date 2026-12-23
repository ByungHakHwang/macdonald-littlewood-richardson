import QtSelection.Geometry.AffineFamily.PrincipalIdealDescent
import QtSelection.Geometry.AffineFamily.PrincipalLocality

/-!
# Gluing finite flat affine families on a principal cover

Agreement of the embedded ideals on the overlaps determines a unique
constant-length affine family. The restriction to each principal open
recovers the original local family.
-/

noncomputable section

namespace QtSelection.Geometry.AffineFamily

variable {R σ ι : Type*} [CommRing R] {n : ℕ}

/-- A compatible finite principal cover of families of length n glues to a
global affine family of the same length. -/
def gluePrincipalFamilies [Finite ι] (s : ι → R)
    (hCover : Ideal.span (Set.range s) = ⊤)
    (F : ∀ i, AffineFamily σ (Localization.Away (s i)) n)
    (hCompat : PrincipalIdealsCompatible s (fun i => (F i).ideal)) :
    AffineFamily σ R n :=
  ofPrincipalCover (descendedIdeal s (fun i => (F i).ideal)) s hCover F
    (descendedIdeal_map s (fun i => (F i).ideal) hCompat)

@[simp] theorem gluePrincipalFamilies_ideal [Finite ι] (s : ι → R)
    (hCover : Ideal.span (Set.range s) = ⊤)
    (F : ∀ i, AffineFamily σ (Localization.Away (s i)) n)
    (hCompat : PrincipalIdealsCompatible s (fun i => (F i).ideal)) :
    (gluePrincipalFamilies s hCover F hCompat).ideal = descendedIdeal s (fun i => (F i).ideal) :=
  rfl

/-- The glued family restricts to the given family on every principal open. -/
theorem gluePrincipalFamilies_baseChange [Finite ι] (s : ι → R)
    (hCover : Ideal.span (Set.range s) = ⊤)
    (F : ∀ i, AffineFamily σ (Localization.Away (s i)) n)
    (hCompat : PrincipalIdealsCompatible s (fun i => (F i).ideal)) (i : ι) :
    baseChange (algebraMap R (Localization.Away (s i))) (gluePrincipalFamilies s hCover F hCompat)
      = F i :=
  ofPrincipalCover_baseChange _ s hCover F _ i

end QtSelection.Geometry.AffineFamily
