import QtSelection.Geometry.Canonical.ProjectiveCanonicalLine
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistBiproductQuasicoherence
import QtSelection.Geometry.Canonical.ProjectiveTwistSheafMatrices
import QtSelection.Upstream.Stacks.AffineModuleLocalization

/-!
# Finite free affine frames of native projective twisting modules
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory Opposite TopologicalSpace
open Scheme.Modules Scheme.Modules.GlueOfCocycle

namespace QtSelection.Geometry.Canonical

open Stacks.AlgebraicGeometry.QuasicoherentBaseChange

universe u

set_option synthInstance.maxHeartbeats 180000

/-- The restriction of a quasicoherent sheaf to the spectrum of an affine
open is the associated sheaf of its sections on that affine open. -/
def quasicoherentRestrictFromSpecIsoTildeSections {X : Scheme.{u}}
    (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) :
    M.restrict hU.fromSpec ≅ tilde (ModuleCat.of Γ(X, U) Γ(M, U)) := by
  let R := Γ(X, U)
  let H := M.restrict hU.fromSpec
  let hTop : hU.fromSpec ''ᵁ (⊤ : (Spec R).Opens) = U :=
    (Scheme.Hom.image_top_eq_opensRange _).trans hU.opensRange_fromSpec
  let e : (moduleSpecΓFunctor (R := R)).obj H ≃ₗ[R] Γ(M, U) :=
    (restrictSectionsEquiv M hU ⊤).trans (sectionsCongrSelf M hTop (fromSpec_image_le hU ⊤))
  let : H.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.restrictFunctor hU.fromSpec).obj M).IsQuasicoherent)
  exact (asIso H.fromTildeΓ).symm ≪≫ (tilde.functor R).mapIso e.toModuleIso

/-- A section frame identifies affine sections with the ring of sections,
linearly over that same ring. -/
def moduleFrameSectionLinearEquiv {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    {s : Γ(M, U)} (hs : IsFrameOn s U) : Γ(X, U) ≃ₗ[Γ(X, U)] Γ(M, U) :=
  let t := M.presheaf.map (homOfLE (le_refl U)).op s
  LinearEquiv.ofBijective {
    toFun := fun x ↦ x • t
    map_add' := fun x y ↦ add_smul x y t
    map_smul' := fun x y ↦ mul_smul x y t }
    (hs le_rfl le_rfl)

end QtSelection.Geometry.Canonical

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u v

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (m : ℕ)

local notation "Q" => projectiveSpace R (m + 1)
local notation "U" => twistingCover R (m + 1)
local notation "W" => relativeExteriorCotangentSheaf R (projectiveSpaceToSpec R (m + 1)) (m + 1)

/-- Each standard twisting chart of the actual projective space is affine. -/
theorem isAffineOpen_twistingCoverChart (i : ULift.{u} (Fin (m + 1 + 1))) : IsAffineOpen (U i) :=
  Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one R (m + 1) i.down) one_pos

/-- Each point of the projective space is the image of an actual point in
the spectrum of a standard affine chart. -/
theorem exists_preimage_twistingCoverChart (x : Q) :
    ∃ (i : ULift.{u} (Fin (m + 1 + 1))) (y : Spec Γ(Q, U i)),
      (isAffineOpen_twistingCoverChart R m i).fromSpec y = x := by
  have h : x ∈ ⨆ i, U i := by rw [iSup_twistingCover R (m + 1)]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h
  let hU := isAffineOpen_twistingCoverChart R m i
  have hRange : x ∈ Set.range hU.fromSpec := by
    change x ∈ hU.fromSpec.opensRange
    rwa [IsAffineOpen.opensRange_fromSpec]
  exact ⟨i, hRange⟩

/-- On a standard chart the actual relative canonical sheaf is the associated
free line, with trivialization determined by the coordinate volume section. -/
def projectiveCanonicalLineAffineFrame (i : ULift.{u} (Fin (m + 1 + 1))) :
    (W).restrict (isAffineOpen_twistingCoverChart R m i).fromSpec ≅
      tilde (ModuleCat.of Γ(Q, U i) Γ(Q, U i)) := by
  let hU := isAffineOpen_twistingCoverChart R m i
  let S := Γ(Q, U i)
  let : (W).IsQuasicoherent := (SheafOfModules.isQuasicoherent (Q).ringCatSheaf).prop_of_iso
    (projectiveCanonicalLineIso R m) (negativeTwistingSheaf_isQuasicoherent R (m + 1) (m + 2))
  let e : S ≃ₗ[S] Γ(W, U i) := moduleFrameSectionLinearEquiv (projectiveExteriorVolume_isFrame R m i)
  exact quasicoherentRestrictFromSpecIsoTildeSections (W) hU ≪≫
    (tilde.functor S).mapIso e.symm.toModuleIso

variable {ι : Type v} [Fintype ι]

/-- Sections of a finite negative-twist family are a finite product of the
actual chart ring, in the component coordinate frames. -/
def projectiveTwistBiproductAffineSectionEquiv (a : ι → ℕ) (i : ULift.{u} (Fin (m + 1 + 1))) :
    Γ(projectiveTwistSheafBiproduct R m a, U i) ≃ₗ[Γ(Q, U i)] (ι → Γ(Q, U i)) :=
  (finiteSheafSectionsEquiv (fun j ↦ negativeTwistingSheaf R (m + 1) (a j)) (U i)).trans
    (LinearEquiv.piCongrRight fun j ↦ (moduleFrameSectionLinearEquiv
      (isFrameOn_glueFrame (negativeTwistingCocycle R (m + 1) (a j)) i)).symm)

end QtSelection.Geometry.Canonical.ProjectiveSpace
