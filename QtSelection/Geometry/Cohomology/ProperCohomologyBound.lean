import QtSelection.Geometry.Cohomology.AffineCoverBound
import QtSelection.Geometry.Cohomology.HigherDirectImageLocalVanishing
import QtSelection.Geometry.Cohomology.ProperAffineCover

/-!
# Local cohomological bounds from affine covers of a proper fibre

A proper fibre covered by `t` ambient affine opens gives neighborhoods on
which all higher section cohomology from degree `t` onwards vanishes.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Cohomology

namespace QtSelection.Geometry.Cohomology

universe u

variable {X Y : Scheme.{u}}

/-- Fix an affine cover of a fibre by opens which are affine in the
source. Its size bounds cohomology over a smaller neighborhood inside
every given neighborhood of the base point. -/
theorem exists_principal_isZero_hgroup_of_fiberAffineCover (f : X ⟶ Y)
    [IsProper f] [IsAffine Y] (y : Y) (W : Y.Opens) (hy : y ∈ W)
    {t : ℕ} (V : Fin t → X.Opens) (hV : ∀ i, IsAffineOpen (V i))
    (hCover : ∀ x : f.fiber y, ∃ i, f.fiberι y x ∈ V i)
    (F : X.Modules) [F.IsQuasicoherent] :
    ∃ s : Γ(Y, ⊤), y ∈ Y.basicOpen s ∧ Y.basicOpen s ≤ W ∧
      ∀ i ≥ t, IsZero (Hgroup X.ringCatSheaf (f ⁻¹ᵁ (Y.basicOpen s)) i F) := by
  obtain ⟨s, hs, hle, hcover, haff⟩ :=
    exists_principal_affine_cover_preimage_of_fiber_below f y W hy V hV hCover
  have hInf (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
      IsAffineOpen (U ⊓ V) :=
    (isAffineHom_diagonal_iff (f := f)).mp inferInstance ⊤ (isAffineOpen_top _) U (by simp)
      V (by simp) hU hV
  exact ⟨s, hs, hle, fun i hi ↦ isZero_hgroup_of_infClosed_affineCover IsAffineOpen hInf
    (fun _ h ↦ h) (fun a ↦ V a ⊓ f ⁻¹ᵁ (Y.basicOpen s)) haff _ hcover F i hi⟩

/-- A uniform affine-cover bound on the fibres of a proper morphism over an
affine base gives the same bound on higher direct images. -/
theorem isZero_rightDerivedPushforward_of_fiberAffineCover (f : X ⟶ Y)
    [IsProper f] [IsAffine Y] (t : ℕ)
    (h : ∀ y : Y, ∃ V : Fin t → X.Opens, (∀ i, IsAffineOpen (V i)) ∧
      (∀ x : f.fiber y, ∃ i, f.fiberι y x ∈ V i))
    (F : X.Modules) [F.IsQuasicoherent] (i : ℕ) (hi : t ≤ i) :
    IsZero (((Scheme.Modules.pushforward f).rightDerived i).obj F) := by
  apply isZero_rightDerivedPushforward_of_localSectionVanishing f F i
  intro W y hy
  obtain ⟨V, hV, hCover⟩ := h y
  obtain ⟨s, hs, hle, hZero⟩ := exists_principal_isZero_hgroup_of_fiberAffineCover
    f y W hy V hV hCover F
  exact ⟨Y.basicOpen s, hle, hs, hZero i hi⟩

end QtSelection.Geometry.Cohomology
