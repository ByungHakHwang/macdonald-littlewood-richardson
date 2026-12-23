import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Flat pullback of schematic graph closures

Factor a quasi-compact morphism through its scheme-theoretic image. The
first map is scheme-theoretically dominant and the second is a closed
immersion. Both properties persist after flat base change.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

variable {X Y S : Scheme.{u}}

/-- The factor through a quasi-compact morphism’s schematic image is schematically dominant. -/
theorem isSchemeTheoreticallyDominant_toImage (f : X ⟶ S) [QuasiCompact f] :
    IsSchemeTheoreticallyDominant f.toImage := by
  constructor
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : S.affineOpens ↦ ⟨f.imageι ⁻¹ᵁ U, U.2.preimage _⟩) ?_ ?_
  · exact f.imageι.iSup_preimage_eq_top (iSup_affineOpens_eq_top S)
  · intro U
    rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot]
    exact RingHom.injective_iff_ker_eq_bot _ |>.mp (f.toImage_app_injective U)

private def imagePullbackFactor (f : X ⟶ S) (g : Y ⟶ S) :
    pullback g f ⟶ pullback g f.imageι :=
  pullback.lift (pullback.fst g f) (pullback.snd g f ≫ f.toImage) (by
    rw [Category.assoc, Scheme.Hom.toImage_imageι, pullback.condition])

private theorem imagePullbackFactor_isPullback (f : X ⟶ S) (g : Y ⟶ S) :
    IsPullback (pullback.snd g f) (imagePullbackFactor f g)
      f.toImage (pullback.snd g f.imageι) := by
  have hBot := (IsPullback.of_hasPullback g f.imageι).flip
  exact (IsPullback.paste_vert_iff hBot (by simp [imagePullbackFactor])).mp (by
    simpa [imagePullbackFactor] using (IsPullback.of_hasPullback g f).flip)

/-- The ideal of the schematic image of a base-changed quasi-compact
morphism is the pullback of the ideal of its schematic image. -/
theorem ker_pullback_fst_eq_comap_of_flat (f : X ⟶ S) (g : Y ⟶ S)
    [QuasiCompact f] [Flat g] : (pullback.fst g f).ker = f.ker.comap g := by
  let _ : IsSchemeTheoreticallyDominant f.toImage := isSchemeTheoreticallyDominant_toImage f
  let _ : IsSchemeTheoreticallyDominant (imagePullbackFactor f g) :=
    IsSchemeTheoreticallyDominant.of_isPullback (imagePullbackFactor_isPullback f g)
  have hFac : imagePullbackFactor f g ≫ pullback.fst g f.imageι = pullback.fst g f := by
    simp [imagePullbackFactor]
  rw [← hFac, Scheme.Hom.ker_comp, (imagePullbackFactor f g).ker_eq_bot,
    Scheme.IdealSheafData.map_bot]
  rfl

/-- The same ideal identity for any chosen cartesian square. -/
theorem ker_eq_comap_of_flat_of_isPullback {W : Scheme.{u}}
    {f : X ⟶ S} {g : Y ⟶ S} {p : W ⟶ Y} {q : W ⟶ X}
    [QuasiCompact f] [Flat g] (h : IsPullback p q g f) :
    p.ker = f.ker.comap g := by
  rw [← h.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
  exact ker_pullback_fst_eq_comap_of_flat f g

/-- A quasi-compact schematic image commutes with flat base change. -/
def schematicImageFlatBaseChangeIso (f : X ⟶ S) (g : Y ⟶ S)
    [QuasiCompact f] [Flat g] :
    (pullback.fst g f).image ≅ pullback g f.imageι := by
  let i := pullback.fst g f.imageι
  let j := (pullback.fst g f).imageι
  have hKer : i.ker = j.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, ker_pullback_fst_eq_comap_of_flat f g]
    rfl
  let _ : IsIso (IsClosedImmersion.lift i j hKer.le) := IsClosedImmersion.isIso_lift i j hKer
  exact asIso (IsClosedImmersion.lift i j hKer.le)

@[reassoc (attr := simp)]
theorem schematicImageFlatBaseChangeIso_hom_fst (f : X ⟶ S) (g : Y ⟶ S)
    [QuasiCompact f] [Flat g] :
    (schematicImageFlatBaseChangeIso f g).hom ≫ pullback.fst g f.imageι =
      (pullback.fst g f).imageι := by
  unfold schematicImageFlatBaseChangeIso
  exact IsClosedImmersion.lift_fac _ _ _

end QtSelection.Geometry.HamiltonianFlow
