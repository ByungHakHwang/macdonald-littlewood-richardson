import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Closed immersions induced by graded maps

A degreewise surjective graded ring map induces a closed immersion on
projective spectra. On each standard projective chart the pullback is
the spectrum of its degree-zero homogeneous localization.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HomogeneousIdeal HomogeneousLocalization

namespace QtSelection.Geometry.Canonical

universe u

variable {A B σ τ : Type u} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  (f : 𝒜 →+*ᵍ ℬ)

/-- The image of the irrelevant ideal contains the target irrelevant ideal
when the graded map is surjective in every degree. -/
theorem irrelevant_le_map_of_graded_surjective (hf : ∀ i, Function.Surjective (f.gradedAddHom i)) :
    ℬ₊ ≤ 𝒜₊.map f := by
  change (ℬ₊).toIdeal ≤ (𝒜₊.map f).toIdeal
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro i hi x hx
  obtain ⟨a, ha⟩ := hf i ⟨x, hx⟩
  have hax : f a = x := congrArg Subtype.val ha
  exact hax ▸ Ideal.mem_map_of_mem f.toRingHom (mem_irrelevant_of_mem 𝒜 hi a.property)

/-- Localizing a degreewise surjective graded map on matching projective
charts gives a surjective map of their degree-zero coordinate rings. -/
theorem gradedAwayMap_surjective (hf : ∀ i, Function.Surjective (f.gradedAddHom i))
    {d : ℕ} {s : A} (hs : s ∈ 𝒜 d) :
    Function.Surjective (Away.map f s) := by
  intro x
  obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective ℬ (f.map_mem hs) x
  obtain ⟨b, hb⟩ := hf (m • d) ⟨a, ha⟩
  use Away.mk 𝒜 hs m b b.property
  rw [Away.map_mk]
  exact congrArg (fun z : ℬ (m • d) => Away.mk ℬ (f.map_mem hs) m z z.property) hb

set_option backward.isDefEq.respectTransparency false in
/-- The affine-localization diagram for a projective graded map is cartesian. -/
theorem projectiveMapAway_isPullback (hf : ℬ₊ ≤ 𝒜₊.map f)
    {d : ℕ} (hd : 0 < d) (s : A) (hs : s ∈ 𝒜 d) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Away.map f s)))
      (Proj.awayι ℬ (f s) (f.map_mem hs) hd)
      (Proj.awayι 𝒜 s hs hd)
      (Proj.map f hf) :=
  IsOpenImmersion.isPullback _ _ _ _ (Proj.awayι_comp_map f hf hd s hs)
    (by rw [Proj.opensRange_awayι, Proj.opensRange_awayι, Proj.map_preimage_basicOpen])

set_option backward.isDefEq.respectTransparency false in
/-- The actual map of projective schemes induced by a degreewise
surjective graded ring map is a closed immersion. -/
theorem isClosedImmersion_projectiveMap_of_graded_surjective
    (hf : ∀ i, Function.Surjective (f.gradedAddHom i)) :
    IsClosedImmersion (Proj.map f (irrelevant_le_map_of_graded_surjective f hf)) := by
  let hdeg := irrelevant_le_map_of_graded_surjective f hf
  let g := Proj.map f hdeg
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion)
    (Proj.affineOpenCover 𝒜).openCover).mpr ?_
  intro i
  let k := Proj.awayι 𝒜 i.2.val i.2.property i.1.property
  change IsClosedImmersion (pullback.snd g k)
  let h := (projectiveMapAway_isPullback f hdeg i.1.property i.2.val i.2.property).flip
  let e := h.isoPullback
  have he : e.hom ≫ pullback.snd g k = Spec.map (CommRingCat.ofHom (Away.map f i.2.val)) :=
    h.isoPullback_hom_snd
  rw [← e.inv_hom_id_assoc (pullback.snd g k), he]
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Away.map f i.2.val))) :=
    IsClosedImmersion.spec_of_surjective _ (gradedAwayMap_surjective f hf i.2.property)
  infer_instance

end QtSelection.Geometry.Canonical
