import QtSelection.Algebra.HomogeneousQuotientGrading
import QtSelection.Geometry.Canonical.ProjectiveGradedMap

/-!
# The projective homogeneous quotient and its local sections

The homogeneous quotient induces a closed immersion of projective spectra.
Its structure sheaf, pushed forward to the ambient projective scheme,
has sections on each standard affine open given by the degree-zero
localization of the quotient. A fraction vanishes there exactly when some
power of its denominator times the numerator belongs to the homogeneous ideal.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open HomogeneousLocalization

namespace QtSelection.Geometry.Canonical

open QtSelection.Algebra

universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] (I : HomogeneousIdeal 𝒜)

local notation "ℬ" => homogeneousQuotientComponent I
local notation "q" => homogeneousQuotientMk I
local notation "hdeg" => irrelevant_le_map_of_graded_surjective q
  (homogeneousQuotientMk_gradedAddHom_surjective I)

/-- The canonical closed embedding of a homogeneous quotient's projective spectrum. -/
def homogeneousQuotientProjι : Proj ℬ ⟶ Proj 𝒜 :=
  Proj.map q hdeg

instance : IsClosedImmersion (homogeneousQuotientProjι I) :=
  isClosedImmersion_projectiveMap_of_graded_surjective q
    (homogeneousQuotientMk_gradedAddHom_surjective I)

@[simp]
theorem homogeneousQuotientProjι_preimage_basicOpen (s : A) :
    homogeneousQuotientProjι I ⁻¹ᵁ Proj.basicOpen 𝒜 s = Proj.basicOpen ℬ (q s) :=
  Proj.map_preimage_basicOpen q hdeg s

/-- The ideal imposed by the homogeneous equations on a standard chart. -/
def homogeneousQuotientChartIdeal (s : A) : Ideal (Away 𝒜 s) :=
  RingHom.ker (Away.map q s)

/-- A fraction belongs to the localized degree-zero ideal precisely when
one can clear its denominator into the defining homogeneous ideal. -/
theorem mk_mem_homogeneousQuotientChartIdeal_iff {d : ℕ} {s : A} (hs : s ∈ 𝒜 d)
    (m : ℕ) (a : A) (ha : a ∈ 𝒜 (m • d)) :
    Away.mk 𝒜 hs m a ha ∈ homogeneousQuotientChartIdeal I s ↔ ∃ k : ℕ, s ^ k * a ∈ I.toIdeal := by
  change Away.map q s (Away.mk 𝒜 hs m a ha) = 0 ↔ _
  rw [Away.map_mk, ← (HomogeneousLocalization.val_injective _).eq_iff,
    HomogeneousLocalization.val_zero, Away.val_mk, Localization.mk_eq_mk',
    IsLocalization.mk'_eq_zero_iff]
  constructor
  · rintro ⟨⟨_, k, rfl⟩, h⟩
    refine ⟨k, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    change (q s) ^ k * q a = 0 at h
    rwa [← map_pow, ← map_mul, homogeneousQuotientMk_apply] at h
  · rintro ⟨k, hk⟩
    refine ⟨⟨(q s) ^ k, k, rfl⟩, ?_⟩
    change (q s) ^ k * q a = 0
    rw [← map_pow, ← map_mul, homogeneousQuotientMk_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hk

/-- Quotienting the standard chart by the localized ideal gives the native
degree-zero localization of the homogeneous quotient. -/
def homogeneousQuotientChartRingEquiv {d : ℕ} {s : A} (hs : s ∈ 𝒜 d) :
    (Away 𝒜 s ⧸ homogeneousQuotientChartIdeal I s) ≃+* Away ℬ (q s) :=
  RingHom.quotientKerEquivOfSurjective
    (gradedAwayMap_surjective q (homogeneousQuotientMk_gradedAddHom_surjective I) hs)

@[simp]
theorem homogeneousQuotientChartRingEquiv_mk {d : ℕ} {s : A} (hs : s ∈ 𝒜 d) (x : Away 𝒜 s) :
    homogeneousQuotientChartRingEquiv I hs (Ideal.Quotient.mk _ x) = Away.map q s x :=
  RingHom.quotientKerEquivOfSurjective_apply_mk _ _

/-- Sections of the actual pushforward structure sheaf on the standard open
are the degree-zero homogeneous localization of the quotient. -/
def homogeneousQuotientPushforwardLocalizationIso {d : ℕ} {s : A} (hs : s ∈ 𝒜 d) (hd : 0 < d) :
    CommRingCat.of (Away ℬ (q s)) ≅
      Γ(Proj ℬ, homogeneousQuotientProjι I ⁻¹ᵁ Proj.basicOpen 𝒜 s) :=
  Proj.basicOpenIsoAway ℬ (q s) ((q).map_mem hs) hd ≪≫
    (Proj ℬ).presheaf.mapIso (eqToIso (homogeneousQuotientProjι_preimage_basicOpen I s)).op

/-- Under the section comparison, the structure map is the native
degree-zero map induced from the homogeneous quotient projection. -/
theorem homogeneousQuotientPushforwardLocalizationIso_comp_app {d : ℕ} {s : A}
    (hs : s ∈ 𝒜 d) (hd : 0 < d) :
    Proj.awayToSection 𝒜 s ≫ (homogeneousQuotientProjι I).app (Proj.basicOpen 𝒜 s) =
      CommRingCat.ofHom (Away.map q s) ≫ (homogeneousQuotientPushforwardLocalizationIso I hs hd).hom := by
  let f := homogeneousQuotientProjι I
  let U := Proj.basicOpen 𝒜 s
  let V := Proj.basicOpen ℬ (q s)
  let e : f ⁻¹ᵁ U = V := homogeneousQuotientProjι_preimage_basicOpen I s
  let a : Γ(Proj ℬ, V) ≅ Γ(Proj ℬ, f ⁻¹ᵁ U) := (Proj ℬ).presheaf.mapIso (eqToIso e).op
  have h := congrArg (fun p => p ≫ a.hom) (Proj.awayToSection_comp_appLE q hdeg hs)
  change (Proj.awayToSection 𝒜 s ≫ f.appLE U V e.ge) ≫ a.hom =
    (CommRingCat.ofHom (Away.map q s) ≫ Proj.awayToSection ℬ (q s)) ≫ a.hom at h
  rw [Category.assoc, show f.appLE U V e.ge ≫ a.hom = f.app U by
    change (f.app U ≫ (Proj ℬ).presheaf.map (homOfLE e.ge).op) ≫ a.hom = _
    have he : (Proj ℬ).presheaf.map (homOfLE e.ge).op = a.inv := by
      change (Proj ℬ).presheaf.map (homOfLE e.ge).op = (Proj ℬ).presheaf.map (eqToHom e.symm).op
      congr 1
    rw [he, Category.assoc, a.inv_hom_id, Category.comp_id]] at h
  exact h

/-- The projective quotient pushforward's standard-chart sections
are the ordinary quotient by the localized defining equations. -/
def homogeneousQuotientPushforwardChartIso {d : ℕ} {s : A} (hs : s ∈ 𝒜 d) (hd : 0 < d) :
    CommRingCat.of (Away 𝒜 s ⧸ homogeneousQuotientChartIdeal I s) ≅
      Γ(Proj ℬ, homogeneousQuotientProjι I ⁻¹ᵁ Proj.basicOpen 𝒜 s) :=
  (homogeneousQuotientChartRingEquiv I hs).toCommRingCatIso ≪≫
    homogeneousQuotientPushforwardLocalizationIso I hs hd

end QtSelection.Geometry.Canonical
