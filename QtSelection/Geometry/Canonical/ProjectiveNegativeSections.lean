import QtSelection.Geometry.Canonical.FrameCocycleGlue
import QtSelection.Geometry.Canonical.ProjectiveNegativeCore
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Upstream.NYLL.SchemeTheory.Cohomology.Sheaves.FrameSectionEquivalence
import QtSelection.Upstream.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafCocycle
import QtSelection.Upstream.NYLL.SchemeTheory.ProjectiveSpace.UnitFractionEvaluation

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization ProjSpaceCech Opposite
open AlgebraicGeometry.ProjSpace Scheme.Modules Scheme.Modules.GlueOfCocycle
open AlgebraicCurves.Cohomology.Cech.Proofs
open OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u
variable (R : Type u) [CommRing R] (n d : ℕ)

attribute [local instance] GradedModule.acg GradedModule.modR GradedModule.Frac.setoid
  GradedModule.sec.instAddCommGroup GradedModule.sec.instModule
  MvPolynomial.gradedAlgebra

local notation "D" => GradedModule.FD R n (-(d : ℤ))
local notation "F" => GradedModule.free R n
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "B" => (𝟙 (projectiveSpace R n)) ≫ projectiveSpaceToSpec R n
local notation "X" => (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)

/-- Inclusion of inverted coordinate sets reverses inclusion of their opens. -/
theorem negativeCoordinateIntersection_mono {I J : Finset (Fin (n + 1))} (hIJ : I ⊆ J) :
    coordinateIntersection R n J ≤ coordinateIntersection R n I := by
  change (𝟙 (projectiveSpace R n)) ⁻¹ᵁ coordinateIntersection R n J ≤
    (𝟙 (projectiveSpace R n)) ⁻¹ᵁ coordinateIntersection R n I
  rw [← ClosedImmCech.finsetInf_basicOpen (𝟙 (projectiveSpace R n)),
    ← ClosedImmCech.finsetInf_basicOpen (𝟙 (projectiveSpace R n))]
  exact biInf_mono hIJ

/-- The inverse powered coordinate cocycle defining the native negative twist. -/
def negativeTwistingCocycle : @UnitCocycle (projectiveSpace R n) _ (twistingCover R n) where
  u i j := rO (le_of_eq (inf_comm _ _)) ((twistingCocycle R n).u j i) ^ d
  refl i := by rw [(twistingCocycle R n).refl, map_one, one_pow]
  cocycle i j k := by
    simp only [map_pow, rO_rO, ← mul_pow]
    congr 1
    rw [mul_comm]
    exact (twistingCocycle R n).cocycle_le k j i _ _ _

/-- The actual negative line bundle glued from projective coordinate frames. -/
def negativeTwistingSheaf : (projectiveSpace R n).Modules :=
  glueOfCocycle (negativeTwistingCocycle R n d)

/-- Degree `-d` localized fractions have actual chart coefficients. -/
def negativeTwistingCoefficientEquiv {I : Finset (Fin (n + 1))}
    (i : Fin (n + 1)) (hi : i ∈ I) :
    GradedModule.sec D I ≃ₗ[R]
      (OModulePresheaf.unit (B)).obj (coordinateIntersection R n I) :=
  (negativeShiftCoordinateEquiv R n d i hi).trans (unitFreeFractionEquiv R n I ⟨i, hi⟩)

theorem negativeTwistingCoefficientEquiv_restrict {I J : Finset (Fin (n + 1))}
    (hIJ : I ⊆ J) (i : Fin (n + 1)) (hi : i ∈ I) (z : GradedModule.sec D I) :
    negativeTwistingCoefficientEquiv R n d i (hIJ hi) (GradedModule.secIncl D hIJ z) =
      (OModulePresheaf.unit (B)).res (negativeCoordinateIntersection_mono R n hIJ)
        (negativeTwistingCoefficientEquiv R n d i hi z) := by
  exact (congrArg (unitFreeFractionEquiv R n J ⟨i, hIJ hi⟩)
    (negativeShiftCoordinateEquiv_restrict R n d hIJ i hi z)).trans
      (unitFreeFractionEquiv_restrict R n hIJ ⟨i, hi⟩ (negativeShiftCoordinateEquiv R n d i hi z))

private theorem negative_fraction_transition
    (S : Submonoid (MvPolynomial (Fin (n + 1)) R))
    (den : S) (p : MvPolynomial (Fin (n + 1)) R)
    (i j : Fin (n + 1)) (hj : X j ∈ S) :
    Localization.mk (X i ^ d * p) den =
      (Localization.mk (X i) ⟨X j, hj⟩) ^ d * Localization.mk (X j ^ d * p) den := by
  rw [Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp only [Submonoid.coe_one, Submonoid.coe_mul, SubmonoidClass.coe_pow, one_mul]; ring⟩

/-- Comparing coordinate frames produces exactly the reciprocal projective
ratio to the given power. The equality takes place in actual regular sections. -/
theorem negativeTwistingCoefficientEquiv_transition
    {I : Finset (Fin (n + 1))} (i : Fin (n + 1)) (hi : i ∈ I)
    (j : Fin (n + 1)) (hj : j ∈ I) (z : GradedModule.sec D I) :
    (show Γ(projectiveSpace R n, coordinateIntersection R n I) from
      negativeTwistingCoefficientEquiv R n d i hi z) =
      rO (coordinateIntersection_le_standardOpen R n hj)
          (coordinateRatioSection R n j i) ^ d *
        (show Γ(projectiveSpace R n, coordinateIntersection R n I) from
          negativeTwistingCoefficientEquiv R n d j hj z) := by
  obtain ⟨q, rfl⟩ := Quotient.exists_rep z
  let qi := negativeShiftRaiseFrac R n d i q
  let qj := negativeShiftRaiseFrac R n d j q
  let ui : Γ(projectiveSpace R n, coordinateIntersection R n I) :=
    unitFreeFractionEquiv R n I ⟨i, hi⟩ (GradedModule.sec.mk F I qi)
  let uj : Γ(projectiveSpace R n, coordinateIntersection R n I) :=
    unitFreeFractionEquiv R n I ⟨j, hj⟩ (GradedModule.sec.mk F I qj)
  have hci : negativeTwistingCoefficientEquiv R n d i hi (GradedModule.sec.mk D I q) =
      ui := congrArg (unitFreeFractionEquiv R n I ⟨i, hi⟩)
    (negativeShiftCoordinateEquiv_apply_mk R n d i hi q)
  have hcj : negativeTwistingCoefficientEquiv R n d j hj (GradedModule.sec.mk D I q) =
      uj := congrArg (unitFreeFractionEquiv R n I ⟨j, hj⟩)
    (negativeShiftCoordinateEquiv_apply_mk R n d j hj q)
  let r : Γ(projectiveSpace R n, coordinateIntersection R n I) :=
    rO (coordinateIntersection_le_standardOpen R n hj) (coordinateRatioSection R n j i)
  refine hci.trans (Eq.trans ?_ (congrArg (fun c : Γ(projectiveSpace R n, coordinateIntersection R n I) ↦ r ^ d * c) hcj.symm))
  change ui = r ^ d * uj
  apply Subtype.ext
  funext x
  let P : ProjectiveSpectrum 𝒜 := x.val
  have : P.asHomogeneousIdeal.toIdeal.IsPrime := P.isPrime
  let S := P.asHomogeneousIdeal.toIdeal.primeCompl
  have hxj : X j ∈ S := coordinateIntersection_le_standardOpen R n hj x.property
  let vi : HomogeneousLocalization 𝒜 S := ui.val x
  let vj : HomogeneousLocalization 𝒜 S := uj.val x
  let vr : HomogeneousLocalization 𝒜 S :=
    (rO (coordinateIntersection_le_standardOpen R n hj)
      (coordinateRatioSection R n j i)).val x
  let den : S := ⟨∏ k, X k ^ q.denExp k,
    coordinateMonomial_mem_of_supported R n S I q.denExp q.hden
      (fun k hk => coordinateIntersection_le_standardOpen R n (i := k) hk x.property)⟩
  let p : MvPolynomial (Fin (n + 1)) R := q.num
  have hvi : vi.val = Localization.mk (X i ^ d * p) den :=
    unitFreeFractionEquiv_apply_mk_val R n I ⟨i, hi⟩ qi x
  have hvj : vj.val = Localization.mk (X j ^ d * p) den :=
    unitFreeFractionEquiv_apply_mk_val R n I ⟨j, hj⟩ qj x
  have hratio : vr.val = Localization.mk (X i) ⟨X j, hxj⟩ := by
    change Localization.mk (X i) ⟨X j ^ 1, pow_mem hxj 1⟩ = _
    congr
    simp
  apply HomogeneousLocalization.val_injective
  change vi.val = (vr ^ d * vj).val
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow, hvi, hvj, hratio]
  exact negative_fraction_transition R n d S den p i j hxj

local notation "M" => negativeTwistingSheaf R n d
local notation "C" => negativeTwistingCocycle R n d

/-- Sending the actual coefficient into an actual local frame identifies
degree-`-d` fractions with sections of the glued negative line bundle. -/
def negativeTwistingSectionEquivAt {I : Finset (Fin (n + 1))}
    (i : Fin (n + 1)) (hi : i ∈ I) :
    GradedModule.sec D I ≃ₗ[R] sectionModuleOverBase (B) M (coordinateIntersection R n I) :=
  let h := coordinateIntersection_le_standardOpen R n hi
  (negativeTwistingCoefficientEquiv R n d i hi).trans
    ((isFrameOn_glueFrame C (ULift.up i)).sectionEquivOverBase (B) h h)

private theorem negativeTwistingFrames_transition {I : Finset (Fin (n + 1))}
    (i : Fin (n + 1)) (hi : i ∈ I) (j : Fin (n + 1)) (hj : j ∈ I) :
    (M).presheaf.map (homOfLE (coordinateIntersection_le_standardOpen R n hj)).op
        (glueFrame C (ULift.up j)) =
      rO (coordinateIntersection_le_standardOpen R n hj)
          (coordinateRatioSection R n j i) ^ d •
        (M).presheaf.map (homOfLE (coordinateIntersection_le_standardOpen R n hi)).op
          (glueFrame C (ULift.up i)) := by
  have h := glueFrame_restrict_eq_smul C (ULift.up i) (ULift.up j) (V := coordinateIntersection R n I)
    (le_inf (coordinateIntersection_le_standardOpen R n hi) (coordinateIntersection_le_standardOpen R n hj))
  refine h.trans (congrArg (· • _) ?_)
  change rO _ (rO _ (rO _ (coordinateRatioSection R n j i)) ^ d) = _
  rw [map_pow, rO_rO, rO_rO]

theorem negativeTwistingSectionEquivAt_independent
    {I : Finset (Fin (n + 1))} (i : Fin (n + 1)) (hi : i ∈ I)
    (j : Fin (n + 1)) (hj : j ∈ I) (z : GradedModule.sec D I) :
    negativeTwistingSectionEquivAt R n d i hi z =
      negativeTwistingSectionEquivAt R n d j hj z := by
  let V := coordinateIntersection R n I
  let ci : Γ(projectiveSpace R n, V) := negativeTwistingCoefficientEquiv R n d i hi z
  let cj : Γ(projectiveSpace R n, V) := negativeTwistingCoefficientEquiv R n d j hj z
  let r : Γ(projectiveSpace R n, V) := rO (coordinateIntersection_le_standardOpen R n hj)
    (coordinateRatioSection R n j i)
  let si : Γ(M, V) := (M).presheaf.map (homOfLE (coordinateIntersection_le_standardOpen R n hi)).op
    (glueFrame C (ULift.up i))
  let sj : Γ(M, V) := (M).presheaf.map (homOfLE (coordinateIntersection_le_standardOpen R n hj)).op
    (glueFrame C (ULift.up j))
  have hc : ci = r ^ d * cj := negativeTwistingCoefficientEquiv_transition R n d i hi j hj z
  have hs : sj = r ^ d • si := negativeTwistingFrames_transition R n d i hi j hj
  change ci • si = cj • sj
  calc
    ci • si = (r ^ d * cj) • si := congrArg (· • si) hc
    _ = cj • (r ^ d • si) := (congrArg (· • si) (mul_comm (r ^ d) cj)).trans (mul_smul _ _ _)
    _ = cj • sj := congrArg (cj • ·) hs.symm

theorem negativeTwistingSectionEquivAt_restrict
    {I J : Finset (Fin (n + 1))}
    (hIJ : I ⊆ J) (i : Fin (n + 1)) (hi : i ∈ I) (z : GradedModule.sec D I) :
    sectionRestrictionOverBase (B) M (negativeCoordinateIntersection_mono R n hIJ)
      (negativeTwistingSectionEquivAt R n d i hi z) =
        negativeTwistingSectionEquivAt R n d i (hIJ hi) (GradedModule.secIncl D hIJ z) := by
  let hI := coordinateIntersection_le_standardOpen R n hi
  let hJ := coordinateIntersection_le_standardOpen R n (hIJ hi)
  let h := negativeCoordinateIntersection_mono R n hIJ
  let hs := isFrameOn_glueFrame C (ULift.up i)
  let c := negativeTwistingCoefficientEquiv R n d i hi z
  have hc := negativeTwistingCoefficientEquiv_restrict R n d hIJ i hi z
  exact (hs.sectionEquivOverBase_restrict (B) hI hI h c).trans
    (congrArg (hs.sectionEquivOverBase (B) hJ hJ) hc.symm)

/-- A restriction-compatible actual trivialization independent of the
coordinate chosen on a nonempty intersection. -/
def negativeTwistingSectionEquiv (I : Finset (Fin (n + 1))) (hI : I.Nonempty) :
    GradedModule.sec D I ≃ₗ[R] sectionModuleOverBase (B) M (coordinateIntersection R n I) :=
  negativeTwistingSectionEquivAt R n d (I.min' hI) (Finset.min'_mem I hI)

theorem negativeTwistingSectionEquiv_restrict {I J : Finset (Fin (n + 1))}
    (hIJ : I ⊆ J) (hI : I.Nonempty) (z : GradedModule.sec D I) :
    sectionRestrictionOverBase (B) M (negativeCoordinateIntersection_mono R n hIJ)
      (negativeTwistingSectionEquiv R n d I hI z) =
        negativeTwistingSectionEquiv R n d J (hI.mono hIJ) (GradedModule.secIncl D hIJ z) :=
  (negativeTwistingSectionEquivAt_restrict R n d hIJ (I.min' hI) (Finset.min'_mem I hI) z).trans
    (negativeTwistingSectionEquivAt_independent R n d
      (I.min' hI) (hIJ (Finset.min'_mem I hI))
      (J.min' (hI.mono hIJ)) (Finset.min'_mem J (hI.mono hIJ)) (GradedModule.secIncl D hIJ z))

/-- One named abelian structure on the modules over projective space. Its term
has no `Proj` instance proof, so the hom-group instances of definition values
and of statements are the same term. -/
instance (priority := high) projectiveModulesAbelian :
    Abelian (projectiveSpace R n).Modules :=
  inferInstance

end QtSelection.Geometry.Canonical.ProjectiveSpace
