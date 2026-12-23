/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in ../../Upstream/NYLL/LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

/- Adapted the upstream coefficient comparison to the powered cocycle glue. -/

import QtSelection.Geometry.Canonical.ProjectiveNegativeSections
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Positive projective twisting sheaves on coordinate intersections

The powered coordinate-ratio cocycle glues the positive twists. Dividing a
homogeneous fraction by the appropriate power of a coordinate gives a
restriction-compatible identification with sections of the actual sheaf.
-/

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

local notation "D" => GradedModule.FD R n (d : ℤ)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "B" => (𝟙 (projectiveSpace R n)) ≫ projectiveSpaceToSpec R n

/-- The powered coordinate ratio cocycle defining the positive twist. -/
def positiveTwistingCocycle : @UnitCocycle (projectiveSpace R n) _ (twistingCover R n) where
  u i j := (twistingCocycle R n).u i j ^ d
  refl i := by rw [(twistingCocycle R n).refl, one_pow]
  cocycle i j k := by
    rw [map_pow, map_pow, map_pow, ← mul_pow, (twistingCocycle R n).cocycle]

/-- The positive twist glued from the powered projective coordinate ratios. -/
def positiveTwistingSheaf : (projectiveSpace R n).Modules :=
  glueOfCocycle (positiveTwistingCocycle R n d)

/-- Actual regular chart coefficients of shifted homogeneous fractions,
using exactly the scalar action from the original structure morphism. -/
def positiveTwistingCoefficientEquiv
    {I : Finset (Fin (n + 1))} (i : Fin (n + 1)) (hi : i ∈ I) :
    GradedModule.sec D I ≃ₗ[R]
      (OModulePresheaf.unit ((𝟙 (projectiveSpace R n)) ≫ projectiveSpaceToSpec R n)).obj
        (coordinateIntersection R n I) :=
  (GradedModule.coordinateShiftEquiv (GradedModule.free R n) d i hi).trans
    (unitFreeFractionEquiv R n I ⟨i, hi⟩)

theorem positiveTwistingCoefficientEquiv_apply
    {I : Finset (Fin (n + 1))} (i : Fin (n + 1)) (hi : i ∈ I)
    (z : GradedModule.sec D I) :
    positiveTwistingCoefficientEquiv R n d i hi z =
      unitFreeFractionEquiv R n I ⟨i, hi⟩
        (GradedModule.coordinateShiftEquiv (GradedModule.free R n) d i hi z) := rfl

/-- Choosing the same coordinate before and after further localization
gives the original structure-sheaf restriction on actual coefficients. -/
theorem positiveTwistingCoefficientEquiv_restrict
    {I J : Finset (Fin (n + 1))} (hIJ : I ⊆ J)
    (i : Fin (n + 1)) (hi : i ∈ I)
    (z : GradedModule.sec D I) :
    positiveTwistingCoefficientEquiv R n d i (hIJ hi)
        (GradedModule.secIncl _ hIJ z) =
      (OModulePresheaf.unit ((𝟙 (projectiveSpace R n)) ≫ projectiveSpaceToSpec R n)).res
        (negativeCoordinateIntersection_mono R n hIJ)
        (positiveTwistingCoefficientEquiv R n d i hi z) := by
  rw [positiveTwistingCoefficientEquiv_apply, positiveTwistingCoefficientEquiv_apply,
    GradedModule.coordinateShiftEquiv_restrict]
  exact unitFreeFractionEquiv_restrict R n hIJ ⟨i, hi⟩
    (GradedModule.coordinateShiftEquiv (GradedModule.free R n) d i hi z)

private theorem coordinateMonomial_add_single
    (a : Fin (n + 1) → ℕ) (i : Fin (n + 1)) (d : ℕ) :
    (∏ j, (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) R) ^
        (a + Pi.single (M := fun _ : Fin (n + 1) => ℕ) i d) j) =
      (∏ j, (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) R) ^ a j) *
        (MvPolynomial.X i) ^ d := by
  have hs : (∏ j, (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) R) ^
      Pi.single (M := fun _ : Fin (n + 1) => ℕ) i d j) = (MvPolynomial.X i) ^ d := by
    rw [Finset.prod_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ hji
      rw [Pi.single_eq_of_ne (M := fun _ : Fin (n + 1) => ℕ) hji d, pow_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, hs]

private theorem coordinate_fraction_eq
    (S : Submonoid (MvPolynomial (Fin (n + 1)) R))
    (a : Fin (n + 1) → ℕ) (p : MvPolynomial (Fin (n + 1)) R)
    (d : ℕ) (i j : Fin (n + 1))
    (hi : (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) ∈ S)
    (hdi : (∏ k, (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) R) ^
      (a + Pi.single (M := fun _ : Fin (n + 1) => ℕ) i d) k) ∈ S)
    (hdj : (∏ k, (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) R) ^
      (a + Pi.single (M := fun _ : Fin (n + 1) => ℕ) j d) k) ∈ S) :
    Localization.mk (S := S) p
        ⟨∏ k, (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) R) ^
          (a + Pi.single (M := fun _ : Fin (n + 1) => ℕ) i d) k, hdi⟩ =
      (Localization.mk (S := S) (MvPolynomial.X j)
        ⟨(MvPolynomial.X i) ^ 1, pow_mem hi 1⟩) ^ d *
        Localization.mk (S := S) p
          ⟨∏ k, (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) R) ^
            (a + Pi.single (M := fun _ : Fin (n + 1) => ℕ) j d) k, hdj⟩ := by
  rw [Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, Submonoid.coe_mul, SubmonoidClass.coe_pow,
    pow_one, one_mul, coordinateMonomial_add_single]
  ring

/-- Changing the coordinate produces the actual transition function
of `O(d)` on the original coordinate intersection. -/
theorem positiveTwistingCoefficientEquiv_transition
    {I : Finset (Fin (n + 1))} (i : Fin (n + 1)) (hi : i ∈ I)
    (j : Fin (n + 1)) (hj : j ∈ I)
    (z : GradedModule.sec D I) :
    (show Γ(projectiveSpace R n, coordinateIntersection R n I) from
      positiveTwistingCoefficientEquiv R n d i hi z) =
      rO (coordinateIntersection_le_standardOpen R n hi)
          (coordinateRatioSection R n i j) ^ d *
        (show Γ(projectiveSpace R n, coordinateIntersection R n I) from
          positiveTwistingCoefficientEquiv R n d j hj z) := by
  obtain ⟨q, rfl⟩ := Quotient.exists_rep z
  let qi : GradedModule.Frac (GradedModule.free R n) I :=
    GradedModule.coordinateDenominatorFrac (GradedModule.free R n) d i hi q
  let qj : GradedModule.Frac (GradedModule.free R n) I :=
    GradedModule.coordinateDenominatorFrac (GradedModule.free R n) d j hj q
  let ci : Γ(projectiveSpace R n, coordinateIntersection R n I) :=
    positiveTwistingCoefficientEquiv R n d i hi (GradedModule.sec.mk _ I q)
  let cj : Γ(projectiveSpace R n, coordinateIntersection R n I) :=
    positiveTwistingCoefficientEquiv R n d j hj (GradedModule.sec.mk _ I q)
  let ui : Γ(projectiveSpace R n, coordinateIntersection R n I) :=
    unitFreeFractionEquiv R n I ⟨i, hi⟩ (GradedModule.sec.mk _ I qi)
  let uj : Γ(projectiveSpace R n, coordinateIntersection R n I) :=
    unitFreeFractionEquiv R n I ⟨j, hj⟩ (GradedModule.sec.mk _ I qj)
  have hci : ci = ui := congrArg (unitFreeFractionEquiv R n I ⟨i, hi⟩)
    (GradedModule.coordinateShiftEquiv_apply_mk (GradedModule.free R n) d i hi q)
  have hcj : cj = uj := congrArg (unitFreeFractionEquiv R n I ⟨j, hj⟩)
    (GradedModule.coordinateShiftEquiv_apply_mk (GradedModule.free R n) d j hj q)
  change ci = rO (coordinateIntersection_le_standardOpen R n hi)
    (coordinateRatioSection R n i j) ^ d * cj
  rw [hci, hcj]
  apply Subtype.ext
  funext x
  let P : ProjectiveSpectrum 𝒜 := x.val
  have : P.asHomogeneousIdeal.toIdeal.IsPrime := P.isPrime
  have hxi : (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) ∈
      P.asHomogeneousIdeal.toIdeal.primeCompl :=
    coordinateIntersection_le_standardOpen R n hi x.property
  let vi : HomogeneousLocalization 𝒜 P.asHomogeneousIdeal.toIdeal.primeCompl := ui.val x
  let vj : HomogeneousLocalization 𝒜 P.asHomogeneousIdeal.toIdeal.primeCompl := uj.val x
  let vr : HomogeneousLocalization 𝒜 P.asHomogeneousIdeal.toIdeal.primeCompl :=
    (rO (coordinateIntersection_le_standardOpen R n hi)
      (coordinateRatioSection R n i j)).val x
  let p : MvPolynomial (Fin (n + 1)) R := q.num
  let deni : P.asHomogeneousIdeal.toIdeal.primeCompl :=
    ⟨∏ k, (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) R) ^ qi.denExp k,
      coordinateMonomial_mem_of_supported R n _ I qi.denExp qi.hden
        (fun k hk => coordinateIntersection_le_standardOpen R n (i := k) hk x.property)⟩
  let denj : P.asHomogeneousIdeal.toIdeal.primeCompl :=
    ⟨∏ k, (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) R) ^ qj.denExp k,
      coordinateMonomial_mem_of_supported R n _ I qj.denExp qj.hden
        (fun k hk => coordinateIntersection_le_standardOpen R n (i := k) hk x.property)⟩
  have hvi : vi.val = Localization.mk (S := P.asHomogeneousIdeal.toIdeal.primeCompl)
      p deni := unitFreeFractionEquiv_apply_mk_val R n I ⟨i, hi⟩ qi x
  have hvj : vj.val = Localization.mk (S := P.asHomogeneousIdeal.toIdeal.primeCompl)
      p denj := unitFreeFractionEquiv_apply_mk_val R n I ⟨j, hj⟩ qj x
  have hratio : vr.val =
      Localization.mk (S := P.asHomogeneousIdeal.toIdeal.primeCompl) (MvPolynomial.X j)
        ⟨(MvPolynomial.X i) ^ 1, pow_mem hxi 1⟩ := rfl
  apply HomogeneousLocalization.val_injective
  change vi.val = (vr ^ d * vj).val
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow, hvi, hvj, hratio]
  exact coordinate_fraction_eq R n P.asHomogeneousIdeal.toIdeal.primeCompl
    q.denExp p d i j hxi deni.property denj.property

local notation "M" => positiveTwistingSheaf R n d
local notation "C" => positiveTwistingCocycle R n d

/-- Sending the actual coefficient into an actual local frame identifies
degree-`d` fractions with sections of the glued negative line bundle. -/
def positiveTwistingSectionEquivAt {I : Finset (Fin (n + 1))}
    (i : Fin (n + 1)) (hi : i ∈ I) :
    GradedModule.sec D I ≃ₗ[R] sectionModuleOverBase (B) M (coordinateIntersection R n I) :=
  let h := coordinateIntersection_le_standardOpen R n hi
  (positiveTwistingCoefficientEquiv R n d i hi).trans
    ((isFrameOn_glueFrame C (ULift.up i)).sectionEquivOverBase (B) h h)

private theorem positiveTwistingFrames_transition {I : Finset (Fin (n + 1))}
    (i : Fin (n + 1)) (hi : i ∈ I) (j : Fin (n + 1)) (hj : j ∈ I) :
    (M).presheaf.map (homOfLE (coordinateIntersection_le_standardOpen R n hj)).op
        (glueFrame C (ULift.up j)) =
      rO (coordinateIntersection_le_standardOpen R n hi)
          (coordinateRatioSection R n i j) ^ d •
        (M).presheaf.map (homOfLE (coordinateIntersection_le_standardOpen R n hi)).op
          (glueFrame C (ULift.up i)) := by
  have h := glueFrame_restrict_eq_smul C (ULift.up i) (ULift.up j) (V := coordinateIntersection R n I)
    (le_inf (coordinateIntersection_le_standardOpen R n hi) (coordinateIntersection_le_standardOpen R n hj))
  refine h.trans (congrArg (· • _) ?_)
  change rO _ (rO _ (coordinateRatioSection R n i j) ^ d) = _
  rw [map_pow, rO_rO]

theorem positiveTwistingSectionEquivAt_independent
    {I : Finset (Fin (n + 1))} (i : Fin (n + 1)) (hi : i ∈ I)
    (j : Fin (n + 1)) (hj : j ∈ I) (z : GradedModule.sec D I) :
    positiveTwistingSectionEquivAt R n d i hi z =
      positiveTwistingSectionEquivAt R n d j hj z := by
  let V := coordinateIntersection R n I
  let ci : Γ(projectiveSpace R n, V) := positiveTwistingCoefficientEquiv R n d i hi z
  let cj : Γ(projectiveSpace R n, V) := positiveTwistingCoefficientEquiv R n d j hj z
  let r : Γ(projectiveSpace R n, V) := rO (coordinateIntersection_le_standardOpen R n hi)
    (coordinateRatioSection R n i j)
  let si : Γ(M, V) := (M).presheaf.map (homOfLE (coordinateIntersection_le_standardOpen R n hi)).op
    (glueFrame C (ULift.up i))
  let sj : Γ(M, V) := (M).presheaf.map (homOfLE (coordinateIntersection_le_standardOpen R n hj)).op
    (glueFrame C (ULift.up j))
  have hc : ci = r ^ d * cj := positiveTwistingCoefficientEquiv_transition R n d i hi j hj z
  have hs : sj = r ^ d • si := positiveTwistingFrames_transition R n d i hi j hj
  change ci • si = cj • sj
  calc
    ci • si = (r ^ d * cj) • si := congrArg (· • si) hc
    _ = cj • (r ^ d • si) := (congrArg (· • si) (mul_comm (r ^ d) cj)).trans (mul_smul _ _ _)
    _ = cj • sj := congrArg (cj • ·) hs.symm

theorem positiveTwistingSectionEquivAt_restrict
    {I J : Finset (Fin (n + 1))}
    (hIJ : I ⊆ J) (i : Fin (n + 1)) (hi : i ∈ I) (z : GradedModule.sec D I) :
    sectionRestrictionOverBase (B) M (negativeCoordinateIntersection_mono R n hIJ)
      (positiveTwistingSectionEquivAt R n d i hi z) =
        positiveTwistingSectionEquivAt R n d i (hIJ hi) (GradedModule.secIncl D hIJ z) := by
  let hI := coordinateIntersection_le_standardOpen R n hi
  let hJ := coordinateIntersection_le_standardOpen R n (hIJ hi)
  let h := negativeCoordinateIntersection_mono R n hIJ
  let hs := isFrameOn_glueFrame C (ULift.up i)
  let c := positiveTwistingCoefficientEquiv R n d i hi z
  have hc := positiveTwistingCoefficientEquiv_restrict R n d hIJ i hi z
  exact (hs.sectionEquivOverBase_restrict (B) hI hI h c).trans
    (congrArg (hs.sectionEquivOverBase (B) hJ hJ) hc.symm)

/-- A restriction-compatible actual trivialization independent of the
coordinate chosen on a nonempty intersection. -/
def positiveTwistingSectionEquiv (I : Finset (Fin (n + 1))) (hI : I.Nonempty) :
    GradedModule.sec D I ≃ₗ[R] sectionModuleOverBase (B) M (coordinateIntersection R n I) :=
  positiveTwistingSectionEquivAt R n d (I.min' hI) (Finset.min'_mem I hI)

theorem positiveTwistingSectionEquiv_restrict {I J : Finset (Fin (n + 1))}
    (hIJ : I ⊆ J) (hI : I.Nonempty) (z : GradedModule.sec D I) :
    sectionRestrictionOverBase (B) M (negativeCoordinateIntersection_mono R n hIJ)
      (positiveTwistingSectionEquiv R n d I hI z) =
        positiveTwistingSectionEquiv R n d J (hI.mono hIJ) (GradedModule.secIncl D hIJ z) :=
  (positiveTwistingSectionEquivAt_restrict R n d hIJ (I.min' hI) (Finset.min'_mem I hI) z).trans
    (positiveTwistingSectionEquivAt_independent R n d
      (I.min' hI) (hIJ (Finset.min'_mem I hI))
      (J.min' (hI.mono hIJ)) (Finset.min'_mem J (hI.mono hIJ)) (GradedModule.secIncl D hIJ z))

end QtSelection.Geometry.Canonical.ProjectiveSpace
