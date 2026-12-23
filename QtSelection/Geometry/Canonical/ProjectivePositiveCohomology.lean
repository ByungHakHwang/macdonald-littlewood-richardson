/-
Anthropic FLT upstream notice: Copyright 2026 Anthropic, PBC.
Released under Apache 2.0 license as described in ../../Upstream/NYLL/LICENSE.
Adapted Anthropic FLT source (pinned comparison revision):
https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/P2M/Sol/S_ProjSpaceCech_Twist_finite_cohomology.lean
Upstream NOTICE: https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/NOTICE
Upstream per-file ATTRIBUTION (earlier FLT and Mathlib notices): https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/ATTRIBUTION.md

Local adaptation and maintenance: Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
AI assistance in local adaptation and maintenance: OpenAI Codex.

QtSelection changed the NYLL import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import paths for this extract.
-/

/- Adapted the upstream degree-zero cocycle argument into a polynomial equivalence. -/

import QtSelection.Geometry.Canonical.ProjectivePositiveCech
import QtSelection.Geometry.Canonical.ProjectiveHomogeneousDuality
import QtSelection.Geometry.Canonical.ProjectiveOrderedCechHomology
import QtSelection.Geometry.Cohomology.NativeOrderedCechGlobalSections

/-!
# Standard Čech cohomology of positive projective twists

In degree zero, compatible coordinate fractions are exactly homogeneous
polynomials. Every higher standard Čech cohomology group vanishes.
-/

noncomputable section

open scoped ProjSpaceCech.Twist
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ProjSpace ProjSpaceCech
open Scheme.Modules
open QtSelection.Geometry.Canonical.ProjectiveCech
open QtSelection.Geometry.Cohomology.IncreasingCech
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist
  (sfull img_sfull eq_sfull coeff_eq coeff_d coeff_of_not basis_mem_range)
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_nonempty_HEquiv_FD.ProjSpaceCech
  (GradedModule.cochainTwistEquiv GradedModule.cochainTwistEquiv_comm)

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist
  (constSec constSec_mem_ker coeff_constSec coeff coeff_eq ext_coeff ker_edge coeff_of_not
    vtx eq_vtx img_vtx)

section PolynomialCocycles

variable (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)

private def modelConstSec : (Twist.Mon n d ∅ →₀ R) →ₗ[R] Twist.H R n d 0 :=
  (constSec R d).codRestrict (LinearMap.ker (Twist.d R n d 0)) (constSec_mem_ker R d)

private theorem modelConstSec_injective : Function.Injective (modelConstSec R n d) := by
  intro x y h
  apply Finsupp.ext
  intro b
  let a := b.val
  have ha : ∑ j, a j = d ∧ Twist.negSupp n a = ∅ :=
    ⟨b.property.1, Finset.subset_empty.mp b.property.2⟩
  have hxy := congrArg (fun z : Twist.H R n d 0 => coeff R d z.val (vtx (0 : Fin (n + 1))) a) h
  change coeff R d (constSec R d x) (vtx (0 : Fin (n + 1))) a =
    coeff R d (constSec R d y) (vtx (0 : Fin (n + 1))) a at hxy
  rw [coeff_constSec, coeff_constSec, dite_eq_left ha, dite_eq_left ha] at hxy
  exact hxy

/- The degree-zero surjection follows the source proof of `Twist.H_zero_finite`.
The same map is injective by extracting a single vertex coefficient. -/
private theorem modelConstSec_surjective (hn : 1 ≤ n) : Function.Surjective (modelConstSec R n d) := by
  rintro ⟨f, hf⟩
  refine ⟨Finsupp.comapDomain (Twist.Mon.incl n d (Finset.empty_subset _))
    (f (vtx 0)) (Set.injOn_of_injective (Twist.Mon.incl_injective n d _)),
    Subtype.ext (ext_coeff R d fun t a => ?_)⟩
  change coeff R d (constSec R d _) t a = coeff R d f t a
  rw [coeff_constSec]
  split_ifs with hok
  · erw [Finsupp.comapDomain_apply,
      show Twist.Mon.incl n d (Finset.empty_subset _) ⟨a, hok.1, hok.2.le⟩
        = (⟨a, hok.1, hok.2.le.trans (Finset.empty_subset _)⟩ :
          Twist.Mon n d (Idx.img n (vtx 0))) from rfl,
      ← coeff_eq R d f (vtx 0), eq_vtx t, ker_edge R d hf]
  · by_cases hokt : ∑ j, a j = d ∧ Twist.negSupp n a ⊆ Idx.img n t
    · have hns : Twist.negSupp n a ⊆ {t.val 0} := by
        rw [← img_vtx (t.val 0), ← eq_vtx t]; exact hokt.2
      have hne : Twist.negSupp n a ≠ ∅ := fun h => hok ⟨hokt.1, h⟩
      obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), k ≠ t.val 0 :=
        Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) (t.val 0)
      rw [eq_vtx t, ker_edge R d hf (t.val 0) k, coeff_of_not]
      rw [img_vtx]
      exact fun h => hk ((Finset.mem_singleton.mp
        (h (Finset.nonempty_iff_ne_empty.mpr hne).choose_spec)).symm.trans
        (Finset.mem_singleton.mp (hns (Finset.nonempty_iff_ne_empty.mpr hne).choose_spec)))
    · rw [coeff, dite_eq_right hokt]

private def polynomialMonomialEquiv : Twist.Mon n d ∅ ≃ PolynomialExponent (n + 1) d where
  toFun a := ⟨⟨a.val, a.property.1⟩, fun j => not_lt.mp fun h =>
    Finset.notMem_empty j (a.property.2 ((Twist.mem_negSupp n).mpr h))⟩
  invFun a := ⟨a.val.val, a.val.property, fun j hj =>
    False.elim (not_lt_of_ge (a.property j) ((Twist.mem_negSupp n).mp hj))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The model's degree-zero cocycles are exactly the homogeneous
polynomials detected on every coordinate vertex. -/
def projectivePolynomialModelZeroEquiv (e : ℕ) (hn : 1 ≤ n) :
    Twist.H R n (e : ℤ) 0 ≃ₗ[R] MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R e :=
  ((LinearEquiv.ofBijective (modelConstSec R n (e : ℤ))
    ⟨modelConstSec_injective R n (e : ℤ), modelConstSec_surjective R n (e : ℤ) hn⟩).symm.trans
      (Finsupp.domLCongr (R := R) (M := R) (polynomialMonomialEquiv n (e : ℤ)))).trans
    (negativeTwistPolynomialEquiv R n e)

end PolynomialCocycles

variable (R : Type u) [CommRing R] (m : ℕ)

local notation "N" => (m + 1)
local notation "K" => (m + 1 + 1)

attribute [local instance] GradedModule.acg GradedModule.modR GradedModule.Frac.setoid
  GradedModule.sec.instAddCommGroup GradedModule.sec.instModule
  MvPolynomial.gradedAlgebra

open scoped ProjSpaceCech.GradedModule
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin K) R
local notation "Cover" => stdCoverPullback (𝟙 (projectiveSpace R (m + 1)))

private def positiveTwistingModelCochainEquiv (e q : ℕ) :
    Twist.cochain R N ((e : ℤ)) q ≃ₗ[R]
      (positiveTwistingSectionPresheaf R N e).cochain (Cover) q :=
  (GradedModule.cochainTwistEquiv (R := R) (n := N) ((e : ℤ)) q).trans
    (positiveTwistingCochainEquiv R N e q)

private theorem positiveTwistingModelCochainEquiv_d (e q : ℕ)
    (x : Twist.cochain R N ((e : ℤ)) q) :
    positiveTwistingModelCochainEquiv R m e (q + 1) (Twist.d R N ((e : ℤ)) q x) =
      (positiveTwistingSectionPresheaf R N e).d (Cover) q
        (positiveTwistingModelCochainEquiv R m e q x) := by
  let F (i : ℕ) := GradedModule.cochainTwistEquiv (R := R) (n := N) ((e : ℤ)) i
  let E (i : ℕ) := positiveTwistingCochainEquiv R N e i
  change E (q + 1) (F (q + 1) (Twist.d R N ((e : ℤ)) q x)) =
    (positiveTwistingSectionPresheaf R N e).d (Cover) q (E q (F q x))
  calc
    _ = E (q + 1) (GradedModule.d (GradedModule.FD R N ((e : ℤ))) q (F q x)) :=
      congrArg (E (q + 1)) (LinearMap.congr_fun (GradedModule.cochainTwistEquiv_comm (R := R)
        (n := N) ((e : ℤ)) q) x).symm
    _ = _ := positiveTwistingCochainEquiv_d R N e q (F q x)

/-- The actual positive twist and Laurent Čech model have equivalent
cohomology in every positive degree. -/
def actualPositiveTwistCechEquiv_succ (e i : ℕ) :
    (positiveTwistingSectionPresheaf R N e).HSucc (Cover) i ≃ₗ[R]
      Twist.H R N ((e : ℤ)) (i + 1) := by
  let S := positiveTwistingSectionPresheaf R N e
  let E := positiveTwistingModelCochainEquiv R m e
  exact (cochainQuotientKernelEquiv R (Twist.d R N ((e : ℤ)) i) (Twist.d R N ((e : ℤ)) (i + 1))
    (S.d (Cover) i) (S.d (Cover) (i + 1)) (E i) (E (i + 1)) (E (i + 2))
    (positiveTwistingModelCochainEquiv_d R m e i)
    (positiveTwistingModelCochainEquiv_d R m e (i + 1))).symm

/-- The actual positive twist and Laurent model have equivalent Čech
cocycles in degree zero. -/
def actualPositiveTwistModelCechEquiv_zero (e : ℕ) :
    (positiveTwistingSectionPresheaf R N e).H0 (Cover) ≃ₗ[R]
      Twist.H R N ((e : ℤ)) 0 :=
  (cochainKernelEquiv R (Twist.d R N ((e : ℤ)) 0)
    ((positiveTwistingSectionPresheaf R N e).d (Cover) 0)
    (positiveTwistingModelCochainEquiv R m e 0)
    (positiveTwistingModelCochainEquiv R m e 1)
    (positiveTwistingModelCochainEquiv_d R m e 0)).symm

/-- The zeroth cohomology of the actual nonnegative twist is the
homogeneous polynomial submodule of the indicated degree. -/
def actualPositiveTwistCechEquiv_zero (e : ℕ) :
    (positiveTwistingSectionPresheaf R N e).H0 (Cover) ≃ₗ[R]
      MvPolynomial.homogeneousSubmodule (Fin K) R e :=
  (actualPositiveTwistModelCechEquiv_zero R m e).trans
    (projectivePolynomialModelZeroEquiv R N e (Nat.succ_le_succ (Nat.zero_le _)))

open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist
  (subsingleton_cohomology_of_lt subsingleton_cohomology_succ_of_le)

/-- Every positive degree of the standard Čech cohomology of a
nonnegative twist vanishes. -/
theorem actualPositiveTwistCech_subsingleton_succ (e q : ℕ) :
    Subsingleton ((positiveTwistingSectionPresheaf R N e).HSucc (Cover) q) := by
  have : Subsingleton (Twist.H R N (e : ℤ) (q + 1)) := by
    rcases lt_trichotomy q m with h | h | h
    · exact subsingleton_cohomology_succ_of_le R (e : ℤ) (by omega)
    · subst q
      have : Subsingleton (TopQuotient R K (e : ℤ)) :=
        topQuotient_subsingleton_of_degree_gt R K (e : ℤ) (by omega)
      exact (nativeTopQuotientEquiv R m (e : ℤ)).injective.subsingleton
    · exact subsingleton_cohomology_of_lt R N (e : ℤ) (by omega)
  exact (actualPositiveTwistCechEquiv_succ R m e q).injective.subsingleton

/-- The actual global sections of the positive twist are the homogeneous
polynomials of the indicated degree, with the original base action. -/
def actualPositiveTwistGlobalSectionsEquiv (e : ℕ) :
    sectionModuleOverBase ((𝟙 (projectiveSpace R (m + 1))) ≫ projectiveSpaceToSpec R N) (positiveTwistingSheaf R N e) ⊤ ≃ₗ[R] 𝒜 e :=
  (nativeGlobalSectionsCechZeroEquiv ((𝟙 (projectiveSpace R (m + 1))) ≫ projectiveSpaceToSpec R N)
    (positiveTwistingSheaf R N e) (Cover)).trans (actualPositiveTwistCechEquiv_zero R m e)

/-- The standard increasing Čech complex of the positive twisting sheaf. -/
abbrev positiveTwistingCechComplex (e : ℕ) : CochainComplex (ModuleCat R) ℕ :=
  QtSelection.Geometry.Cohomology.IncreasingCech.complex (Cover).U
    (sectionFunctor (positiveTwistingSectionPresheaf R N e))

/-- Categorical standard Čech cohomology in degree zero is the native
homogeneous polynomial submodule. -/
def positiveTwistingCechHomologyZeroIso (e : ℕ) :
    (positiveTwistingCechComplex R m e).homology 0 ≅ ModuleCat.of R (𝒜 e) :=
  coordinateHomologyZeroIso (positiveTwistingSectionPresheaf R N e) (Cover) ≪≫
    (actualPositiveTwistCechEquiv_zero R m e).toModuleIso

/-- Categorical standard Čech cohomology in every positive degree vanishes
for a nonnegative twist. -/
theorem positiveTwistingCech_isZero_homology_succ (e q : ℕ) :
    IsZero ((positiveTwistingCechComplex R m e).homology (q + 1)) :=
  (ModuleCat.isZero_of_iff_subsingleton.mpr
    (actualPositiveTwistCech_subsingleton_succ R m e q)).of_iso
      (coordinateHomologyIso (positiveTwistingSectionPresheaf R N e) (Cover) q)

end QtSelection.Geometry.Canonical.ProjectiveSpace
