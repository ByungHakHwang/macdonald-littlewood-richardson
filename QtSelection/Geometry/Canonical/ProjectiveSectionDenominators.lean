import QtSelection.Geometry.Canonical.ProjectiveNegativeQuasicoherence
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Upstream.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentAffineLocalization

/-!
# Extending a projective chart section after clearing denominators
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.GlueOfCocycle
open AlgebraicCurves.Cohomology.Cech.Proofs
open OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (n : ℕ)

local notation "I" => Fin (n + 1)
local notation "P" => projectiveSpace R n
local notation "U" => standardOpen R n
local notation "r" => coordinateRatioSection R n

/-- The overlap of two actual coordinate charts is principal in either chart. -/
theorem basicOpen_coordinateRatioSection (j k : I) :
    (P).basicOpen (r j k) = U j ⊓ U k := by
  rw [show r j k = (Proj.awayToSection (MvPolynomial.homogeneousSubmodule I R)
      (MvPolynomial.X j)).hom (ratio R n j k) from rfl]
  rw [show ratio R n j k = HomogeneousLocalization.Away.mk
      (MvPolynomial.homogeneousSubmodule I R) (ProjSpace.X_mem_one R n j) 1
      (MvPolynomial.X k) (by simpa using ProjSpace.X_mem_one R n k) from rfl,
    ClosedImmCech.proj_basicOpen_awayMk j (ProjSpace.X_mem_one R n k),
    Proj.basicOpen_mul]

private theorem isAffineOpen_projectiveChart (j : I) : IsAffineOpen (U j) :=
  Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one R n j) (by decide)

variable {R n} (M : Scheme.Modules
  (projectiveSpace R n))

private abbrev restrictSection {V W : (P).Opens} (h : V ≤ W) (s : Γ(M, W)) : Γ(M, V) :=
  M.presheaf.map (homOfLE h).op s

private theorem restrictSection_trans {V W Z : (P).Opens} (h : V ≤ W) (h' : W ≤ Z)
    (s : Γ(M, Z)) :
    restrictSection M h (restrictSection M h' s) = restrictSection M (h.trans h') s := by
  rw [restrictSection, restrictSection, ← M.presheaf.map_comp_apply]
  rfl

private theorem restrictSection_smul {V W : (P).Opens} (h : V ≤ W) (a : Γ(P, W))
    (s : Γ(M, W)) :
    restrictSection M h (a • s) = rO h a • restrictSection M h s :=
  M.map_smul _ _ _

private theorem restrictSection_sub {V W : (P).Opens} (h : V ≤ W) (a b : Γ(M, W)) :
    restrictSection M h (a - b) = restrictSection M h a - restrictSection M h b :=
  map_sub (M.presheaf.map (homOfLE h).op).hom _ _

private theorem smul_pow_comp_of_mul {A E : Type*} [CommRing A] [AddCommGroup E] [Module A E]
    (a b c : A) (h : a * b = c) (d : ℕ) (s : E) :
    a ^ d • (b ^ d • s) = c ^ d • s := by rw [← mul_smul, ← mul_pow, h]

variable [M.IsQuasicoherent]

private theorem basicOpenLocalizationWithOpen {W V : (P).Opens} (hW : IsAffineOpen W)
    (f : Γ(P, W)) (hV : (P).basicOpen f = V) (h : V ≤ W) :
    (∀ x : Γ(M, V), ∃ (q : ℕ) (y : Γ(M, W)), restrictSection M h y = (rO h f) ^ q • x) ∧
    (∀ y : Γ(M, W), restrictSection M h y = 0 → ∃ q : ℕ, f ^ q • y = 0) := by
  subst V
  have hf := basicOpenLocalization_of_isQuasicoherent M ⟨W, hW⟩ f
  refine ⟨fun x ↦ ?_, hf.2⟩
  obtain ⟨q, y, hy⟩ := hf.1 x
  exact ⟨q, y, hy.trans (by rw [map_pow])⟩

private theorem coordinateSectionLifts (i : I) (s : Γ(M, U i)) (D : ℕ) :
    ∃ q ≥ D, ∃ t : ∀ j : I, Γ(M, U j),
      ∀ j, restrictSection M (inf_le_left : U j ⊓ U i ≤ U j) (t j) =
        (rO (inf_le_left : U j ⊓ U i ≤ U j) (r j i)) ^ q •
          restrictSection M (inf_le_right : U j ⊓ U i ≤ U i) s := by
  have hlift (j : I) : ∃ (q : ℕ) (t : Γ(M, U j)),
      restrictSection M (inf_le_left : U j ⊓ U i ≤ U j) t =
        (rO (inf_le_left : U j ⊓ U i ≤ U j) (r j i)) ^ q •
          restrictSection M (inf_le_right : U j ⊓ U i ≤ U i) s := by
    exact (basicOpenLocalizationWithOpen M (isAffineOpen_projectiveChart R n j) (r j i)
      (basicOpen_coordinateRatioSection R n j i) inf_le_left).1 (restrictSection M inf_le_right s)
  choose d t ht using hlift
  let q := D + ⨆ j, d j
  have hq (j : I) : d j ≤ q := (le_ciSup (Finite.bddAbove_range _) j).trans (Nat.le_add_left _ _)
  refine ⟨q, Nat.le_add_right _ _, fun j ↦ (r j i) ^ (q - d j) • t j, ?_⟩
  intro j
  rw [restrictSection_smul, map_pow, ht j, ← mul_smul, ← pow_add, Nat.sub_add_cancel (hq j)]

private theorem coordinateSectionAgreement (i : I) (s : Γ(M, U i))
    (q : ℕ) (t : ∀ j : I, Γ(M, U j))
    (ht : ∀ j, restrictSection M (inf_le_left : U j ⊓ U i ≤ U j) (t j) =
      (rO (inf_le_left : U j ⊓ U i ≤ U j) (r j i)) ^ q •
        restrictSection M (inf_le_right : U j ⊓ U i ≤ U i) s) (j k : I) :
    ∃ m : ℕ, (rO (inf_le_left : U j ⊓ U k ≤ U j) (r j i)) ^ m •
      (restrictSection M (inf_le_left : U j ⊓ U k ≤ U j) (t j) -
        (rO (inf_le_left : U j ⊓ U k ≤ U j) (r j k)) ^ q •
          restrictSection M (inf_le_right : U j ⊓ U k ≤ U k) (t k)) = 0 := by
  let W := U j ⊓ U k
  let c := rO (inf_le_left : W ≤ U j) (r j i)
  have hW : IsAffineOpen W := by
    change IsAffineOpen (U j ⊓ U k)
    rw [← basicOpen_coordinateRatioSection R n j k]
    exact (isAffineOpen_projectiveChart R n j).basicOpen _
  let V := (P).basicOpen c
  have hV : V = W ⊓ U i := by
    dsimp [V, c]
    rw [Scheme.basicOpen_res, basicOpen_coordinateRatioSection]
    rw [← inf_assoc, inf_eq_left.mpr (inf_le_left : W ≤ U j)]
  have hj : V ≤ U j ⊓ U i := by rw [hV]; exact le_inf (inf_le_left.trans inf_le_left) inf_le_right
  have hk : V ≤ U k ⊓ U i := by rw [hV]; exact le_inf (inf_le_left.trans inf_le_right) inf_le_right
  let hVj : V ≤ U j := hj.trans inf_le_left
  let hVk : V ≤ U k := hk.trans inf_le_left
  let hVi : V ≤ U i := hj.trans inf_le_right
  let hVW : V ≤ W := (P).basicOpen_le c
  apply (basicOpenLocalizationWithOpen M hW c rfl hVW).2
  change restrictSection M hVW (_ - _ • _) = 0
  rw [restrictSection_sub, restrictSection_smul, restrictSection_trans, restrictSection_trans, map_pow,
    rO_rO, sub_eq_zero]
  change restrictSection M hVj (t j) =
    (rO hVj (r j k)) ^ q • restrictSection M hVk (t k)
  have hr (l : I) (h : V ≤ U l ⊓ U i) :
      restrictSection M (h.trans inf_le_left) (t l) =
        (rO (h.trans inf_le_left) (r l i)) ^ q • restrictSection M hVi s := by
    rw [← restrictSection_trans M h inf_le_left, ht l, restrictSection_smul, map_pow,
      rO_rO, restrictSection_trans]
  rw [hr j hj, hr k hk]
  exact (smul_pow_comp_of_mul _ _ _ (coordinateRatioSection_mul R n j k i hVj hVk) q _).symm

/-- For any lower bound on the degree, a section on one native chart
extends to compatible coefficients for a morphism from a negative twist. -/
theorem exists_projectiveTwistChartSections (i : I) (s : Γ(M, U i)) (D : ℕ) :
    ∃ d ≥ D, ∃ t : ∀ j : I, Γ(M, U j), t i = s ∧
      ∀ j k, restrictSection M (inf_le_left : U j ⊓ U k ≤ U j) (t j) =
        (rO (inf_le_left : U j ⊓ U k ≤ U j) (r j k)) ^ d •
          restrictSection M (inf_le_right : U j ⊓ U k ≤ U k) (t k) := by
  obtain ⟨q, hq, t, ht⟩ := coordinateSectionLifts M i s D
  choose m hm using fun j k ↦ coordinateSectionAgreement M i s q t ht j k
  let B := ⨆ j, ⨆ k, m j k
  have hB (j k : I) : m j k ≤ B :=
    le_ciSup_of_le (Finite.bddAbove_range _) j (le_ciSup (Finite.bddAbove_range _) k)
  let t' (j : I) := (r j i) ^ B • t j
  refine ⟨q + B, hq.trans (Nat.le_add_right _ _), t', ?_, ?_⟩
  · have hi := ht i
    simp only [coordinateRatioSection_self, map_one, one_pow, one_smul] at hi
    change (r i i) ^ B • t i = s
    rw [coordinateRatioSection_self, one_pow, one_smul]
    let e : op (U i) ⟶ op (U i ⊓ U i) := (eqToHom (inf_idem (a := U i))).op
    exact (ConcreteCategory.bijective_of_isIso (M.presheaf.map e)).1 hi
  · intro j k
    let W := U j ⊓ U k
    let a := rO (inf_le_left : W ≤ U j) (r j i)
    let b := rO (inf_le_left : W ≤ U j) (r j k)
    let c := rO (inf_le_right : W ≤ U k) (r k i)
    let x := restrictSection M (inf_le_left : W ≤ U j) (t j)
    let y := restrictSection M (inf_le_right : W ≤ U k) (t k)
    have hz : a ^ B • (x - b ^ q • y) = 0 := by
      rw [← Nat.sub_add_cancel (hB j k), pow_add, mul_smul, hm j k, smul_zero]
    rw [smul_sub, sub_eq_zero] at hz
    simp only [t', restrictSection_smul, map_pow]
    change a ^ B • x = b ^ (q + B) • (c ^ B • y)
    rw [hz, pow_add, mul_smul, smul_comm (a ^ B) (b ^ q),
      smul_pow_comp_of_mul _ _ _ (coordinateRatioSection_mul R n j k i inf_le_left inf_le_right)]

end QtSelection.Geometry.Canonical.ProjectiveSpace
