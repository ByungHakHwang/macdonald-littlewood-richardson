import QtSelection.Geometry.Canonical.ProjectiveNativeTopQuotient
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Standard Čech vanishing for negative projective twists

A strictly negative twist in positive projective dimension can have
cohomology only in the top degree. Its top cohomology also vanishes
when the absolute value of the twist is less than the number of coordinates.
-/

noncomputable section

open scoped ProjSpaceCech.Twist
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace ProjSpaceCech
open QtSelection.Geometry.Canonical.ProjectiveCech

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u
variable (R : Type u) [CommRing R] (m : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "N" => (m + 1)
local notation "K" => (m + 1 + 1)
local notation "Cover" => stdCoverPullback (𝟙 (projectiveSpace R (m + 1)))

open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist
  (subsingleton_cohomology_of_lt subsingleton_cohomology_succ_of_le coeff_zero
    ext_coeff ker_edge vtx eq_vtx img_vtx coeff coeff_of_not)

/-- In positive projective dimension, the standard Čech cohomology
of a negative twist vanishes in all positive degrees away from the top. -/
theorem actualNegativeCech_subsingleton_of_ne_top (e i : ℕ) (hi : i ≠ m) :
    Subsingleton ((negativeTwistingSectionPresheaf R N e).HSucc (Cover) i) := by
  have : Subsingleton (Twist.H R N (-(e : ℤ)) (i + 1)) := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact subsingleton_cohomology_succ_of_le R (-(e : ℤ)) (by omega)
    · exact subsingleton_cohomology_of_lt R N (-(e : ℤ)) (by omega)
  exact (actualNegativePositiveCechEquiv R m e i).injective.subsingleton

/-- A strictly negative twist on projective space of positive dimension
has zero standard Čech cohomology in degree zero. -/
theorem actualNegativeCech_subsingleton_zero (e : ℕ) (he : 0 < e) :
    Subsingleton ((negativeTwistingSectionPresheaf R N e).H0 (Cover)) := by
  have hz : ∀ z : Twist.H R N (-(e : ℤ)) 0, z = 0 := by
    rintro ⟨f, hf⟩
    apply Subtype.ext
    change f = 0
    apply ext_coeff R (-(e : ℤ))
    intro t a
    rw [coeff_zero]
    by_cases ha : ∑ j, a j = -(e : ℤ)
    · obtain ⟨j, hj⟩ : ∃ j, a j < 0 := by
        by_contra! hn
        have hs : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => hn j
        omega
      obtain ⟨k, hk⟩ : ∃ k : Fin K, k ≠ j :=
        Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) j
      rw [eq_vtx t, ker_edge R (-(e : ℤ)) hf (t.val 0) k]
      apply coeff_of_not
      rw [img_vtx]
      exact fun h => hk ((Finset.mem_singleton.mp (h ((Twist.mem_negSupp N).mpr hj))).symm)
    · rw [coeff, dite_eq_right (fun h => ha h.1)]
  have : Subsingleton (Twist.H R N (-(e : ℤ)) 0) := ⟨fun x y => (hz x).trans (hz y).symm⟩
  exact (actualNegativeZeroCechEquiv R m e).injective.subsingleton

/-- A negative twist of absolute degree below the number of coordinates
also has zero cohomology in the top degree. -/
theorem actualNegativeTopCech_subsingleton_of_degree_lt (e : ℕ) (he : e < K) :
    Subsingleton ((negativeTwistingSectionPresheaf R N e).HSucc (Cover) m) := by
  have : IsEmpty (NegativeExponent K (-(e : ℤ))) := ⟨fun a => by
    have h : (∑ i, a.val.val i) ≤ ∑ _ : Fin K, (-1 : ℤ) :=
      Finset.sum_le_sum fun i _ => by have := a.property i; omega
    rw [a.val.property, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    omega⟩
  exact ((actualNegativeTopQuotientEquiv R m e).trans
    (topQuotientEquivNegative R K (-(e : ℤ)))).injective.subsingleton

end QtSelection.Geometry.Canonical.ProjectiveSpace
