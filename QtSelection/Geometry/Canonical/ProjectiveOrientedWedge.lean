import QtSelection.Geometry.Canonical.ProjectiveChartOrientations
import QtSelection.Geometry.Canonical.ProjectiveNegativeSections
import QtSelection.Geometry.Canonical.ProjectiveRatioWedge
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Oriented relative volume forms on projective space

The sign of each coordinate frame compensates for the permutation sign
of its comparison with another chart, so the oriented form transforms
by exactly the native negative-twist transition.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace Scheme.Modules.GlueOfCocycle
open exteriorPower

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open ProjectiveCech

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] {n : ℕ}

local notation "P" => projectiveSpace R (n + 1)
local notation "U" => standardOpen R (n + 1)

/-- The signed wedge of the coordinate-ratio differentials for chart `i`,
evaluated on any subopen of that chart. -/
def projectiveOrientedRatioWedge (i : Fin (n + 1 + 1)) {V : (P).Opens} (hi : V ≤ U i)
    {S M : Type*} [CommRing S] [Algebra S Γ(P, V)]
    [AddCommGroup M] [Module Γ(P, V) M] [Module S M] (D : Derivation S Γ(P, V) M) :
    ⋀[Γ(P, V)]^(n + 1) M :=
  ((Equiv.Perm.sign (Equiv.swap 0 i) : ℤ) : Γ(P, V)) •
    ιMulti Γ(P, V) (n + 1) (fun k =>
      D (rO hi (coordinateRatioSection R (n + 1) i (projectiveChartFrame i k).val)))

private theorem apply_projectiveFrameOrientation {C M : Type*} [CommRing C]
    [AddCommGroup M] [Module C M] {i j : Fin (n + 1 + 1)} (hij : i ≠ j)
    (vi vj : Fin (n + 1) → M) (t : C)
    (hW : ιMulti C (n + 1) (vj ∘ projectiveChartTransitionPerm i j) =
      -(t ^ (n + 2)) • ιMulti C (n + 1) vi) :
    ((Equiv.Perm.sign (Equiv.swap 0 j) : ℤ) : C) • ιMulti C (n + 1) vj =
      t ^ (n + 2) • (((Equiv.Perm.sign (Equiv.swap 0 i) : ℤ) : C) • ιMulti C (n + 1) vi) := by
  let si : C := (Equiv.Perm.sign (Equiv.swap 0 i) : ℤ)
  let sj : C := (Equiv.Perm.sign (Equiv.swap 0 j) : ℤ)
  let sσ : C := (Equiv.Perm.sign (projectiveChartTransitionPerm i j) : ℤ)
  rw [AlternatingMap.map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul C] at hW
  change sσ • ιMulti C (n + 1) vj = -(t ^ (n + 2)) • ιMulti C (n + 1) vi at hW
  have hs : sσ = -(si * sj) := by
    have h := congrArg (fun u : ℤˣ => ((u : ℤ) : C)) (sign_projectiveChartTransitionPerm hij)
    simpa only [Units.val_neg, Units.val_mul, Int.cast_neg, Int.cast_mul, si, sj, sσ] using h
  have hsi : si * si = 1 := by
    have h := congrArg (fun u : ℤˣ => ((u : ℤ) : C))
      (Int.units_mul_self (Equiv.Perm.sign (Equiv.swap 0 i)))
    simpa only [Units.val_mul, Units.val_one, Int.cast_mul, Int.cast_one, si] using h
  have h := congrArg ((-si) • ·) hW
  rw [smul_smul, smul_smul, hs, show -si * -(si * sj) = sj by
    rw [neg_mul_neg, ← mul_assoc, hsi, one_mul], show -si * -(t ^ (n + 2)) = t ^ (n + 2) * si by
    rw [neg_mul_neg, mul_comm], ← smul_smul] at h
  exact h

private theorem projectiveOverlapPivot_inv_pow (i j : ULift.{u} (Fin (n + 1 + 1)))
    {V : (P).Opens} (h : V ≤ U i.down ⊓ U j.down) :
    rO h ((negativeTwistingCocycle R (n + 1) (n + 2)).u i j) =
      (↑(projectiveOverlapPivot R i.down j.down
        (h.trans inf_le_left) (h.trans inf_le_right))⁻¹ : Γ(P, V)) ^ (n + 2) := by
    change rO h (rO _ (rO _ (coordinateRatioSection R (n + 1) j.down i.down)) ^ (n + 2)) = _
    rw [map_pow, rO_rO, rO_rO]
    rfl

set_option maxHeartbeats 1200000 in
/-- On every overlap of standard charts, the oriented volume forms
transform by the same coefficient as the actual `O(-n-2)` frames. -/
theorem projectiveOrientedRatioWedge_transition (i j : ULift.{u} (Fin (n + 1 + 1)))
    {V : (P).Opens} (h : V ≤ U i.down ⊓ U j.down)
    {S M : Type*} [CommRing S] [Algebra S Γ(P, V)]
    [AddCommGroup M] [Module Γ(P, V) M] [Module S M] (D : Derivation S Γ(P, V) M) :
    projectiveOrientedRatioWedge R j.down (h.trans inf_le_right) D =
      rO h ((negativeTwistingCocycle R (n + 1) (n + 2)).u i j) •
        projectiveOrientedRatioWedge R i.down (h.trans inf_le_left) D := by
  by_cases hij : i = j
  · subst j
    rw [(negativeTwistingCocycle R (n + 1) (n + 2)).refl, map_one, one_smul]
  have hne : i.down ≠ j.down := fun hh => hij (ULift.ext hh)
  let hi := h.trans inf_le_left
  let hj := h.trans inf_le_right
  let a := projectiveChartFrame i.down
  let b := projectiveChartFrame j.down
  let p := a.symm ⟨j.down, hne.symm⟩
  have hp : (a p).val = j.down := congrArg Subtype.val (a.apply_symm_apply _)
  let vi (k : Fin (n + 1)) :=
    D (rO hi (coordinateRatioSection R (n + 1) i.down (a k).val))
  let vj (k : Fin (n + 1)) :=
    D (rO hj (coordinateRatioSection R (n + 1) j.down (b k).val))
  let σ := projectiveChartTransitionPerm i.down j.down
  let t : Γ(P, V) := ↑(projectiveOverlapPivot R i.down j.down hi hj)⁻¹
  have he : Function.Injective (fun k => (a k).val) := Subtype.val_injective.comp a.injective
  have hW := projectiveOverlapRatioWedge R i.down j.down hi hj
    (fun k => (a k).val) he (fun k => (a k).property) p hp D
  have hv : (fun k => D (rO hj (coordinateRatioSection R (n + 1) j.down
      (Equiv.swap i.down j.down (a k).val)))) = vj ∘ σ := by
    funext k
    have hk : Equiv.swap i.down j.down (a k).val = (b (σ k)).val := by
      have hframe := congrArg Subtype.val (projectiveChartFrame_transition i.down j.down k)
      exact hframe.symm
    change _ = D (rO hj (coordinateRatioSection R (n + 1) j.down (b (σ k)).val))
    rw [hk]
  rw [hv] at hW
  rw [projectiveOverlapPivot_inv_pow]
  exact apply_projectiveFrameOrientation hne vi vj t hW

end QtSelection.Geometry.Canonical.ProjectiveSpace
