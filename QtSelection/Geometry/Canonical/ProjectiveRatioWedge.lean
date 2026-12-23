import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveWedgeTransition
import QtSelection.Upstream.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafCocycle

/-!
# Transition of projective coordinate-ratio differentials

Over every open contained in two standard charts, the actual restricted
coordinate ratios obey the projective coordinate change. Their top wedges
therefore transform by the signed inverse pivot power.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace Scheme.Modules.GlueOfCocycle
open exteriorPower

namespace QtSelection.Geometry.Canonical.ProjectiveCech

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] {n : ℕ}

local notation "P" => projectiveSpace R (n + 1)
local notation "U" => standardOpen R (n + 1)

/-- The pivot coordinate is a unit on every common subopen of the two charts. -/
def projectiveOverlapPivot (i j : Fin (n + 1 + 1))
    {V : (P).Opens} (hi : V ≤ U i) (hj : V ≤ U j) : Γ(P, V)ˣ where
  val := rO hi (coordinateRatioSection R (n + 1) i j)
  inv := rO hj (coordinateRatioSection R (n + 1) j i)
  val_inv := by
    rw [coordinateRatioSection_mul R (n + 1) i j i hi hj,
      coordinateRatioSection_self, map_one]
  inv_val := by
    rw [coordinateRatioSection_mul R (n + 1) j i j hj hi,
      coordinateRatioSection_self, map_one]

/-- Changing projective denominator replaces the pivot by its inverse and
multiplies each other coordinate by that inverse. -/
theorem projectiveOverlapCoordinates (i j : Fin (n + 1 + 1))
    {V : (P).Opens} (hi : V ≤ U i) (hj : V ≤ U j)
    (e : Fin (n + 1) → Fin (n + 1 + 1)) (he : Function.Injective e)
    (hei : ∀ k, e k ≠ i) (p : Fin (n + 1)) (hep : e p = j) :
    (fun k => rO hj (coordinateRatioSection R (n + 1) j (Equiv.swap i j (e k)))) =
      projectiveChartCoordinates (fun k => rO hi (coordinateRatioSection R (n + 1) i (e k)))
        p (projectiveOverlapPivot R i j hi hj) := by
  funext k
  by_cases hk : k = p
  · subst k
    simp [projectiveChartCoordinates, hep, projectiveOverlapPivot]
  · have hkj : e k ≠ j := fun h => hk (he (h.trans hep.symm))
    rw [Equiv.swap_apply_of_ne_of_ne (hei k) hkj, projectiveChartCoordinates, ite_eq_right hk]
    let u := projectiveOverlapPivot R i j hi hj
    let a := rO hj (coordinateRatioSection R (n + 1) j (e k))
    let b := rO hi (coordinateRatioSection R (n + 1) i (e k))
    change a = b * (↑u⁻¹ : Γ(P, V))
    have hmul : (u : Γ(P, V)) * a = b :=
      coordinateRatioSection_mul R (n + 1) i j (e k) hi hj
    rw [← hmul, mul_comm (u : Γ(P, V)) a, mul_assoc, Units.mul_inv, mul_one]

/-- The exterior-form transition on an actual standard projective overlap,
with the pivot in the same position in the two coordinate lists. -/
theorem projectiveOverlapRatioWedge (i j : Fin (n + 1 + 1))
    {V : (P).Opens} (hi : V ≤ U i) (hj : V ≤ U j)
    (e : Fin (n + 1) → Fin (n + 1 + 1)) (he : Function.Injective e)
    (hei : ∀ k, e k ≠ i) (p : Fin (n + 1)) (hep : e p = j)
    {S M : Type*} [CommRing S] [Algebra S Γ(P, V)]
    [AddCommGroup M] [Module Γ(P, V) M] [Module S M]
    (D : Derivation S Γ(P, V) M) :
    ιMulti Γ(P, V) (n + 1)
      (fun k => D (rO hj (coordinateRatioSection R (n + 1) j (Equiv.swap i j (e k))))) =
      (-(↑(projectiveOverlapPivot R i j hi hj)⁻¹ : Γ(P, V)) ^ (n + 2)) •
        ιMulti Γ(P, V) (n + 1) (fun k => D (rO hi (coordinateRatioSection R (n + 1) i (e k)))) := by
  let z (k : Fin (n + 1)) := rO hi (coordinateRatioSection R (n + 1) i (e k))
  let u := projectiveOverlapPivot R i j hi hj
  have hu : (u : Γ(P, V)) = z p := by change _ = rO hi _; rw [hep]; rfl
  have h := projectiveOverlapCoordinates R i j hi hj e he hei p hep
  have hD := congrArg (fun a : Fin (n + 1) → Γ(P, V) => ιMulti Γ(P, V) (n + 1) (D ∘ a)) h
  exact hD.trans (projectiveChartCoordinates_wedge D z p u hu)

end QtSelection.Geometry.Canonical.ProjectiveCech
