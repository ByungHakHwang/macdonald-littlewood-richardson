import QtSelection.Geometry.MonomialChart.Atlas.DomainStalk
import QtSelection.Geometry.MonomialChart.Atlas.PlaneIntegralCriterion

/-!
# Integrality of the plane Hilbert scheme
-/

open AlgebraicGeometry

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]

local instance : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective

/-- The plane Hilbert scheme in positive length is integral over any
algebraically closed field of characteristic zero. -/
instance ferrersScheme_isIntegral {n : ℕ} (hn : 0 < n) : IsIntegral (ferrersScheme K hn) :=
  ferrers_isIntegral_of_monomial_stalks hn fun _ _ _ _ ↦
    isDomain_ferrersScheme_stalk K hn _

/-- The actual plane Hilbert scheme is integral in every length. -/
instance hilbertScheme_isIntegral (n : ℕ) : IsIntegral (hilbertScheme K n) := by
  cases n with
  | zero =>
    change IsIntegral (Spec (CommRingCat.of K))
    infer_instance
  | succ n => exact ferrersScheme_isIntegral K (Nat.succ_pos n)

end QtSelection.Geometry.MonomialChart.Atlas
