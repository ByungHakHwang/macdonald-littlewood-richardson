import QtSelection.Geometry.MonomialTangent.TraceBridge.ChartLift
import Mathlib.RingTheory.Smooth.Basic

/-!
# Infinitesimal criterion for a monomial chart

To prove formal smoothness of the chart ring, it suffices to lift commuting
multiplication matrices across every square-zero quotient.
-/

namespace QtSelection.Geometry.MonomialChart.Representable

universe u v

variable {S : Type u} [CommRing S]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- Commuting matrix lifts across square-zero quotients prove formal
smoothness of the monomial chart ring. -/
theorem formallySmooth_coordinateRing_of_commuting_lifts (exponents : ι → ℕ × ℕ)
    (hLift : ∀ ⦃R : Type (max u v)⦄ [CommRing R] [Algebra S R] (I : Ideal R),
      I ^ 2 = ⊥ → ∀ g : CoordinateRing S exponents →ₐ[S] R ⧸ I,
        ∃ X Y : Matrix ι ι R,
          X.map (Ideal.Quotient.mkₐ S I) = (pointOfHom g).x ∧
          Y.map (Ideal.Quotient.mkₐ S I) = (pointOfHom g).y ∧ Commute X Y) :
    Algebra.FormallySmooth S (CoordinateRing S exponents) := by
  apply Algebra.FormallySmooth.of_comp_surjective
  intro R _ _ I hI g
  obtain ⟨X, Y, hX, hY, hXY⟩ := hLift I hI g
  refine exists_algHom_lift_of_commuting_lifts (Ideal.Quotient.mkₐ S I)
    Ideal.Quotient.mk_surjective ?_ g X Y hX hY hXY
  intro a b ha hb
  change Ideal.Quotient.mk I a = 0 at ha
  change Ideal.Quotient.mk I b = 0 at hb
  have hab : a * b ∈ I ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp ha)
      (Ideal.Quotient.eq_zero_iff_mem.mp hb)
  rwa [hI, Ideal.mem_bot] at hab

end QtSelection.Geometry.MonomialChart.Representable
