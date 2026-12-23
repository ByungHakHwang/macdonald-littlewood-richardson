import QtSelection.Geometry.Polygraph.HomogeneousComponents

/-!
# Graded evaluation of multivariate polynomials
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable {R S σ τ W : Type*} [CommRing R] [CommRing S] [AddCommMonoid W] [DecidableEq W]

/-- A polynomial evaluation that is homogeneous on variables and assigns degree zero to
constants commutes with projection to weighted components. -/
theorem weightedHomogeneousComponent_ringHom
    (w : σ → W) (v : τ → W) (f : MvPolynomial σ R →+* MvPolynomial τ S)
    (hc : ∀ a, (f (C a)).IsWeightedHomogeneous v 0)
    (hX : ∀ i, (f (X i)).IsWeightedHomogeneous v (w i))
    (d : W) (p : MvPolynomial σ R) :
    weightedHomogeneousComponent v d (f p) = f (weightedHomogeneousComponent w d p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    have h : (f (monomial e a)).IsWeightedHomogeneous v (Finsupp.weight w e) := by
      rw [monomial_eq, map_mul, Finsupp.prod, map_prod, ← zero_add (Finsupp.weight w e)]
      apply (hc a).mul
      rw [Finsupp.weight_apply, Finsupp.sum]
      refine IsWeightedHomogeneous.prod e.support (fun i ↦ f (X i ^ e i)) (fun i ↦ e i • w i) ?_
      intro i _
      rw [map_pow]
      exact (hX i).pow (e i)
    rw [weightedHomogeneousComponent_of_mem h,
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w e a rfl)]
    split_ifs
    · rfl
    · exact (map_zero f).symm
  | add p q hp hq => simp only [map_add, hp, hq]

end QtSelection.Geometry.Polygraph
