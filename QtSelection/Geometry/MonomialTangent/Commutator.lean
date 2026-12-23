import QtSelection.Geometry.MonomialTangent.Grading

/-!
# Horizontal multiplication and homogeneous monomial tangent maps

An image of a source monomial in a single bidegree has one possible
standard target. Applying the polynomial vector field to this image
computes the commutator on the homogeneous tangent map.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialTangent

open MvPolynomial

variable (k : Type*) [CommRing k] [IsDomain k] (μ : YoungDiagram)

local notation "A" => MvPolynomial (Fin 2) k
local notation "I" => diagramIdeal k μ
local notation "Q" => A ⧸ I
local notation "H" => I →ₗ[A] Q

/-- A homogeneous map sends a source monomial to zero or to a scalar multiple
of the monomial at the shifted degree. -/
theorem homogeneous_monomial_image (u v : ℤ) (φ : H) (hφ : φ ∈ homogeneousSector k μ u v)
    (e : Exponent) (he : monomial e (1 : k) ∈ I) :
    φ ⟨monomial e 1, he⟩ = 0 ∨ ∃ (f : Exponent) (b : k),
      φ ⟨monomial e 1, he⟩ = Ideal.Quotient.mk I (monomial f b) ∧
      (f 0 : ℤ) = (e 0 : ℤ) + u ∧ (f 1 : ℤ) = (e 1 : ℤ) + v := by
  classical
  let image := φ ⟨monomial e 1, he⟩
  let shifted (c : StandardCell μ) : Prop :=
    (c.val.2 : ℤ) = (e 0 : ℤ) + u ∧ (c.val.1 : ℤ) = (e 1 : ℤ) + v
  have hzero (c : StandardCell μ) (hc : ¬ shifted c) :
      quotientCoefficients k μ image c = 0 :=
    (homogeneousSector_iff_monomials k μ u v φ).mp hφ e he c hc
  by_cases h : ∃ c, shifted c
  · obtain ⟨c, hc⟩ := h
    refine Or.inr ⟨cellExponent c.val, quotientCoefficients k μ image c, ?_, ?_, ?_⟩
    · apply (quotientCoefficients k μ).injective
      funext d
      rw [quotientCoefficients_monomial]
      by_cases hd : d = c
      · subst d
        simp [image]
      · have hexp : cellExponent c.val ≠ cellExponent d.val := by
          intro hcd
          exact hd (Subtype.ext ((cellExponent_injective hcd).symm))
        rw [ite_eq_right hexp]
        apply hzero d
        intro hdc
        apply hd
        exact Subtype.ext (Prod.ext (Int.ofNat.inj (hdc.2.trans hc.2.symm))
          (Int.ofNat.inj (hdc.1.trans hc.1.symm)))
    · simpa only [cellExponent_zero] using hc.1
    · simpa only [cellExponent_one] using hc.2
  · apply Or.inl
    apply (quotientCoefficients k μ).injective
    funext c
    rw [map_zero, Pi.zero_apply]
    exact hzero c (fun sc => h ⟨c, sc⟩)

omit [IsDomain k] in
theorem stripVectorField_stable_diagramIdeal (i : ℕ) :
    ∀ ⦃p : A⦄, p ∈ I → stripVectorField i p ∈ I :=
  fun p hp => stripVectorField_stable_monomialIdeal i {e : Exponent | (e 1, e 0) ∉ μ} p hp

/-- On a homogeneous tangent map the strip commutator is multiplication by
`(u - (i+1)*v) * x^i`. -/
theorem stripVectorField_commutator_homogeneous (i : ℕ) (u v : ℤ) (φ : H)
    (hφ : φ ∈ homogeneousSector k μ u v) :
    derivationCommutator (stripVectorField i) I (stripVectorField_stable_diagramIdeal k μ i) φ =
      (C ((u : k) - (↑(i + 1 : ℕ) : k) * (v : k)) * X (0 : Fin 2) ^ i) • φ := by
  apply stripVectorField_commutator_eq_smul
  intro e he
  exact homogeneous_monomial_image k μ u v φ hφ e (monomial_mem_planeMonomialIdeal he)

end QtSelection.Geometry.MonomialTangent
