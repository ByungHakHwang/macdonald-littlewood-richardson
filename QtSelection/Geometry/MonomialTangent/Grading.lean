import QtSelection.Geometry.MonomialTangent.Degrees
import QtSelection.Geometry.MonomialTangent.Lower

/-!
# Grading of monomial tangent maps

Homogeneity on the row generators is equivalent to the prescribed
shift on every source monomial of the diagram ideal. The lower-sector
coordinate theorem computes the corresponding bidegree dimensions.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialTangent

open MvPolynomial

variable (k : Type*) [CommRing k] [IsDomain k] (μ : YoungDiagram)

local notation "A" => MvPolynomial (Fin 2) k
local notation "I" => diagramIdeal k μ
local notation "Q" => A ⧸ I
local notation "H" => I →ₗ[A] Q

theorem homogeneousSector_iff_monomials (u v : ℤ) (φ : H) :
    φ ∈ homogeneousSector k μ u v ↔
    ∀ (e : Exponent) (he : monomial e (1 : k) ∈ I) (c : StandardCell μ),
      ¬ ((c.val.2 : ℤ) = (e 0 : ℤ) + u ∧ (c.val.1 : ℤ) = (e 1 : ℤ) + v) →
        quotientCoefficients k μ (φ ⟨monomial e 1, he⟩) c = 0 := by
  constructor
  · intro hφ e he c hc
    have heOutside : (e 1, e 0) ∉ μ := by
      intro hin
      have hz := (mem_diagramIdeal_iff k μ _).mp he e hin
      simp at hz
    obtain ⟨r, hr⟩ := exists_rowExponent_le μ e heOutside
    let er : Exponent := cellExponent (r, diagramRowLengths μ r)
    let d : Exponent := e - er
    have heq : d + er = e := tsub_add_cancel_of_le hr
    have hfac :
        (⟨monomial e 1, he⟩ : I) = monomial d (1 : k) • rowGenerator k μ r := by
      apply Subtype.ext
      change monomial e 1 = monomial d 1 * rowPolynomial k (diagramRowLengths μ) r
      rw [rowPolynomial_eq_monomial, monomial_mul_monomial, one_mul]
      exact congrArg (fun f => monomial f (1 : k)) heq.symm
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (φ (rowGenerator k μ r))
    rw [hfac, map_smul, ← hp]
    change quotientCoefficients k μ (Ideal.Quotient.mk I (monomial d 1 * p)) c = 0
    rw [quotientCoefficients_mk, coeff_monomial_mul']
    by_cases hd : d ≤ cellExponent c.val
    · rw [ite_eq_left hd, one_mul]
      let e' := cellExponent c.val - d
      have he' : (e' 1, e' 0) ∈ μ := by
        apply μ.up_left_mem _ _ c.prop
        · exact (Nat.sub_le _ _).trans_eq (cellExponent_one c.val)
        · exact (Nat.sub_le _ _).trans_eq (cellExponent_zero c.val)
      let c' : StandardCell μ := ⟨(e' 1, e' 0), he'⟩
      have hce : cellExponent c'.val = e' := cellExponent_roundTrip e'
      have hshift : ¬ DegreeTarget μ u v r c' := by
        rintro ⟨hx, hy⟩
        apply hc
        have hesum : d + e' = cellExponent c.val := add_tsub_cancel_of_le hd
        constructor
        · have h1 := congrArg (fun f : Exponent => f 0) heq
          have h2 := congrArg (fun f : Exponent => f 0) hesum
          simp only [Finsupp.add_apply, er, cellExponent_zero, diagramRowLengths] at h1 h2
          change (e' 0 : ℤ) = _ at hx
          omega
        · have h1 := congrArg (fun f : Exponent => f 1) heq
          have h2 := congrArg (fun f : Exponent => f 1) hesum
          simp only [Finsupp.add_apply, er, cellExponent_one] at h1 h2
          change (e' 1 : ℤ) = _ at hy
          omega
      have hz := (mem_homogeneousSector k μ u v φ).mp hφ r c' hshift
      rw [← hp, quotientCoefficients_mk, hce] at hz
      exact hz
    · rw [ite_eq_right hd]
  · intro h
    apply (mem_homogeneousSector k μ u v φ).mpr
    intro i c hc
    let e := cellExponent (i, diagramRowLengths μ i)
    have he : monomial e (1 : k) ∈ I := by
      rw [← rowPolynomial_eq_monomial]
      exact rowPolynomial_mem k μ i
    have hrow : (⟨monomial e 1, he⟩ : I) = rowGenerator k μ i := by
      apply Subtype.ext
      exact (rowPolynomial_eq_monomial k (diagramRowLengths μ) i).symm
    rw [← hrow]
    apply h e he c
    simpa only [e, cellExponent_zero, cellExponent_one, diagramRowLengths, DegreeTarget] using hc

omit [IsDomain k] in
theorem lowerSector_eq_homogeneousSector (j l : ℕ) :
    lowerSector k μ j l = homogeneousSector k μ (-(j : ℤ)) (l : ℤ) := by
  have hs (i : GeneratorRow μ) (c : StandardCell μ) :
      ¬ DegreeTarget μ (-(j : ℤ)) (l : ℤ) i c ↔
          μ.rowLen i < j ∨ c.val ≠ lowerTarget μ j l i := by
    rcases c with ⟨⟨r, s⟩, hc⟩
    change ¬ ((s : ℤ) = (μ.rowLen i : ℤ) + -(j : ℤ) ∧
        (r : ℤ) = (i.val : ℤ) + (l : ℤ)) ↔
      μ.rowLen i < j ∨ (r, s) ≠ (i.val + l, μ.rowLen i - j)
    rw [ne_eq, Prod.mk.injEq]
    omega
  ext φ
  constructor
  · intro h
    apply (mem_homogeneousSector k μ _ _ φ).mpr
    intro i c hc
    exact h i c ((hs i c).mp hc)
  · intro h i c hc
    exact (mem_homogeneousSector k μ _ _ φ).mp h i c ((hs i c).mpr hc)

/-- The dimension in bidegree `(-j,l)` is the multiplicity of the hook `(j-1,l)`. -/
theorem finrank_homogeneousSector_lower (K : Type*) [Field K] (μ : YoungDiagram) (j l : ℕ)
    (hj : 0 < j) :
    Module.finrank K (homogeneousSector K μ (-(j : ℤ)) (l : ℤ)) =
      hookMultiplicity μ (j - 1) l := by
  rw [← lowerSector_eq_homogeneousSector]
  exact finrank_lowerSector K μ j l hj

end QtSelection.Geometry.MonomialTangent
