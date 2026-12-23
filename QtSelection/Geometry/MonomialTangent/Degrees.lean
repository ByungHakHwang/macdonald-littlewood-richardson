import QtSelection.Geometry.MonomialTangent.Presentation

/-!
# Homogeneous sectors in the diagram Hom space

The degree of an ideal-to-quotient map is measured by the shift between the
monomial at a row generator and the monomials occurring in its image.
The two same-sign regions contain no nonzero homogeneous maps.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialTangent

open MvPolynomial

variable (k : Type*) [CommRing k] (μ : YoungDiagram)

local notation "A" => MvPolynomial (Fin 2) k
local notation "I" => diagramIdeal k μ
local notation "Q" => A ⧸ I
local notation "H" => I →ₗ[A] Q

/-- The target cell that would occur in an image of this bidegree. -/
def DegreeTarget (μ : YoungDiagram) (u v : ℤ) (i : GeneratorRow μ) (c : StandardCell μ) : Prop :=
  (c.val.2 : ℤ) = (μ.rowLen i : ℤ) + u ∧ (c.val.1 : ℤ) = (i.val : ℤ) + v

/-- Homogeneous ideal-to-quotient maps of bidegree `(u,v)`, specified on the row generators. -/
def homogeneousSector (u v : ℤ) : Submodule k H where
  carrier := {φ | ∀ i c, ¬ DegreeTarget μ u v i c →
    quotientCoefficients k μ (φ (rowGenerator k μ i)) c = 0}
  zero_mem' := by intro i c _; simp
  add_mem' := by
    intro φ ψ hφ hψ i c hc
    change quotientCoefficients k μ (φ (rowGenerator k μ i) + ψ (rowGenerator k μ i)) c = 0
    rw [map_add, Pi.add_apply, hφ i c hc, hψ i c hc, add_zero]
  smul_mem' := by
    intro s φ hφ i c hc
    change quotientCoefficients k μ (s • φ (rowGenerator k μ i)) c = 0
    rw [map_smul, Pi.smul_apply, hφ i c hc, smul_zero]

@[simp] theorem mem_homogeneousSector (u v : ℤ) (φ : H) :
    φ ∈ homogeneousSector k μ u v ↔
      ∀ i c, ¬ DegreeTarget μ u v i c →
        quotientCoefficients k μ (φ (rowGenerator k μ i)) c = 0 :=
  Iff.rfl

private theorem coefficient_smul_monomial_at_add (e : Exponent) (c d : StandardCell μ)
    (h : e + cellExponent c.1 = cellExponent d.1) (p : Q) :
    quotientCoefficients k μ ((monomial e (1 : k)) • p) d = quotientCoefficients k μ p c := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  change quotientCoefficients k μ
      (Ideal.Quotient.mk I (monomial e (1 : k) * p)) d = quotientCoefficients k μ _ c
  rw [quotientCoefficients_mk, quotientCoefficients_mk, ← h, coeff_monomial_mul, one_mul]

/-- Shifting by nonnegative amounts in both coordinates keeps every generator outside the
diagram. Thus every map in this region of degrees vanishes. -/
theorem homogeneousSector_eq_bot_of_nonneg [IsDomain k] {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    homogeneousSector k μ u v = ⊥ := by
  apply le_antisymm _ bot_le
  intro φ hφ
  rw [Submodule.mem_bot]
  apply hom_ext_rows k μ
  intro i
  apply (quotientCoefficients k μ).injective
  funext c
  simp only [LinearMap.zero_apply, map_zero, Pi.zero_apply]
  apply (mem_homogeneousSector k μ u v φ).mp hφ i c
  rintro ⟨hx, hy⟩
  have hr : (i : ℕ) ≤ c.val.1 := by omega
  have hc : μ.rowLen i ≤ c.val.2 := by omega
  exact (Nat.lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem hr hc c.2))

/-- If both shifts are negative, adjacent relations force all row values to vanish, starting
with row zero whose possible targets would have negative row index. -/
theorem homogeneousSector_eq_bot_of_neg [IsDomain k] {u v : ℤ} (hu : u < 0) (hv : v < 0) :
    homogeneousSector k μ u v = ⊥ := by
  apply le_antisymm _ bot_le
  intro φ hφ
  rw [Submodule.mem_bot]
  apply hom_ext_rows k μ
  intro i
  simp only [LinearMap.zero_apply]
  induction i using Fin.induction with
  | zero =>
      apply (quotientCoefficients k μ).injective
      funext c
      simp only [map_zero, Pi.zero_apply]
      apply (mem_homogeneousSector k μ u v φ).mp hφ 0 c
      rintro ⟨_, hy⟩
      simp only [Fin.val_zero, Nat.cast_zero, zero_add] at hy
      omega
  | succ i ih =>
      have hrel := rowValues_compatible k μ φ i
      dsimp only at hrel
      rw [ih, smul_zero] at hrel
      apply (quotientCoefficients k μ).injective
      funext c
      simp only [map_zero, Pi.zero_apply]
      by_cases hc : DegreeTarget μ u v i.succ c
      · obtain ⟨hx, hy⟩ := hc
        have hr : c.val.1 ≤ (i.castSucc : ℕ) := by
          simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at *
          omega
        let diff : ℕ := μ.rowLen i.castSucc - μ.rowLen i.succ
        have hmono := μ.rowLen_anti (i.castSucc : ℕ) (i.succ : ℕ) (Nat.le_succ i)
        have hrow := μ.rowLen_anti c.val.1 (i.castSucc : ℕ) hr
        have htarget : c.val.2 < μ.rowLen i.succ := by omega
        have hcancel : μ.rowLen i.succ + diff = μ.rowLen i.castSucc := Nat.add_sub_of_le hmono
        have hcol : c.val.2 + diff < μ.rowLen c.val.1 := by
          have hp := Nat.add_lt_add_right htarget diff
          rw [hcancel] at hp
          exact hp.trans_le hrow
        let d : StandardCell μ := ⟨(c.val.1, c.val.2 + diff), YoungDiagram.mem_iff_lt_rowLen.mpr hcol⟩
        have he : Finsupp.single (0 : Fin 2) diff + cellExponent c.val = cellExponent d.val := by
          ext e
          fin_cases e <;> simp [d, Finsupp.add_apply, Nat.add_comm]
        have hap := coefficient_smul_monomial_at_add k μ _ c d he (φ (rowGenerator k μ i.succ))
        rw [← X_pow_eq_monomial, ← hrel, map_zero, Pi.zero_apply] at hap
        exact hap.symm
      · exact (mem_homogeneousSector k μ u v φ).mp hφ i.succ c hc

end QtSelection.Geometry.MonomialTangent
