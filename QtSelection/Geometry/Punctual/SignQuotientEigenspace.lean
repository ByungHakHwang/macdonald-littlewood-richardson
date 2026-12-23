import QtSelection.Geometry.Punctual.SignMatchingSection

/-!
# The sign line in a quotient with a signed averaging projector
-/

noncomputable section

namespace QtSelection.Geometry.SignIdeal

variable {R A M G : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The simultaneous eigenspace for a family of linear maps and given eigenvalues. -/
def commonCharacterEigenspace [AddCommGroup M] [Module R M]
    (ρ : G → M →ₗ[R] M) (w : G → R) : Submodule R M :=
  ⨅ g, LinearMap.ker (ρ g - w g • LinearMap.id)

@[simp]
theorem mem_commonCharacterEigenspace [AddCommGroup M] [Module R M]
    (ρ : G → M →ₗ[R] M) (w : G → R) (y : M) :
    y ∈ commonCharacterEigenspace ρ w ↔ ∀ g, ρ g y = w g • y := by
  simp only [commonCharacterEigenspace, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

/-- The framed line as a linear map to the native ideal quotient. -/
def nativeQuotientLine (p : A →ₗ[R] R) (I : Ideal A) (ℓ : A)
    (hStable : ∀ a ∈ I, p a • ℓ ∈ I) : (R ⧸ projectedIdeal p I) →ₗ[R] (A ⧸ I) := by
  let q := Ideal.Quotient.mkₐ R I
  let f := q.toLinearMap.comp (LinearMap.toSpanSingleton R A ℓ)
  refine (projectedIdeal p I : Submodule R R).liftQ f ?_
  apply Ideal.span_le.mpr
  rintro _ ⟨a, ha, rfl⟩
  change Ideal.Quotient.mk I (p a • ℓ) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hStable a ha)

@[simp]
theorem nativeQuotientLine_apply_mk (p : A →ₗ[R] R) (I : Ideal A) (ℓ : A)
    (hStable : ∀ a ∈ I, p a • ℓ ∈ I) (r : R) :
    nativeQuotientLine p I ℓ hStable (Ideal.Quotient.mk (projectedIdeal p I) r) =
      r • Ideal.Quotient.mk I ℓ := by
  change Ideal.Quotient.mkₐ R I (r • ℓ) = r • Ideal.Quotient.mkₐ R I ℓ
  exact map_smul (Ideal.Quotient.mkₐ R I) r ℓ

theorem nativeQuotientLine_injective (p : A →ₗ[R] R) (I : Ideal A) {ℓ : A}
    (hℓ : p ℓ = 1) (hStable : ∀ a ∈ I, p a • ℓ ∈ I) :
    Function.Injective (nativeQuotientLine p I ℓ hStable) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [nativeQuotientLine_apply_mk] at hx
  have hq : Ideal.Quotient.mkₐ R I (r • ℓ) = 0 := by
    rw [map_smul]
    exact hx
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact (mem_projectedIdeal_iff_smul_mem p I (ℓ := ℓ) hℓ hStable r).mpr
    (Ideal.Quotient.eq_zero_iff_mem.mp hq)

variable [Fintype G]

/-- The image of the normalized quotient line is exactly the character eigenspace
of the induced action on the native quotient ring. -/
theorem range_nativeQuotientLine_eq_commonCharacterEigenspace
    (p : A →ₗ[R] R) (I : Ideal A) {ℓ : A} (hStable : ∀ a ∈ I, p a • ℓ ∈ I)
    (ρ : G → A →ₗ[R] A) (ρq : G → (A ⧸ I) →ₗ[R] (A ⧸ I)) (w : G → R) (c : R)
    (hCompat : ∀ g a, ρq g (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (ρ g a))
    (hLine : ∀ g, ρ g ℓ = w g • ℓ) (hSquare : ∀ g, w g * w g = 1)
    (hNorm : c * (Fintype.card G : R) = 1)
    (hOrbit : ∀ a, p a • ℓ = c • ∑ g, w g • ρ g a) :
    LinearMap.range (nativeQuotientLine p I ℓ hStable) = commonCharacterEigenspace ρq w := by
  ext y
  rw [LinearMap.mem_range, mem_commonCharacterEigenspace]
  constructor
  · rintro ⟨z, rfl⟩ g
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [nativeQuotientLine_apply_mk, map_smul, hCompat, hLine]
    change r • Ideal.Quotient.mkₐ R I (w g • ℓ) = w g • r • Ideal.Quotient.mkₐ R I ℓ
    rw [map_smul, smul_comm r]
  · intro hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Ideal.Quotient.mk (projectedIdeal p I) (p a), ?_⟩
    rw [nativeQuotientLine_apply_mk]
    have he := congrArg (Ideal.Quotient.mkₐ R I) (hOrbit a)
    simp only [map_smul, map_sum, Ideal.Quotient.mkₐ_eq_mk] at he
    simp_rw [← hCompat, hy, smul_smul, hSquare, one_smul] at he
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul, hNorm, one_smul] at he
    exact he

/-- A normalized signed average identifies the quotient coefficient line with
the actual character eigenspace in the native quotient. -/
def quotientCharacterEquiv
    (p : A →ₗ[R] R) (I : Ideal A) {ℓ : A} (hℓ : p ℓ = 1) (hStable : ∀ a ∈ I, p a • ℓ ∈ I)
    (ρ : G → A →ₗ[R] A) (ρq : G → (A ⧸ I) →ₗ[R] (A ⧸ I)) (w : G → R) (c : R)
    (hCompat : ∀ g a, ρq g (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (ρ g a))
    (hLine : ∀ g, ρ g ℓ = w g • ℓ) (hSquare : ∀ g, w g * w g = 1)
    (hNorm : c * (Fintype.card G : R) = 1)
    (hOrbit : ∀ a, p a • ℓ = c • ∑ g, w g • ρ g a) :
    (R ⧸ projectedIdeal p I) ≃ₗ[R] commonCharacterEigenspace ρq w :=
  (LinearEquiv.ofInjective (nativeQuotientLine p I ℓ hStable)
    (nativeQuotientLine_injective p I hℓ hStable)).trans
  (LinearEquiv.ofEq _ _ (range_nativeQuotientLine_eq_commonCharacterEigenspace
    p I hStable ρ ρq w c hCompat hLine hSquare hNorm hOrbit))

end QtSelection.Geometry.SignIdeal
