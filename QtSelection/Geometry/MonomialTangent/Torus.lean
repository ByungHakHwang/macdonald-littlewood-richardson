import QtSelection.Geometry.MonomialTangent.Commutator

/-!
# Rescaling and tangent characters

Rescaling the two variables acts on a diagram ideal and its quotient.
The character of a homogeneous tangent map is the ratio of the output
and input monomial characters.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialTangent

open MvPolynomial

variable (k : Type*) [CommRing k] (μ : YoungDiagram)

local notation "A" => MvPolynomial (Fin 2) k
local notation "I" => diagramIdeal k μ
local notation "Q" => A ⧸ I

/-- The unit multiplying a monomial under a two-variable rescaling. -/
def monomialCharacter (u v : kˣ) (e : Exponent) : kˣ :=
  u ^ e 0 * v ^ e 1

/-- Evaluation at the rescaled horizontal and vertical coordinates. -/
def scalePlane (u v : kˣ) : A →ₐ[k] A :=
  aeval fun i => C (if i = 0 then (u : k) else (v : k)) * X i

private theorem monomial_eq_two_powers (e : Exponent) (b : k) :
    monomial e b = C b * ((X (0 : Fin 2) : A) ^ e 0 * X 1 ^ e 1) := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  change monomial e b = C b * monomial (cellExponent (e 1, e 0)) 1
  rw [cellExponent_roundTrip, C_mul_monomial, mul_one]

theorem scalePlane_monomial (u v : kˣ) (e : Exponent) (b : k) :
    scalePlane k u v (monomial e b) =
      monomial e ((monomialCharacter k u v e : k) * b) := by
  rw [monomial_eq_two_powers k e b, monomial_eq_two_powers k e (_ * b)]
  simp [scalePlane, mul_pow, monomialCharacter, map_mul, map_pow]
  ring

theorem scalePlane_mem_diagramIdeal (u v : kˣ) {p : A} (hp : p ∈ I) :
    scalePlane k u v p ∈ I := by
  suffices h : I ≤ Ideal.comap (scalePlane k u v).toRingHom I from h hp
  apply Ideal.span_le.mpr
  rintro _ ⟨e, he, rfl⟩
  change scalePlane k u v (monomial e 1) ∈ I
  rw [scalePlane_monomial, mul_one, ← mul_one (monomialCharacter k u v e : k),
    ← C_mul_monomial]
  exact (diagramIdeal k μ).mul_mem_left _ (monomial_mem_planeMonomialIdeal he)

/-- Rescaling on the quotient by the monomial diagram ideal. -/
def scaleQuotient (u v : kˣ) : Q →ₐ[k] Q :=
  Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ k I).comp (scalePlane k u v))
    fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (scalePlane_mem_diagramIdeal k μ u v h)

@[simp] theorem scaleQuotient_mk (u v : kˣ) (p : A) :
    scaleQuotient k μ u v (Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk I (scalePlane k u v p) :=
  rfl

private theorem monomialCharacter_shift (u v : kˣ) (e f : Exponent) (a b : ℤ)
    (h₀ : (f 0 : ℤ) = (e 0 : ℤ) + a) (h₁ : (f 1 : ℤ) = (e 1 : ℤ) + b) :
    monomialCharacter k u v f = (u ^ a * v ^ b) * monomialCharacter k u v e := by
  simp only [monomialCharacter, ← zpow_natCast, h₀, h₁, zpow_add]
  ac_rfl

private theorem scalar_smul_monomial_class (e : Exponent) (a b : k) :
    a • Ideal.Quotient.mk I (monomial e b) = Ideal.Quotient.mk I (monomial e (a * b)) := by
  change a • Ideal.Quotient.mkₐ k I (monomial e b) =
    Ideal.Quotient.mkₐ k I (monomial e (a • b))
  rw [map_smul, map_smul]

/-- For a homogeneous map of degree (a,b), rescaling the output equals
rescaling the input and multiplying by the character u^a * v^b. -/
theorem homogeneous_rescaling_character [IsDomain k] (u v : kˣ) (a b : ℤ)
    (φ : I →ₗ[A] Q) (hφ : φ ∈ homogeneousSector k μ a b)
    (e : Exponent) (he : monomial e (1 : k) ∈ I) :
    scaleQuotient k μ u v (φ ⟨monomial e 1, he⟩) =
      (↑(u ^ a * v ^ b) : k) •
        φ ⟨scalePlane k u v (monomial e 1), scalePlane_mem_diagramIdeal k μ u v he⟩ := by
  let source : I := ⟨monomial e 1, he⟩
  have hscaled :
      (⟨scalePlane k u v (monomial e 1), scalePlane_mem_diagramIdeal k μ u v he⟩ : I) =
        (C (monomialCharacter k u v e : k) : A) • source := by
    apply Subtype.ext
    change scalePlane k u v (monomial e 1) = C (monomialCharacter k u v e : k) * monomial e 1
    rw [scalePlane_monomial, C_mul_monomial]
  rw [hscaled, map_smul, ← MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_smul]
  rcases homogeneous_monomial_image k μ a b φ hφ e he with hz | ⟨f, c, hf, hfa, hfb⟩
  · change φ source = 0 at hz
    simp [source, hz]
  · change φ source = Ideal.Quotient.mk I (monomial f c) at hf
    change scaleQuotient k μ u v (φ source) = _
    rw [hf, scaleQuotient_mk, scalePlane_monomial, smul_smul, scalar_smul_monomial_class,
      monomialCharacter_shift k u v e f a b hfa hfb, Units.val_mul]

/-- Rescaling on the diagram ideal as a coefficient-linear map. -/
def scaleIdeal (u v : kˣ) : I →ₗ[k] I where
  toFun p := ⟨scalePlane k u v p, scalePlane_mem_diagramIdeal k μ u v p.prop⟩
  map_add' p q := Subtype.ext (map_add (scalePlane k u v) p.val q.val)
  map_smul' r p := Subtype.ext ((scalePlane k u v).toLinearMap.map_smul r p.val)

theorem scaleIdeal_smul (u v : kˣ) (r : A) (p : I) :
    scaleIdeal k μ u v (r • p) = scalePlane k u v r • scaleIdeal k μ u v p :=
  Subtype.ext (map_mul (scalePlane k u v) r p.val)

theorem scaleQuotient_smul (u v : kˣ) (r : A) (p : Q) :
    scaleQuotient k μ u v (r • p) = scalePlane k u v r • scaleQuotient k μ u v p := by
  change scaleQuotient k μ u v (Ideal.Quotient.mk I r * p) =
    Ideal.Quotient.mk I (scalePlane k u v r) * scaleQuotient k μ u v p
  rw [map_mul, scaleQuotient_mk]

/-- The character identity holds at every element of the ideal. -/
theorem homogeneous_rescaling_character_all [IsDomain k] (u v : kˣ) (a b : ℤ)
    (φ : I →ₗ[A] Q) (hφ : φ ∈ homogeneousSector k μ a b) (p : I) :
    scaleQuotient k μ u v (φ p) =
      (↑(u ^ a * v ^ b) : k) • φ (scaleIdeal k μ u v p) := by
  have hrow (i : GeneratorRow μ) :
      scaleQuotient k μ u v (φ (rowGenerator k μ i)) =
        (↑(u ^ a * v ^ b) : k) • φ (scaleIdeal k μ u v (rowGenerator k μ i)) := by
    let e := cellExponent (i, diagramRowLengths μ i)
    have he : monomial e (1 : k) ∈ I := by
      rw [← rowPolynomial_eq_monomial]
      exact rowPolynomial_mem k μ i
    have hi : (⟨monomial e 1, he⟩ : I) = rowGenerator k μ i :=
      Subtype.ext (rowPolynomial_eq_monomial k (diagramRowLengths μ) i).symm
    rw [← hi]
    exact homogeneous_rescaling_character k μ u v a b φ hφ e he
  obtain ⟨f, rfl⟩ := idealRowCombination_surjective k μ p
  simp only [idealRowCombination, Fintype.linearCombination_apply, map_sum, map_smul,
    scaleQuotient_smul, scaleIdeal_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hrow]
  exact smul_comm (scalePlane k u v (f i)) (↑(u ^ a * v ^ b) : k) _

private theorem scalePlane_comp (u v u' v' : kˣ) :
    (scalePlane k u v).comp (scalePlane k u' v') = scalePlane k (u' * u) (v' * v) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, scalePlane, aeval_X, map_mul, aeval_C,
    MvPolynomial.algebraMap_eq]
  by_cases hi : i = 0
  · simp only [ite_eq_left hi]
    rw [← mul_assoc, ← map_mul, ← Units.val_mul]
  · simp only [ite_eq_right hi]
    rw [← mul_assoc, ← map_mul, ← Units.val_mul]

private theorem scalePlane_one : scalePlane k 1 1 = AlgHom.id k A := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [scalePlane]

private theorem scalePlane_inverse_apply (u v : kˣ) (p : A) :
    scalePlane k u v (scalePlane k u⁻¹ v⁻¹ p) = p := by
  change ((scalePlane k u v).comp (scalePlane k u⁻¹ v⁻¹)) p = p
  rw [scalePlane_comp, inv_mul_cancel, inv_mul_cancel, scalePlane_one]
  rfl

@[simp] theorem scaleIdeal_inverse_apply (u v : kˣ) (p : I) :
    scaleIdeal k μ u v (scaleIdeal k μ u⁻¹ v⁻¹ p) = p :=
  Subtype.ext (scalePlane_inverse_apply k u v p.val)

/-- The action on the tangent Hom space by conjugation with the variable rescaling. -/
def scaleTangent (u v : kˣ) (φ : I →ₗ[A] Q) : I →ₗ[A] Q where
  toFun p := scaleQuotient k μ u v (φ (scaleIdeal k μ u⁻¹ v⁻¹ p))
  map_add' p r := by simp
  map_smul' s p := by
    rw [scaleIdeal_smul, map_smul, scaleQuotient_smul, scalePlane_inverse_apply,
      RingHom.id_apply]

/-- Rescaling a tangent map of bidegree (a,b) multiplies it by u^a * v^b. -/
theorem scaleTangent_of_homogeneous [IsDomain k] (u v : kˣ) (a b : ℤ)
    (φ : I →ₗ[A] Q) (hφ : φ ∈ homogeneousSector k μ a b) :
    scaleTangent k μ u v φ = (↑(u ^ a * v ^ b) : k) • φ := by
  ext p
  change scaleQuotient k μ u v (φ (scaleIdeal k μ u⁻¹ v⁻¹ p)) =
    (↑(u ^ a * v ^ b) : k) • φ p
  rw [homogeneous_rescaling_character_all k μ u v a b φ hφ,
    scaleIdeal_inverse_apply]

end QtSelection.Geometry.MonomialTangent
