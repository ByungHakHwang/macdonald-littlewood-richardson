import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.AlternantBlowupChart

/-!
# Scalar extension in the localization at a Ferrers alternant

The determinant polynomial is independent of the coefficient ring. This
identifies the localized ordered-coordinate algebras after scalar extension
and tracks the alternant ratios that serve as chart generators.
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (k K : Type u) [Field k] [Field K] {n : ℕ}
variable (w : OrderedLabel.{u} n → ℕ × ℕ)

local notation "B" => OrderedCoordinateRing k n
local notation "B'" => OrderedCoordinateRing K n

/-- Applying a coefficient map carries every ordered polynomial alternant to
the same alternant over the target ring. -/
theorem orderedPolynomialAlternant_map (f : k →+* K) :
    MvPolynomial.map f (orderedPolynomialAlternant k w) = orderedPolynomialAlternant K w := by
  unfold orderedPolynomialAlternant
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  change MvPolynomial.map f (X (i, false) ^ (w j).1 * X (i, true) ^ (w j).2) = _
  rw [map_mul, map_pow, map_pow, map_X, map_X]
  rfl

variable [Algebra k K]

local notation "δ" => orderedPolynomialAlternant k w
local notation "δ'" => orderedPolynomialAlternant K w
local notation "Q" => Localization.Away δ
local notation "Q'" => Localization.Away δ'
local notation "Tloc" => Localization.Away ((1 : K) ⊗ₜ[k] δ)
private abbrev orderedPolynomialsBaseChange (n : ℕ) :
    K ⊗[k] OrderedCoordinateRing k n ≃ₐ[K] OrderedCoordinateRing K n :=
  MvPolynomial.algebraTensorAlgEquiv k K

local notation "β" => orderedPolynomialsBaseChange k K n

private theorem powers_tensor_map : (Submonoid.powers ((1 : K) ⊗ₜ[k] δ)).map
    β = Submonoid.powers δ' := by
  rw [Submonoid.map_powers]
  congr 1
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, orderedPolynomialAlternant_map]

/-- Localized ordered coordinate algebras commute with coefficient extension
at every ordered alternant. -/
def orderedAlternantLocalizationBaseChange : K ⊗[k] Q ≃ₐ[K] Q' :=
  (IsLocalization.Away.tensorProductEquivTMulRight k K δ Q).trans
    (IsLocalization.algEquivOfAlgEquiv Tloc Q' β (powers_tensor_map k K w))

/-- Under the coefficient extension, an unlocalized polynomial maps by
coefficient substitution and multiplication by the extended scalar. -/
theorem orderedAlternantLocalizationBaseChange_tmul (a : K) (p : B) :
    orderedAlternantLocalizationBaseChange k K w (a ⊗ₜ[k] algebraMap B Q p) =
      a • algebraMap B' Q' (MvPolynomial.map (algebraMap k K) p) := by
  rw [orderedAlternantLocalizationBaseChange, AlgEquiv.trans_apply,
    IsLocalization.Away.tensorProductEquivTMulRight_tmul, IsLocalization.algEquivOfAlgEquiv_eq,
    MvPolynomial.algebraTensorAlgEquiv_tmul]
  exact map_smul (IsScalarTower.toAlgHom K B' Q') _ _

variable (D : FerrersIndex.{u} n)

private theorem orderedAlternantFraction_mul_algebraMap (p : B) :
    orderedAlternantFraction k D p *
        algebraMap B (Localization.Away (orderedPolynomialAlternant k (ferrersWords D)))
          (orderedPolynomialAlternant k (ferrersWords D)) =
      algebraMap B (Localization.Away (orderedPolynomialAlternant k (ferrersWords D))) p := by
  let δD := orderedPolynomialAlternant k (ferrersWords D)
  let QD := Localization.Away δD
  let d : Submonoid.powers δD := ⟨δD, 1, pow_one δD⟩
  change (algebraMap B QD p * IsLocalization.mk' QD 1 d) * algebraMap B QD (d : B) =
    algebraMap B QD p
  rw [mul_assoc, IsLocalization.mk'_spec QD 1 d, map_one, mul_one]

/-- Coefficient extension preserves the individual alternant ratios. -/
theorem orderedAlternantLocalizationBaseChange_tmul_fraction (a : K) (p : B) :
    orderedAlternantLocalizationBaseChange k K (ferrersWords D) (a ⊗ₜ[k] orderedAlternantFraction k D p) =
      a • orderedAlternantFraction K D (MvPolynomial.map (algebraMap k K) p) := by
  let δ₀ := orderedPolynomialAlternant k (ferrersWords D)
  let δ₁ := orderedPolynomialAlternant K (ferrersWords D)
  let φ := orderedAlternantLocalizationBaseChange k K (ferrersWords D)
  let z := algebraMap B' (Localization.Away δ₁) δ₁
  let s : Submonoid.powers δ₁ := ⟨δ₁, 1, pow_one δ₁⟩
  apply (IsUnit.mul_left_inj (IsLocalization.map_units (Localization.Away δ₁) s)).mp
  change φ (a ⊗ₜ[k] orderedAlternantFraction k D p) * z =
    (a • orderedAlternantFraction K D (MvPolynomial.map (algebraMap k K) p)) * z
  have hz : φ ((1 : K) ⊗ₜ[k] algebraMap B (Localization.Away δ₀) δ₀) = z := by
    rw [show φ = orderedAlternantLocalizationBaseChange k K (ferrersWords D) from rfl,
      orderedAlternantLocalizationBaseChange_tmul, one_smul, orderedPolynomialAlternant_map]
  have hs : φ (a ⊗ₜ[k] algebraMap B (Localization.Away δ₀) p) =
      a • algebraMap B' (Localization.Away δ₁) (MvPolynomial.map (algebraMap k K) p) :=
    orderedAlternantLocalizationBaseChange_tmul k K (ferrersWords D) a p
  calc
    _ = φ ((a ⊗ₜ[k] orderedAlternantFraction k D p) *
        ((1 : K) ⊗ₜ[k] algebraMap B (Localization.Away δ₀) δ₀)) := by rw [map_mul, hz]
    _ = φ (a ⊗ₜ[k] algebraMap B (Localization.Away δ₀) p) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, orderedAlternantFraction_mul_algebraMap]
    _ = _ := by rw [hs, smul_mul_assoc, orderedAlternantFraction_mul_algebraMap]

end QtSelection.Geometry.MonomialChart.Atlas
