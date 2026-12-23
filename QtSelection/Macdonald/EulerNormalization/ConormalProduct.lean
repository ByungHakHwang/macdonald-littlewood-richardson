import QtSelection.Macdonald.EulerNormalization
import QtSelection.Macdonald.Duality.Swap

/-!
# Conormal binomial products

Regroup the conormal Euler character by hook shape and cancel the input and
output diagram factors. The resulting signed Laurent factor is eliminated by
regularity of the stable Macdonald coefficient.
-/

noncomputable section

namespace QtSelection.Macdonald

/-- Positive and negative conormal characters with multiplicities `m - d` and `d`. -/
def conormalEulerProduct (H : Finset Hook) (m d : Hook → ℕ) : QTField :=
  ∏ h ∈ H, hookUpper h ^ (m h - d h) *
    (1 - qParameter ^ (-(h.1 : ℤ)) * tParameter ^ (-((h.2 + 1 : ℕ) : ℤ))) ^ d h

private theorem conormal_negative_binomial (h : Hook) :
    1 - qParameter ^ (-(h.1 : ℤ)) * tParameter ^ (-((h.2 + 1 : ℕ) : ℤ)) =
      -((qParameter ^ (-(h.1 : ℤ)) * tParameter ^ (-((h.2 + 1 : ℕ) : ℤ))) *
        hookLower h) := by
  have hweight : qParameter ^ h.1 * tParameter ^ (h.2 + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ qParameter_ne_zero) (pow_ne_zero _ tParameter_ne_zero)
  simp only [hookLower_eq, zpow_neg, zpow_natCast, ← mul_inv, mul_sub, mul_one,
    inv_mul_cancel₀ hweight, neg_sub]

private theorem prod_negative_weight (H : Finset Hook) (a d : Hook → ℕ) (x : QTField) :
    (∏ h ∈ H, (x ^ (-(a h : ℤ))) ^ d h) = x ^ (-((∑ h ∈ H, a h * d h : ℕ) : ℤ)) := by
  simp only [zpow_neg, zpow_natCast, inv_pow, ← pow_mul,
    Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]

/-- Extract the signed Laurent monomial from the negative conormal weights. -/
theorem conormalEulerProduct_eq_signed (H : Finset Hook) (m d : Hook → ℕ) :
    conormalEulerProduct H m d =
      ((-1 : QTField) ^ (∑ h ∈ H, d h) *
        qParameter ^ (-((∑ h ∈ H, h.1 * d h : ℕ) : ℤ)) *
        tParameter ^ (-((∑ h ∈ H, (h.2 + 1) * d h : ℕ) : ℤ))) *
      ∏ h ∈ H, hookUpper h ^ (m h - d h) * hookLower h ^ d h := by
  calc
    conormalEulerProduct H m d =
        ∏ h ∈ H, (((-1 : QTField) ^ d h * (qParameter ^ (-(h.1 : ℤ))) ^ d h) *
          (tParameter ^ (-((h.2 + 1 : ℕ) : ℤ))) ^ d h) *
          (hookUpper h ^ (m h - d h) * hookLower h ^ d h) := by
      unfold conormalEulerProduct
      apply Finset.prod_congr rfl
      intro h _
      rw [conormal_negative_binomial, neg_eq_neg_one_mul]
      simp only [mul_pow]
      ring
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [prod_negative_weight H Prod.fst d qParameter,
        prod_negative_weight H (fun h => h.2 + 1) d tParameter]

private theorem diagramProductByHooks (D : YoungDiagram) (H : Finset Hook)
    (hD : ∀ c ∈ D.cells, hook D c ∈ H) (f : Hook → QTField) :
    (∏ c ∈ D.cells, f (hook D c)) = ∏ h ∈ H, f h ^ hookMultiplicity D h.1 h.2 := by
  rw [← Finset.prod_fiberwise_of_maps_to' hD f]
  apply Finset.prod_congr rfl
  rintro ⟨a, l⟩ _
  simp [hookMultiplicity]

private theorem diagramProductsByHooks (lam mu nu : YoungDiagram) (H : Finset Hook)
    (hLam : ∀ c ∈ lam.cells, hook lam c ∈ H) (hMu : ∀ c ∈ mu.cells, hook mu c ∈ H)
    (hNu : ∀ c ∈ nu.cells, hook nu c ∈ H) :
    diagramLowerProduct lam * diagramLowerProduct mu * diagramUpperProduct nu =
      ∏ h ∈ H, hookLower h ^ (hookMultiplicity lam h.1 h.2 + hookMultiplicity mu h.1 h.2) *
        hookUpper h ^ hookMultiplicity nu h.1 h.2 := by
  rw [diagramLowerProduct, diagramLowerProduct, diagramUpperProduct,
    diagramProductByHooks lam H hLam hookLower, diagramProductByHooks mu H hMu hookLower,
    diagramProductByHooks nu H hNu hookUpper, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun h _ => by rw [pow_add]

private theorem conormal_hook_quotient (h : Hook) (i o d : ℕ) (hd : d ≤ i + o) :
    (hookUpper h ^ (i + o - d) * hookLower h ^ d) / (hookLower h ^ i * hookUpper h ^ o) =
      hookRatio h ^ ((d : ℤ) - i) := by
  have he : (o : ℤ) - ((i + o - d : ℕ) : ℤ) = (d : ℤ) - i := by omega
  rw [mul_comm (hookUpper h ^ (i + o - d)), ← div_div_div_eq,
    ← zpow_natCast_sub_natCast₀ (hookLower_ne_zero h),
    ← zpow_natCast_sub_natCast₀ (hookUpper_ne_zero h), he, hookRatio, div_zpow]

/-- Dividing the conormal product by the three diagram factors leaves exactly a
signed Laurent monomial times the hook product. -/
theorem conormalEulerProduct_div_diagramProducts (lam mu nu : YoungDiagram) (H : Finset Hook)
    (d : Hook → ℕ) (β : Hook →₀ ℤ)
    (hLam : ∀ c ∈ lam.cells, hook lam c ∈ H) (hMu : ∀ c ∈ mu.cells, hook mu c ∈ H)
    (hNu : ∀ c ∈ nu.cells, hook nu c ∈ H) (hSupport : β.support ⊆ H)
    (hBeta : ∀ h ∈ H, β h = (d h : ℤ) -
      ((hookMultiplicity lam h.1 h.2 + hookMultiplicity mu h.1 h.2 : ℕ) : ℤ))
    (hBound : ∀ h ∈ H, d h ≤ hookMultiplicity lam h.1 h.2 +
      hookMultiplicity mu h.1 h.2 + hookMultiplicity nu h.1 h.2) :
    conormalEulerProduct H (fun h => hookMultiplicity lam h.1 h.2 +
      hookMultiplicity mu h.1 h.2 + hookMultiplicity nu h.1 h.2) d /
        (diagramLowerProduct lam * diagramLowerProduct mu * diagramUpperProduct nu) =
      ((-1 : QTField) ^ (∑ h ∈ H, d h) *
        qParameter ^ (-((∑ h ∈ H, h.1 * d h : ℕ) : ℤ)) *
        tParameter ^ (-((∑ h ∈ H, (h.2 + 1) * d h : ℕ) : ℤ))) * hookProduct β := by
  rw [conormalEulerProduct_eq_signed, diagramProductsByHooks lam mu nu H hLam hMu hNu,
    mul_div_assoc, ← Finset.prod_div_distrib]
  unfold hookProduct
  rw [Finsupp.prod_of_support_subset β hSupport _ (fun _ _ => zpow_zero _)]
  congr 1
  apply Finset.prod_congr rfl
  intro h hh
  rw [hBeta h hh, conormal_hook_quotient _ _ _ _ (hBound h hh)]

/-- The character equality with the conormal product forces the actual stable
Macdonald coefficient to be the unshifted hook product, and its LR value to be one. -/
theorem stableStructureCoeff_hookProduct_of_conormal_character
    (lam mu nu : YoungDiagram) (H : Finset Hook) (d : Hook → ℕ) (β : Hook →₀ ℤ)
    (hLam : ∀ c ∈ lam.cells, hook lam c ∈ H) (hMu : ∀ c ∈ mu.cells, hook mu c ∈ H)
    (hNu : ∀ c ∈ nu.cells, hook nu c ∈ H) (hSupport : β.support ⊆ H)
    (hBeta : ∀ h ∈ H, β h = (d h : ℤ) -
      ((hookMultiplicity lam h.1 h.2 + hookMultiplicity mu h.1 h.2 : ℕ) : ℤ))
    (hBound : ∀ h ∈ H, d h ≤ hookMultiplicity lam h.1 h.2 +
      hookMultiplicity mu h.1 h.2 + hookMultiplicity nu h.1 h.2)
    (s : ℚ) (u v : ℤ) (hs : s = 1 ∨ s = -1)
    (hChar : diagramLowerProduct lam * diagramLowerProduct mu * diagramUpperProduct nu *
        stableStructureCoeff lam mu nu =
      (algebraMap ℚ QTField s * qParameter ^ u * tParameter ^ v) *
        conormalEulerProduct H (fun h => hookMultiplicity lam h.1 h.2 +
          hookMultiplicity mu h.1 h.2 + hookMultiplicity nu h.1 h.2) d) :
    LR.coefficient lam mu nu = 1 ∧ stableStructureCoeff lam mu nu = hookProduct β := by
  let s' : ℚ := s * (-1 : ℚ) ^ (∑ h ∈ H, d h)
  have hs' : s' = 1 ∨ s' = -1 := by
    rcases hs with hs | hs <;> rcases neg_one_pow_eq_or ℚ (∑ h ∈ H, d h) with h | h <;>
      simp [s', hs, h]
  have hDen : diagramLowerProduct lam * diagramLowerProduct mu * diagramUpperProduct nu ≠ 0 :=
    mul_ne_zero (mul_ne_zero (diagramLowerProduct_ne_zero lam) (diagramLowerProduct_ne_zero mu))
      (diagramUpperProduct_ne_zero nu)
  have hCoeff : stableStructureCoeff lam mu nu =
      (algebraMap ℚ QTField s' * qParameter ^ (u - ((∑ h ∈ H, h.1 * d h : ℕ) : ℤ)) *
        tParameter ^ (v - ((∑ h ∈ H, (h.2 + 1) * d h : ℕ) : ℤ))) * hookProduct β := by
    calc
      stableStructureCoeff lam mu nu =
          ((algebraMap ℚ QTField s * qParameter ^ u * tParameter ^ v) *
              conormalEulerProduct H (fun h => hookMultiplicity lam h.1 h.2 +
                hookMultiplicity mu h.1 h.2 + hookMultiplicity nu h.1 h.2) d) /
            (diagramLowerProduct lam * diagramLowerProduct mu * diagramUpperProduct nu) := by
        exact (eq_div_iff hDen).2 ((mul_comm _ _).trans hChar)
      _ = _ := by
        rw [mul_div_assoc, conormalEulerProduct_div_diagramProducts lam mu nu H d β hLam hMu hNu
          hSupport hBeta hBound]
        simp only [s', map_mul, map_pow, map_neg, map_one, sub_eq_add_neg,
          zpow_add₀ qParameter_ne_zero, zpow_add₀ tParameter_ne_zero]
        ac_rfl
  obtain ⟨hLR, _, _, _, hHook⟩ := stableStructureCoeff_hookProduct_of_laurent_factor
    lam mu nu β s' _ _ hs' hCoeff
  exact ⟨hLR, hHook⟩

end QtSelection.Macdonald
