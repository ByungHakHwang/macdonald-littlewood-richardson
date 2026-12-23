module

public import QtSelection.Hook.Inversion
public import QtSelection.Hook.Assignment
public import Mathlib.Tactic.FieldSimp

/-!
# Balance of Macdonald hook factors

Inverting both parameters multiplies each hook ratio by `q / t`.
An invariant ratio product therefore has total exponent zero.
-/

@[expose] public section

namespace QtSelection

private theorem one_sub_inv (x : QTField) (hx : x ≠ 0) : 1 - x⁻¹ = -(1 - x) / x := by
  apply (eq_div_iff_mul_eq hx).2
  rw [sub_mul, one_mul, inv_mul_cancel₀ hx]
  ring

theorem map_hookRatio_invert (σ : QTField →+* QTField)
    (hq : σ qParameter = qParameter⁻¹) (ht : σ tParameter = tParameter⁻¹) (hook : Hook) :
    σ (hookRatio hook) = (qParameter / tParameter) * hookRatio hook := by
  let lower := qParameter ^ hook.1 * tParameter ^ (hook.2 + 1)
  let upper := qParameter ^ (hook.1 + 1) * tParameter ^ hook.2
  have hlower : lower ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ qParameter_ne_zero) (pow_ne_zero _ tParameter_ne_zero)
  have hupper : upper ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ qParameter_ne_zero) (pow_ne_zero _ tParameter_ne_zero)
  have hscale : upper / lower = qParameter / tParameter := by
    simp only [upper, lower, pow_succ]
    field_simp [qParameter_ne_zero, tParameter_ne_zero]
  simp only [hookRatio, map_div₀, hookLower_eq, hookUpper_eq, map_sub, map_one, map_mul,
    map_pow, hq, ht, inv_pow, ← mul_inv]
  change (1 - lower⁻¹) / (1 - upper⁻¹) = (qParameter / tParameter) * ((1 - lower) / (1 - upper))
  rw [one_sub_inv lower hlower, one_sub_inv upper hupper, ← hscale]
  have hu : 1 - upper ≠ 0 := hookUpper_eq hook ▸ hookUpper_ne_zero hook
  field_simp [hlower, hupper, hu]

private theorem q_div_t_natPow_eq_one (n : ℕ) (h : (qParameter / tParameter) ^ n = 1) :
    n = 0 := by
  by_contra hn
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ tParameter_ne_zero)] at h
  simp only [qParameter, tParameter, ← map_pow] at h
  have hpoly := (IsFractionRing.injective QTPolynomial QTField) h
  let evalAt : QTPolynomial →+* ℚ :=
    MvPolynomial.eval₂Hom (RingHom.id ℚ) fun i ↦ if i = 0 then 0 else 1
  have heval := congrArg evalAt hpoly
  simp [evalAt, qPolynomial, tPolynomial, zero_pow hn] at heval

theorem q_div_t_zpow_eq_one_iff (n : ℤ) :
    (qParameter / tParameter) ^ n = 1 ↔ n = 0 := by
  constructor
  · intro h
    cases n with
    | ofNat n =>
      change (qParameter / tParameter) ^ (n : ℤ) = 1 at h
      rw [zpow_natCast] at h
      simp [q_div_t_natPow_eq_one n h]
    | negSucc n =>
      rw [zpow_negSucc, inv_eq_one] at h
      have hn := q_div_t_natPow_eq_one (n + 1) h
      omega
  · rintro rfl
    exact zpow_zero _

private theorem map_cell_hook_product_invert {ι : Type*} (cells : Finset ι) (hooks : ι → Hook) :
    invertQTParameters (∏ cell ∈ cells, hookRatio (hooks cell)) =
      (qParameter / tParameter) ^ cells.card * ∏ cell ∈ cells, hookRatio (hooks cell) := by
  have hinvert (h : Hook) :
      invertQTParameters (hookRatio h) = (qParameter / tParameter) * hookRatio h :=
    map_hookRatio_invert invertQTParameters.toRingHom invertQTParameters_q invertQTParameters_t h
  simp only [map_prod, hinvert, Finset.prod_mul_distrib, Finset.prod_const]

/-- Cell counts balance when the output-to-input ratio product is invariant
under simultaneous parameter inversion. -/
theorem card_balance_of_invariant_cell_product {α β γ : Type*}
    (left : Finset α) (right : Finset β) (output : Finset γ)
    (leftHook : α → Hook) (rightHook : β → Hook) (outputHook : γ → Hook) :
    let product := (∏ cell ∈ output, hookRatio (outputHook cell)) /
      ((∏ cell ∈ left, hookRatio (leftHook cell)) *
        (∏ cell ∈ right, hookRatio (rightHook cell)))
    invertQTParameters product = product → output.card = left.card + right.card := by
  intro product hinvariant
  have hscale : qParameter / tParameter ≠ 0 := div_ne_zero qParameter_ne_zero tParameter_ne_zero
  have hscaled :
      invertQTParameters product =
        (qParameter / tParameter) ^ ((output.card : ℤ) - (left.card + right.card)) * product := by
    dsimp only [product]
    simp only [map_div₀, map_mul, map_cell_hook_product_invert]
    rw [mul_mul_mul_comm,
      mul_div_mul_comm, zpow_sub₀ hscale, zpow_add₀ hscale, zpow_natCast,
      zpow_natCast, zpow_natCast]
  have hnonzero : product ≠ 0 := by
    simp [product, Finset.prod_ne_zero_iff, hookRatio_ne_zero]
  rw [hscaled] at hinvariant
  have hzero := (q_div_t_zpow_eq_one_iff _).mp
    (mul_right_cancel₀ hnonzero (hinvariant.trans (one_mul product).symm))
  omega

end QtSelection
