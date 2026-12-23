module

public import QtSelection.Macdonald.Duality.Omega
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.BigOperators.Intervals
public import QtSelection.Diagram

/-!
# Plethystic evaluation under the Macdonald involution

Evaluation of (p_r) at the alphabet ((1-u)/(1-t)) gives
((1-u^r)/(1-t^r)). The Macdonald involution changes this evaluation to
the evaluation at (u^{-1}), with the homogeneous factor ((-u)^d)
in degree (d).
-/

@[expose] public section

namespace QtSelection.Macdonald

open MvPolynomial

variable {K : Type*} [Field K]

/-- The plethystic evaluation of the degree-`r` power sum. -/
def plethysticPowerValue (t u : K) (r : ℕ) : K :=
  (1 - u ^ r) / (1 - t ^ r)

theorem omegaPowerScale_mul_plethysticPowerValue (q t u : K) (r : ℕ) (hr : 0 < r)
    (hq : 1 - q ^ r ≠ 0) (ht : 1 - t ^ r ≠ 0) (hu : u ≠ 0) :
    omegaPowerScale q t r * plethysticPowerValue q u r =
      (-u) ^ r * plethysticPowerValue t u⁻¹ r := by
  have hsign : (-1 : K) ^ r = -((-1 : K) ^ (r - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
    simp
  have hneg : (-u) ^ r = -((-1 : K) ^ (r - 1)) * u ^ r := by
    rw [← neg_one_mul u, mul_pow, hsign]
  unfold omegaPowerScale powerSumWeight plethysticPowerValue
  rw [hneg, inv_pow]
  field_simp [hq, ht, pow_ne_zero _ hu]
  ring

/-- The plethystic evaluation of a product of power sums. -/
def plethysticPartsValue (t u : K) (parts : Multiset ℕ) : K :=
  (parts.map (plethysticPowerValue t u)).prod

theorem omegaPartsScale_mul_plethysticPartsValue (q t u : K) (parts : Multiset ℕ)
    (hpos : ∀ r ∈ parts, 0 < r) (hq : ∀ r ∈ parts, 1 - q ^ r ≠ 0)
    (ht : ∀ r ∈ parts, 1 - t ^ r ≠ 0) (hu : u ≠ 0) :
    omegaPartsScale q t parts * plethysticPartsValue q u parts =
      (-u) ^ parts.sum * plethysticPartsValue t u⁻¹ parts := by
  induction parts using Multiset.induction_on with
  | empty => simp [omegaPartsScale, plethysticPartsValue]
  | cons r rest ih =>
    have hhead := omegaPowerScale_mul_plethysticPowerValue q t u r
      (hpos r (Multiset.mem_cons_self ..)) (hq r (Multiset.mem_cons_self ..))
      (ht r (Multiset.mem_cons_self ..)) hu
    have htail := ih (fun s hs ↦ hpos s (Multiset.mem_cons_of_mem hs))
      (fun s hs ↦ hq s (Multiset.mem_cons_of_mem hs)) (fun s hs ↦ ht s (Multiset.mem_cons_of_mem hs))
    unfold omegaPartsScale plethysticPartsValue at htail ⊢
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, pow_add]
    calc
      _ = (omegaPowerScale q t r * plethysticPowerValue q u r) *
          ((rest.map (omegaPowerScale q t)).prod *
            (rest.map (plethysticPowerValue q u)).prod) := by ring
      _ = _ := by rw [hhead, htail]; ring

/-- The ordered geometric alphabet used for finite principal evaluations. -/
def principalAlphabet (t : K) (N : ℕ) : Fin N → K :=
  fun i ↦ t ^ (N - 1 - i.val)

private theorem geomSum_mul_one_sub (x : K) (N : ℕ) :
    (∑ i ∈ Finset.range N, x ^ i) * (1 - x) = 1 - x ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

theorem eval_psum_principalAlphabet (t : K) (N r : ℕ) (ht : 1 - t ^ r ≠ 0) :
    eval (principalAlphabet t N) (psum (Fin N) K r) = plethysticPowerValue t (t ^ N) r := by
  rw [psum, map_sum]
  calc
    _ = ∑ i : Fin N, (t ^ r) ^ (N - 1 - i.val) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_pow, eval_X, principalAlphabet, ← pow_mul, ← pow_mul,
        Nat.mul_comm (N - 1 - i.val) r]
    _ = ∑ i ∈ Finset.range N, (t ^ r) ^ i := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (t ^ r) ^ (N - 1 - i))]
      exact Finset.sum_range_reflect (fun i ↦ (t ^ r) ^ i) N
    _ = _ := by
      rw [plethysticPowerValue, ← pow_mul, Nat.mul_comm N r, pow_mul]
      exact (eq_div_iff_mul_eq ht).2 (geomSum_mul_one_sub (t ^ r) N)

theorem eval_psumPart_principalAlphabet (t : K) (N : ℕ) {d : ℕ} (p : d.Partition)
    (ht : ∀ r ∈ p.parts, 1 - t ^ r ≠ 0) :
    eval (principalAlphabet t N) (psumPart (Fin N) K p) =
      plethysticPartsValue t (t ^ N) p.parts := by
  rw [psumPart, plethysticPartsValue, map_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro r hr
  exact eval_psum_principalAlphabet t N r (ht r hr)

/-- The cell numerator polynomial evaluated at `u` in the Macdonald
principal-specialization formula. -/
def cellNumerator (q t u : K) (s : ℕ × ℕ) : K :=
  t ^ s.1 - q ^ s.2 * u

theorem cellNumerator_swap (q t u : K) (s : ℕ × ℕ) (hu : u ≠ 0) :
    (-u) * cellNumerator q t u⁻¹ s = cellNumerator t q u s.swap := by
  unfold cellNumerator
  simp only [Prod.fst_swap, Prod.snd_swap]
  field_simp
  ring

/-- The numerator under reciprocal plethystic evaluation is the
transposed numerator up to the homogeneous factor. -/
theorem cellNumerator_product_swap (q t u : K) (mu : YoungDiagram) (hu : u ≠ 0) :
    (-u) ^ mu.cells.card * (∏ s ∈ mu.cells, cellNumerator q t u⁻¹ s) =
      ∏ s ∈ mu.transpose.cells, cellNumerator t q u s := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_bij (fun s _ ↦ s.swap)
  · intro s hs
    exact (YoungDiagram.mem_transpose).2 (by simpa using hs)
  · intro s _ v _ heq
    exact Prod.swap_injective heq
  · intro s hs
    exact ⟨s.swap, (YoungDiagram.mem_transpose).1 hs, Prod.swap_swap s⟩
  · intro s _
    exact cellNumerator_swap q t u s hu

end QtSelection.Macdonald
