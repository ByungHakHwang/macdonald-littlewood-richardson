import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Polarize
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Newton identities for the ordered plane pencil

The coefficients of the characteristic form generate all polarized power sums
over a rational algebra. The Newton recursion first gives the powers of the
linear pencil with coefficients in the image of the characteristic form.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] (n : ℕ)

private abbrev Pencil := MvPolynomial Bool (OrderedCoordinateRing S n)

private def pencilEntry (i : OrderedLabel.{u} n) : Pencil S n :=
  CycleForm.linearForm (universalOrderedPoint S i)

private def pencilCoefficientAlgebra : Subalgebra S (Pencil S n) :=
  (MvPolynomial.mapAlgHom (orderedCycleCoefficientHom S n)).range

private theorem mem_pencilCoefficientAlgebra {p : Pencil S n} :
    p ∈ pencilCoefficientAlgebra S n ↔
      ∀ d, p.coeff d ∈ (orderedCycleCoefficientHom S n).range := by
  change p ∈ (MvPolynomial.mapAlgHom (orderedCycleCoefficientHom S n)).range.toSubmodule ↔ _
  rw [MvPolynomial.range_mapAlgHom, MvPolynomial.mem_coeffsIn]
  rfl

private theorem coeff_orderedPointForm_mem_range (k : ℕ) (d : Bool →₀ ℕ) :
    ((orderedPointForm (universalOrderedPoint (n := n) S)).coeff k).coeff d ∈
      (orderedCycleCoefficientHom S n).range := by
  by_cases hd : k + d false + d true = n
  · let p : CycleIndex.{u} n := ⟨⟨(k, d), hd⟩⟩
    refine (AlgHom.mem_range _).mpr ⟨MvPolynomial.X p, ?_⟩
    rw [orderedCycleCoefficientHom, MvPolynomial.aeval_X]
    rfl
  · rw [orderedPointForm_eq_diagonal,
      CycleForm.coeff_form_eq_zero_of_totalDegree_ne _ _ k d (by simpa using hd)]
    exact zero_mem _

private def evalPencil :
    MvPolynomial (OrderedLabel.{u} n) (Pencil S n) →ₐ[Pencil S n] Pencil S n :=
  MvPolynomial.aeval (pencilEntry S n)

private theorem evalPencil_esymm_mem (k : ℕ) :
    evalPencil S n (MvPolynomial.esymm (OrderedLabel.{u} n) (Pencil S n) k) ∈
      pencilCoefficientAlgebra S n := by
  classical
  rw [evalPencil, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  let roots : Multiset (Pencil S n) := Finset.univ.val.map (pencilEntry S n)
  change roots.esymm k ∈ _
  have hcard : roots.card = n := by simp [roots]
  by_cases hk : k ≤ n
  · have hv := roots.prod_X_sub_C_coeff (k := n - k) (by omega)
    rw [hcard, show n - (n - k) = k by omega] at hv
    have hform : (roots.map fun t ↦ Polynomial.X - Polynomial.C t).prod =
        orderedPointForm (universalOrderedPoint (n := n) S) := by
      simp [roots, pencilEntry, orderedPointForm, orderedCycle, CycleForm.cyclePolynomial,
        Multiset.map_map, Function.comp_def]
    rw [hform] at hv
    have hm : (orderedPointForm (universalOrderedPoint (n := n) S)).coeff (n - k) ∈
        pencilCoefficientAlgebra S n :=
      (mem_pencilCoefficientAlgebra S n).2 (coeff_orderedPointForm_mem_range S n (n - k))
    rw [hv] at hm
    have hs : (-1 : Pencil S n) ^ k ∈ pencilCoefficientAlgebra S n :=
      pow_mem (neg_mem (one_mem _)) _
    have hmul := mul_mem hs hm
    have hsign : (-1 : Pencil S n) ^ (k + k) = 1 :=
      Even.neg_one_pow (α := Pencil S n) (show Even (k + k) from ⟨k, rfl⟩)
    rwa [← mul_assoc, ← pow_add, hsign, one_mul] at hmul
  · rw [Multiset.esymm_of_card_lt (by omega : roots.card < k)]
    exact zero_mem _

private theorem evalPencil_psum_mem (k : ℕ) :
    evalPencil S n (MvPolynomial.psum (OrderedLabel.{u} n) (Pencil S n) k) ∈
      pencilCoefficientAlgebra S n := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · rw [hk, MvPolynomial.psum_zero, map_natCast]
      exact (pencilCoefficientAlgebra S n).natCast_mem _
    · have hn := congrArg (evalPencil S n)
        (MvPolynomial.psum_eq_mul_esymm_sub_sum (OrderedLabel.{u} n) (Pencil S n)
          k (Nat.pos_of_ne_zero hk))
      simp only [map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast] at hn
      rw [hn]
      refine sub_mem (mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _)
        ((pencilCoefficientAlgebra S n).natCast_mem k)) (evalPencil_esymm_mem S n k))
        (sum_mem fun p hp ↦ ?_)
      obtain ⟨hdiag, hpos, _⟩ := Finset.mem_filter.mp hp
      have htotal := Finset.mem_antidiagonal.mp hdiag
      exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _)
        (evalPencil_esymm_mem S n p.1)) (ih p.2 (by omega))

/-- Each coefficient of a power sum of the universal linear pencil lies in the image
of the characteristic coefficient homomorphism. -/
theorem coeff_sum_universalLinearForm_pow_mem_range (k : ℕ) (d : Bool →₀ ℕ) :
    (∑ i : OrderedLabel.{u} n, CycleForm.linearForm (universalOrderedPoint S i) ^ k).coeff d ∈
      (orderedCycleCoefficientHom S n).range := by
  have hm := evalPencil_psum_mem S n k
  simp only [evalPencil, MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X] at hm
  exact (mem_pencilCoefficientAlgebra S n).1 hm d

/-- Over a rational algebra every polarized power sum is in the image of the
homomorphism from characteristic coefficients. -/
theorem polarizedPowerSum_mem_orderedCycleCoefficientHom_range [Algebra ℚ S] (a b : ℕ) :
    polarizedPowerSum S n a b ∈ (orderedCycleCoefficientHom S n).range := by
  have hm := coeff_sum_universalLinearForm_pow_mem_range S n (a + b)
    (Finsupp.single false a + Finsupp.single true b)
  rw [coeff_sum_universalLinearForm_pow] at hm
  exact mem_subalgebra_of_natCast_mul_mem _ (Nat.choose_pos (Nat.le_add_right a b)).ne' hm

end QtSelection.Geometry.MonomialChart.Atlas
