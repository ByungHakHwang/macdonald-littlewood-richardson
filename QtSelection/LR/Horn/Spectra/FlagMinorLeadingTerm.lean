import QtSelection.LR.Horn.Spectra.FlagPrefixMinors
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Finsupp.Weight

/-!
# Leading monomials of flag minors

Assign a matrix variable the product of its row and column indices.
For each increasing selection of rows, the diagonal monomial of the
prefix minor has strictly greater weight than every other monomial.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n r : ℕ}

/-- The additive weight on the exponents of a square matrix of variables. -/
def flagMinorWeight (n : ℕ) : (Fin n × Fin n →₀ ℕ) →+ ℕ :=
  Finsupp.weight fun ij ↦ ij.2.val * ij.1.val

/-- The exponent vector of a term in the determinant of a prefix minor. -/
def flagMinorMonomial (h : r ≤ n) (s : Fin r → Fin n) (σ : Equiv.Perm (Fin r)) :
    Fin n × Fin n →₀ ℕ :=
  ∑ i : Fin r, Finsupp.single (s (σ i), Fin.castLE h i) 1

/-- The generic minor on the chosen rows and the first `r` columns. -/
def flagPrefixMinor (R : Type*) [CommRing R] (h : r ≤ n) (s : Fin r → Fin n) :
    MvPolynomial (Fin n × Fin n) R :=
  ((flagPrefixFrame h (Matrix.of fun i j ↦ MvPolynomial.X (i, j))).submatrix s id).det

theorem flagMinorWeight_flagMinorMonomial (h : r ≤ n) (s : Fin r → Fin n) (σ : Equiv.Perm (Fin r)) :
    flagMinorWeight n (flagMinorMonomial h s σ) = ∑ i : Fin r, i.val * (s (σ i)).val := by
  simp [flagMinorWeight, flagMinorMonomial, Finsupp.weight_single]

/-- An off-diagonal determinant term has strictly smaller weight. -/
theorem flagMinorWeight_strict_of_perm_ne_one (h : r ≤ n) {s : Fin r → Fin n} (hs : StrictMono s)
    {σ : Equiv.Perm (Fin r)} (hσ : σ ≠ 1) :
    flagMinorWeight n (flagMinorMonomial h s σ) < flagMinorWeight n (flagMinorMonomial h s 1) := by
  rw [flagMinorWeight_flagMinorMonomial, flagMinorWeight_flagMinorMonomial]
  let f : Fin r → ℕ := Fin.val
  let g : Fin r → ℕ := Fin.val ∘ s
  have hfg : Monovary f g := fun _ _ hij ↦ (hs.lt_iff_lt.mp hij).le
  change (∑ i, f i * g (σ i)) < ∑ i, f i * g i
  refine (hfg.sum_mul_comp_perm_lt_sum_mul_iff (σ := σ)).mpr ?_
  intro hσmono
  apply hσ
  have hmono : StrictMono σ := by
    intro i j hij
    have hle : s (σ i) ≤ s (σ j) := hσmono.symm hij
    exact lt_of_le_of_ne (hs.le_iff_le.mp hle) fun he ↦ hij.ne (σ.injective he)
  exact Equiv.ext fun _ ↦ hmono.apply_eq

private theorem flagPrefixMinor_eq_sum {R : Type*} [CommRing R] (h : r ≤ n) (s : Fin r → Fin n) :
    flagPrefixMinor R h s = ∑ σ : Equiv.Perm (Fin r),
      Equiv.Perm.sign σ • MvPolynomial.monomial (flagMinorMonomial h s σ) (1 : R) := by
  rw [flagPrefixMinor, Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  exact (MvPolynomial.monomial_sum_one Finset.univ
    (fun i : Fin r ↦ Finsupp.single (s (σ i), Fin.castLE h i) 1)).symm

/-- The diagonal exponent occurs with coefficient one. -/
theorem coeff_flagPrefixMinor_diagonal {R : Type*} [CommRing R] (h : r ≤ n) {s : Fin r → Fin n}
    (hs : StrictMono s) :
    (flagPrefixMinor R h s).coeff (flagMinorMonomial h s 1) = 1 := by
  classical
  rw [flagPrefixMinor_eq_sum, MvPolynomial.coeff_sum]
  refine (Finset.sum_eq_single (1 : Equiv.Perm (Fin r)) ?_ (by simp)).trans ?_
  · intro σ _ hσ
    have hne : flagMinorMonomial h s σ ≠ flagMinorMonomial h s 1 := fun he ↦
      (flagMinorWeight_strict_of_perm_ne_one h hs hσ).ne (congrArg (flagMinorWeight n) he)
    simp [hne]
  · simp

/-- Every supported exponent other than the diagonal one has lower weight. -/
theorem flagMinorWeight_lt_of_mem_support {R : Type*} [CommRing R] (h : r ≤ n) {s : Fin r → Fin n}
    (hs : StrictMono s) {e : Fin n × Fin n →₀ ℕ} (he : e ∈ (flagPrefixMinor R h s).support)
    (hne : e ≠ flagMinorMonomial h s 1) :
    flagMinorWeight n e < flagMinorWeight n (flagMinorMonomial h s 1) := by
  classical
  have hcoeff := MvPolynomial.mem_support_iff.mp he
  rw [flagPrefixMinor_eq_sum, MvPolynomial.coeff_sum] at hcoeff
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
  have he' : flagMinorMonomial h s σ = e := by
    by_contra h
    exact hσ (by simp [h])
  have hσne : σ ≠ 1 := fun h ↦ hne ((h ▸ he').symm)
  rw [← he']
  exact flagMinorWeight_strict_of_perm_ne_one h hs hσne

end QtSelection.LR.Horn
