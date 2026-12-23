import QtSelection.Macdonald.StructureDerivative

/-!
# From the first-order Schur Gram matrix to the basis correction

In Schur coordinates the constant Macdonald vector is a basis vector. The
first-order orthogonality equation between two different vectors consists of
one Gram entry and the two transposed basis corrections. Dominance forces one
of those two corrections to vanish.
-/

noncomputable section

namespace QtSelection.Macdonald

open FirstOrder MvPolynomial
open TrivSqZeroExt (fst snd)

section Orthogonality

variable {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]

/-- Differentiate the Gram pairing of two Schur-normalized coordinate vectors. -/
theorem snd_pairCoordinateJets (G : ι → ι → DualNumber K)
    (hG : ∀ i j, (G i j).fst = if i = j then 1 else 0)
    (a b : ι → K) (p q : ι) :
    (∑ i, ∑ j, parts (if i = p then 1 else 0) (a i) * G i j *
      parts (if j = q then 1 else 0) (b j)).snd = (G p q).snd + a q + b p := by
  classical
  simp only [TrivSqZeroExt.snd_sum, DualNumber.snd_mul, TrivSqZeroExt.fst_mul, parts_fst,
    parts_snd, hG, Finset.sum_add_distrib, mul_assoc]
  simp only [mul_ite, ite_mul, one_mul, zero_mul, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.sum_ite_irrel, Finset.sum_add_distrib, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  abel

end Orthogonality

theorem rimGram_eq_zero_of_degree_lt (r : ℕ) {k : ℕ} (h : k < r)
    (p q : k.Partition) : rimGram r p q = 0 := by
  simp [rimGram, rimSign_eq_zero_of_size_ne (by omega : k - r + r ≠ k)]

private theorem sum_weight_rimGram_extend {k bound : ℕ} (h : k ≤ bound) (p q : k.Partition) :
    (∑ r ∈ Finset.Icc 1 k, weight r * (rimGram r p q : DiagonalField)) =
      ∑ r ∈ Finset.Icc 1 bound, weight r * (rimGram r p q : DiagonalField) := by
  apply Finset.sum_subset
  · intro r hr
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2.trans h⟩
  · intro r hr hn
    have hrgt : k < r := by
      by_contra! hle
      exact hn (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, hle⟩)
    simp [rimGram_eq_zero_of_degree_lt r hrgt]

/-- Derive the normalized basis jets from lower Schur coordinates, the Schur
Gram jet and the orthogonality of the actual Macdonald jets. -/
theorem hasLowerSchurJet_of_orthogonality (N bound : ℕ)
    (a : (k : ℕ) → k.Partition → k.Partition → DiagonalField)
    (G : (k : ℕ) → k.Partition → k.Partition → DualNumber DiagonalField)
    (hcoordinate : ∀ {k : ℕ}, k ≤ bound → ∀ p : k.Partition,
      (macdonaldJet (partitionIndex N p)).snd = ∑ q, a k p q • schurAt N q)
    (htriangular : ∀ {k : ℕ}, k ≤ bound → ∀ p q : k.Partition,
      ¬ TauCeti.StrictlyDominates p q → a k p q = 0)
    (hGfst : ∀ {k : ℕ}, k ≤ bound → ∀ p q : k.Partition,
      (G k p q).fst = if p = q then 1 else 0)
    (hGsnd : ∀ {k : ℕ}, k ≤ bound → ∀ p q : k.Partition,
      (G k p q).snd = ∑ r ∈ Finset.Icc 1 k, weight r * (rimGram r p q : DiagonalField))
    (hOrtho : ∀ {k : ℕ}, k ≤ bound → ∀ p q : k.Partition,
      TauCeti.StrictlyDominates p q →
        (∑ i, ∑ j, parts (if i = p then 1 else 0) (a k p i) * G k i j *
          parts (if j = q then 1 else 0) (a k q j)) = 0) :
    HasLowerSchurJet N bound := by
  intro k hk p
  have hcoef (q : k.Partition) :
      a k p q = -∑ r ∈ Finset.Icc 1 bound, weight r * (lowerGram r p q : DiagonalField) := by
    classical
    by_cases hdom : TauCeti.StrictlyDominates p q
    · have hn : ¬ TauCeti.StrictlyDominates q p :=
        asymm_of (TauCeti.StrictlyDominates (n := k)) hdom
      have hsum := snd_pairCoordinateJets (G k) (hGfst hk) (a k p) (a k q) p q
      rw [hOrtho hk p q hdom, TrivSqZeroExt.snd_zero, htriangular hk q p hn, add_zero] at hsum
      have hneg : a k p q = -(G k p q).snd :=
        add_eq_zero_iff_eq_neg.mp (by simpa only [add_comm] using hsum.symm)
      rw [hneg, hGsnd hk, sum_weight_rimGram_extend hk]
      simp only [lowerGram, ite_eq_left hdom]
    · rw [htriangular hk p q hdom]
      simp only [lowerGram, ite_eq_right hdom, Int.cast_zero, mul_zero, Finset.sum_const_zero,
        neg_zero]
  rw [hcoordinate hk]
  simp_rw [hcoef, lowerSchurAt, neg_smul, Finset.sum_neg_distrib, Finset.sum_smul,
    Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

end QtSelection.Macdonald
