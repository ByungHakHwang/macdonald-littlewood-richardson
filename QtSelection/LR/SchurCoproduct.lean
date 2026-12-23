import QtSelection.Algebra.PolynomialAlphabetFunctional
import QtSelection.LR.SchurCauchyMixed
import QtSelection.LR.SchurCoefficientFunctional

/-!
# The Schur coproduct in two finite alphabets
-/

noncomputable section

open MvPolynomial TauCeti

namespace QtSelection.LR

variable (K : Type*) [Field K]

private theorem schurPoly_fin_ofPartition (n d : ℕ) (p : d.Partition) :
    schurPoly (Fin n) K p = diagramSchurPoly n K (YoungDiagram.ofPartition p) := by
  rw [schurPoly_eq_rename, rename_diagramSchurPoly]

private theorem coeff_schurCauchySeries_partitions (a b d : ℕ) :
    PowerSeries.coeff d (schurCauchySeries K a b) =
      ∑ p : d.Partition, rename Sum.inl (schurPoly (Fin a) K p) *
        rename Sum.inr (schurPoly (Fin b) K p) := by
  simp only [coeff_schurCauchySeries, schurPoly_fin_ofPartition]

private theorem renameLeft_coeff_schurCauchySeries (a b N d : ℕ) (f : Fin a → Fin b) :
    rename (Sum.map f id) (PowerSeries.coeff d (schurCauchySeries K a N)) =
      ∑ p : d.Partition, rename Sum.inl (rename f (schurPoly (Fin a) K p)) *
        rename Sum.inr (schurPoly (Fin N) K p) := by
  rw [coeff_schurCauchySeries_partitions]
  simp only [map_sum, map_mul, rename_rename]
  rfl

private theorem apply_schurCauchy_coefficient (a N d : ℕ) (p : d.Partition)
    (f : MvPolynomial (Fin N) K →ₗ[K] K)
    (hf : ∀ q : d.Partition, f (schurPoly (Fin N) K q) = if q = p then 1 else 0) :
    QtSelection.Algebra.applyRightAlphabet f (PowerSeries.coeff d (schurCauchySeries K a N)) =
      schurPoly (Fin a) K p := by
  classical
  rw [coeff_schurCauchySeries_partitions, map_sum, Finset.sum_eq_single p]
  · rw [QtSelection.Algebra.applyRightAlphabet_rename_mul, hf, ite_eq_left rfl, one_smul]
  · intro q _ hq
    rw [QtSelection.Algebra.applyRightAlphabet_rename_mul, hf, ite_eq_right hq, zero_smul]
  · intro hp
    exact (hp (Finset.mem_univ _)).elim

/-- The Schur polynomial on concatenated alphabets expands in products of
the two Schur bases with Littlewood–Richardson coefficients. The two
alphabets can have any sizes, including zero. -/
theorem schurPoly_coproduct (m n d : ℕ) (p : d.Partition) :
    schurPoly (Fin (m + n)) K p =
      ∑ ab ∈ Finset.antidiagonal d, ∑ lam : ab.1.Partition, ∑ mu : ab.2.Partition,
        coefficient (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition mu)
          (YoungDiagram.ofPartition p) •
          (rename (Fin.castAdd n) (schurPoly (Fin m) K lam) *
            rename (Fin.natAdd m) (schurPoly (Fin n) K mu)) := by
  classical
  obtain ⟨f, hf⟩ := exists_schurCoefficientFunctional K d d le_rfl p
  rw [← apply_schurCauchy_coefficient K (m + n) d d p f hf,
    schurCauchySeries_split, PowerSeries.coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro ab hab
  have hd : ab.1 + ab.2 = d := Finset.mem_antidiagonal.mp hab
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
  change QtSelection.Algebra.applyRightAlphabet f
    (rename (Sum.map (Fin.castAdd n) id) (PowerSeries.coeff ab.1 (schurCauchySeries K m d)) *
      rename (Sum.map (Fin.natAdd m) id) (PowerSeries.coeff ab.2 (schurCauchySeries K n d))) = _
  rw [renameLeft_coeff_schurCauchySeries K m (m + n) d ab.1,
    renameLeft_coeff_schurCauchySeries K n (m + n) d ab.2, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro lam _
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro mu _
  rw [mul_mul_mul_comm, ← map_mul (rename Sum.inl), ← map_mul (rename Sum.inr),
    QtSelection.Algebra.applyRightAlphabet_rename_mul,
    schurCoefficientFunctional_mul K d d p f hf ab.1 ab.2 hd, Nat.cast_smul_eq_nsmul]

end QtSelection.LR
