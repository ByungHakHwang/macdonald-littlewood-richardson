import QtSelection.LR.SchurPrefix
import QtSelection.Macdonald.KernelJet.PolynomialSeries
import QtSelection.Macdonald.KernelJet.SchurCauchy

/-!
# The ordinary Schur Cauchy series for two finite alphabets
-/

noncomputable section

open MvPolynomial TauCeti

namespace QtSelection.LR

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The series with coefficient (x^d) in degree (d). -/
def schurCauchyFactor (x : R) : PowerSeries R :=
  PowerSeries.mk fun d ↦ x ^ d

@[simp]
theorem map_schurCauchyFactor (f : R →+* S) (x : R) :
    PowerSeries.map f (schurCauchyFactor x) = schurCauchyFactor (f x) := by
  apply PowerSeries.ext
  intro d
  simp [schurCauchyFactor]

@[simp]
theorem schurCauchyFactor_zero : schurCauchyFactor (0 : R) = 1 := by
  apply PowerSeries.ext
  intro d
  cases d <;> simp [schurCauchyFactor]

/-- The ordinary Cauchy product on two finite alphabets, recording their
common degree in the extra series parameter. -/
def schurCauchySeries (R : Type*) [CommRing R] (m n : ℕ) :
    PowerSeries (MvPolynomial (Fin m ⊕ Fin n) R) :=
  ∏ i : Fin m, ∏ j : Fin n, schurCauchyFactor (X (.inl i) * X (.inr j))

private theorem schurCauchySeries_equal (N : ℕ) :
    schurCauchySeries R N N = Macdonald.KernelJet.kernelSeries (N := N) (0 : R) 0 := by
  unfold schurCauchySeries Macdonald.KernelJet.kernelSeries
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  apply PowerSeries.ext
  intro d
  simp only [schurCauchyFactor, Macdonald.KernelJet.kernelFactorSeries, PowerSeries.coeff_mk,
    macdonaldGCoeff_zero_zero]
  rw [X, X, monomial_mul_monomial, one_mul, monomial_pow, one_pow, macdonaldKernelExponent]

private theorem coeff_schurCauchySeries_equal (N d : ℕ) :
    PowerSeries.coeff d (schurCauchySeries R N N) =
      ∑ μ : d.Partition, rename Sum.inl (diagramSchurPoly N R (YoungDiagram.ofPartition μ)) *
        rename Sum.inr (diagramSchurPoly N R (YoungDiagram.ofPartition μ)) := by
  rw [schurCauchySeries_equal, Macdonald.KernelJet.coeff_kernelSeries,
    ← Macdonald.KernelJet.sumAlgEquiv_symm_macdonaldKernel,
    Macdonald.KernelJet.macdonaldKernel_zero_zero_eq_schur]
  simp only [map_sum, map_mul, sumAlgEquiv_symm_map_C, sumAlgEquiv_symm_C_eq_rename]
  apply Finset.sum_congr rfl
  intro μ _
  have h : schurPoly (Fin N) R μ = diagramSchurPoly N R (YoungDiagram.ofPartition μ) := by
    rw [schurPoly_eq_rename, rename_diagramSchurPoly]
  rw [h]

private theorem prod_fin_prefix {M : Type*} [CommMonoid M] (n N : ℕ) (h : n ≤ N) (v : Fin n → M) :
    (∏ i : Fin N, if hi : i.val < n then v ⟨i.val, hi⟩ else 1) = ∏ i : Fin n, v i := by
  induction N, h using Nat.le_induction with
  | base =>
    apply Finset.prod_congr rfl
    intro i _
    rw [dite_eq_left i.isLt]
  | succ N h ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, dite_eq_right (Nat.not_lt.mpr h), mul_one]
    exact ih

private def restrictAlphabets (m n N : ℕ) :
    MvPolynomial (Fin N ⊕ Fin N) R →ₐ[R] MvPolynomial (Fin m ⊕ Fin n) R :=
  aeval fun
    | .inl i => rename Sum.inl (prefixSchurSpecialization R m N (X i))
    | .inr j => rename Sum.inr (prefixSchurSpecialization R n N (X j))

private theorem restrictAlphabets_rename_left (m n N : ℕ) (p : MvPolynomial (Fin N) R) :
    restrictAlphabets (R := R) m n N (rename Sum.inl p) =
      rename Sum.inl (prefixSchurSpecialization R m N p) := by
  have eq : (restrictAlphabets (R := R) m n N).comp (rename Sum.inl) =
      (rename Sum.inl).comp (prefixSchurSpecialization R m N) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, rename_X, restrictAlphabets, aeval_X]
  exact DFunLike.congr_fun eq p

private theorem restrictAlphabets_rename_right (m n N : ℕ) (p : MvPolynomial (Fin N) R) :
    restrictAlphabets (R := R) m n N (rename Sum.inr p) =
      rename Sum.inr (prefixSchurSpecialization R n N p) := by
  have eq : (restrictAlphabets (R := R) m n N).comp (rename Sum.inr) =
      (rename Sum.inr).comp (prefixSchurSpecialization R n N) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, rename_X, restrictAlphabets, aeval_X]
  exact DFunLike.congr_fun eq p

private theorem restrictAlphabets_map_schurCauchySeries (m n N : ℕ) (hm : m ≤ N) (hn : n ≤ N) :
    PowerSeries.map (restrictAlphabets (R := R) m n N).toRingHom
      (schurCauchySeries R N N) = schurCauchySeries R m n := by
  let f := restrictAlphabets (R := R) m n N
  have hXl (i : Fin N) : f.toRingHom (X (.inl i)) =
      if hi : i.val < m then X (.inl (⟨i.val, hi⟩ : Fin m)) else 0 := by
    change f (X (.inl i)) = _
    simp only [f, restrictAlphabets, aeval_X, prefixSchurSpecialization_X]
    split <;> simp
  have hXr (j : Fin N) : f.toRingHom (X (.inr j)) =
      if hj : j.val < n then X (.inr (⟨j.val, hj⟩ : Fin n)) else 0 := by
    change f (X (.inr j)) = _
    simp only [f, restrictAlphabets, aeval_X, prefixSchurSpecialization_X]
    split <;> simp
  change PowerSeries.map f.toRingHom (schurCauchySeries R N N) = _
  simp only [schurCauchySeries, map_prod, map_schurCauchyFactor, map_mul]
  rw [← prod_fin_prefix m N hm]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i.val < m
  · rw [hXl, dite_eq_left hi, dite_eq_left hi, ← prod_fin_prefix n N hn]
    apply Finset.prod_congr rfl
    intro j _
    rw [hXr]
    split <;> simp
  · rw [dite_eq_right hi]
    apply Finset.prod_eq_one
    intro j _
    rw [hXl i, dite_eq_right hi, zero_mul, schurCauchyFactor_zero]

/-- The ordinary Cauchy kernel is diagonal in the Schur polynomials even
when the two alphabets have different sizes. -/
theorem coeff_schurCauchySeries (m n d : ℕ) :
    PowerSeries.coeff d (schurCauchySeries R m n) =
      ∑ μ : d.Partition, rename Sum.inl (diagramSchurPoly m R (YoungDiagram.ofPartition μ)) *
        rename Sum.inr (diagramSchurPoly n R (YoungDiagram.ofPartition μ)) := by
  let N := max m n
  have hm : m ≤ N := Nat.le_max_left _ _
  have hn : n ≤ N := Nat.le_max_right _ _
  have h := congrArg (restrictAlphabets (R := R) m n N) (coeff_schurCauchySeries_equal (R := R) N d)
  change (restrictAlphabets (R := R) m n N).toRingHom
      (PowerSeries.coeff d (schurCauchySeries R N N)) = _ at h
  rw [← PowerSeries.coeff_map, restrictAlphabets_map_schurCauchySeries m n N hm hn] at h
  simpa only [map_sum, map_mul, restrictAlphabets_rename_left, restrictAlphabets_rename_right,
    prefixSchurSpecialization_diagramSchurPoly R m N hm,
    prefixSchurSpecialization_diagramSchurPoly R n N hn] using h

/-- Embed the first summand of the left Cauchy alphabet. -/
def schurCauchyLeftEmbedding (R : Type*) [CommRing R] (m n N : ℕ) :
    MvPolynomial (Fin m ⊕ Fin N) R →ₐ[R] MvPolynomial (Fin (m + n) ⊕ Fin N) R :=
  rename (Sum.map (Fin.castAdd n) id)

/-- Embed the second summand of the left Cauchy alphabet. -/
def schurCauchyRightEmbedding (R : Type*) [CommRing R] (m n N : ℕ) :
    MvPolynomial (Fin n ⊕ Fin N) R →ₐ[R] MvPolynomial (Fin (m + n) ⊕ Fin N) R :=
  rename (Sum.map (Fin.natAdd m) id)

private theorem schurCauchyLeftEmbedding_X (m n N : ℕ) (p : Fin m ⊕ Fin N) :
    (schurCauchyLeftEmbedding R m n N).toRingHom (X p) = X (Sum.map (Fin.castAdd n) id p) :=
  rename_X _ _

private theorem schurCauchyRightEmbedding_X (m n N : ℕ) (p : Fin n ⊕ Fin N) :
    (schurCauchyRightEmbedding R m n N).toRingHom (X p) = X (Sum.map (Fin.natAdd m) id p) :=
  rename_X _ _

/-- The Schur Cauchy series over a concatenated alphabet is the product of
the two series sharing the other alphabet. -/
theorem schurCauchySeries_split (R : Type*) [CommRing R] (m n N : ℕ) :
    schurCauchySeries R (m + n) N =
      PowerSeries.map (schurCauchyLeftEmbedding R m n N).toRingHom (schurCauchySeries R m N) *
        PowerSeries.map (schurCauchyRightEmbedding R m n N).toRingHom (schurCauchySeries R n N) := by
  let p (i : Fin (m + n)) : PowerSeries (MvPolynomial (Fin (m + n) ⊕ Fin N) R) :=
    ∏ j : Fin N, schurCauchyFactor (X (.inl i) * X (.inr j))
  have he := Fin.prod_univ_add p
  simpa only [p, schurCauchySeries, map_prod, map_schurCauchyFactor, map_mul,
    schurCauchyLeftEmbedding_X, schurCauchyRightEmbedding_X, Sum.map_inl, Sum.map_inr, id_eq] using he

end QtSelection.LR
