import QtSelection.LR.Horn.Spectra.SchubertTransversality

/-!
# Transverse Sylvester spaces with repeated zero eigenvalues

For a padded spectral list, the input tail flag tangent includes the zero
Sylvester directions. Its quadratic form is nonnegative. The output head
flag tangent still has a strictly negative form on nonzero vectors, which
is enough to prove the three spaces have zero intersection.
-/

noncomputable section

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Tangent (n : ℕ) := EuclideanSpace ℂ (Fin n)

variable {n : ℕ}

/-- The span of the eigenvectors with nonnegative eigenvalue. -/
def nonnegativeSpectralSubspace {A : Square n} (hA : A.IsHermitian) :
    Submodule ℂ (Tangent n) :=
  spectralSubspace hA (Finset.univ.filter fun i ↦ 0 ≤ sortedSpectrum hA i)

/-- Its codimension is the negative inertia, including in the presence of zero
eigenvalues. -/
theorem finrank_nonnegativeSpectralSubspace {A : Square n} (hA : A.IsHermitian) :
    Module.finrank ℂ (nonnegativeSpectralSubspace hA) = n - inertiaCount (-1) hA := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i ↦ 0 < (-1 : ℝ) * sortedSpectrum hA i)
  have he : (Finset.univ.filter (fun i : Fin n ↦ ¬ 0 < (-1 : ℝ) * sortedSpectrum hA i)) =
      Finset.univ.filter (fun i ↦ 0 ≤ sortedSpectrum hA i) := by
    ext i
    simp only [Finset.mem_filter, neg_one_mul, not_lt, neg_nonpos]
  rw [nonnegativeSpectralSubspace, finrank_spectralSubspace, ← he]
  rw [← finrank_signedSpectralSubspace (-1) hA, signedSpectralSubspace, finrank_spectralSubspace]
  rw [Finset.card_univ, Fintype.card_fin] at h
  omega

theorem quadForm_nonneg_of_mem_nonnegativeSpectralSubspace {A : Square n}
    (hA : A.IsHermitian) {x : Tangent n} (hx : x ∈ nonnegativeSpectralSubspace hA) :
    0 ≤ quadForm A x := by
  simpa only [zero_mul] using le_quadForm_on_spectralSubspace hA hx
    (fun _ hi ↦ (Finset.mem_filter.mp hi).2)

/-- Two nonnegative input directions cannot be a nonzero strictly negative
direction for the sum. -/
theorem nonnegativeSpectralSubspace_inf_negative_add_eq_bot {A B : Square n}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (nonnegativeSpectralSubspace hA ⊓ nonnegativeSpectralSubspace hB) ⊓
      signedSpectralSubspace (-1) (hA.add hB) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  by_contra hn
  have ha := quadForm_nonneg_of_mem_nonnegativeSpectralSubspace hA hx.1.1
  have hb := quadForm_nonneg_of_mem_nonnegativeSpectralSubspace hB hx.1.2
  have hc := signed_quadForm_pos_of_mem_signedSpectralSubspace (-1) (hA.add hB) hx.2 hn
  rw [quadForm_add, neg_one_mul] at hc
  linarith only [ha, hb, hc]

/-- An equality of the three negative inertia counts implies transversality
for two nonnegative input spaces and the strictly negative output space. -/
theorem surjective_schubertQuotientTangent_sylvester_nonnegative {p q : ℕ}
    {Aₗ Bₗ : Square p} {Aᵣ Bᵣ : Square q}
    (hAₗ : Aₗ.IsHermitian) (hBₗ : Bₗ.IsHermitian)
    (hAᵣ : Aᵣ.IsHermitian) (hBᵣ : Bᵣ.IsHermitian)
    (hDim : inertiaCount (-1) (sylvesterDifference_isHermitian hAₗ hAᵣ) +
      inertiaCount (-1) (sylvesterDifference_isHermitian hBₗ hBᵣ) =
      inertiaCount (-1) (sylvesterDifference_isHermitian (hAₗ.add hBₗ) (hAᵣ.add hBᵣ))) :
    Function.Surjective (schubertQuotientTangent
      (nonnegativeSpectralSubspace (sylvesterDifference_isHermitian hAₗ hAᵣ))
      (nonnegativeSpectralSubspace (sylvesterDifference_isHermitian hBₗ hBᵣ))
      (signedSpectralSubspace (-1)
        (sylvesterDifference_isHermitian (hAₗ.add hBₗ) (hAᵣ.add hBᵣ)))) := by
  apply surjective_schubertQuotientTangent_of_inf_eq_bot
  · rw [signedSpectralSubspace_congr_matrix (-1) (sylvesterDifference_add Aₗ Bₗ Aᵣ Bᵣ)
      (sylvesterDifference_isHermitian (hAₗ.add hBₗ) (hAᵣ.add hBᵣ))
      ((sylvesterDifference_isHermitian hAₗ hAᵣ).add (sylvesterDifference_isHermitian hBₗ hBᵣ))]
    exact nonnegativeSpectralSubspace_inf_negative_add_eq_bot
      (sylvesterDifference_isHermitian hAₗ hAᵣ) (sylvesterDifference_isHermitian hBₗ hBᵣ)
  · rw [finrank_nonnegativeSpectralSubspace, finrank_nonnegativeSpectralSubspace,
      finrank_signedSpectralSubspace]
    let hC := sylvesterDifference_isHermitian (hAₗ.add hBₗ) (hAᵣ.add hBᵣ)
    have hb := Submodule.finrank_le (signedSpectralSubspace (-1) hC)
    rw [finrank_signedSpectralSubspace, finrank_euclideanSpace_fin] at hb
    change inertiaCount (-1) hC ≤ p*q at hb
    change inertiaCount (-1) _ + inertiaCount (-1) _ = inertiaCount (-1) hC at hDim
    change (p*q - (p*q - inertiaCount (-1) _)) +
      (p*q - (p*q - inertiaCount (-1) _)) + (p*q - inertiaCount (-1) hC) = p*q
    omega

end QtSelection.LR.Horn
