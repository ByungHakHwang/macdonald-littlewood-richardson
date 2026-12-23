import QtSelection.LR.Horn.Spectra.FlagPluckerSpan

/-!
# Enumerating the factors in a prefix-minor monomial

The weight of a monomial counts its factors separately at each prefix.
A finite enumeration of these factors gives a coordinate of the corresponding
repeated tensor.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {r N : ι → ℕ}

/-- An abstract monomial of fixed prefix weight is a repeated tensor coordinate. -/
theorem exists_abstractFlagPrefixTensor_eq_monomial
    (m : FlagPrefixMinorIndex ι n r →₀ ℕ) (hm : Finsupp.weight flagPrefixMinorWeight m = N) :
    ∃ x, abstractFlagPrefixTensor N x = MvPolynomial.monomial m (1 : ℂ) := by
  classical
  let Rows (s : ι) := Set.powersetCard (Fin n) (r s)
  let Factors (s : ι) := Σ u : Rows s, Fin (m ⟨s,u⟩)
  have hCount (s : ι) : Fintype.card (Factors s) = N s := by
    have hs := congrFun hm s
    have hSum := Finsupp.sum_fintype m (fun i c ↦ c • (flagPrefixMinorWeight i : ι → ℕ))
      (fun _ ↦ zero_nsmul _)
    rw [Finsupp.weight_apply, hSum] at hs
    have hTerms (t : ι) (u : Rows t) : (m ⟨t,u⟩ • (flagPrefixMinorWeight ⟨t,u⟩ : ι → ℕ)) s =
        m ⟨t,u⟩ * (if t = s then 1 else 0) := by
      change (m ⟨t,u⟩ • ((if t = s then 1 else 0) : ℕ)) = _
      exact nsmul_eq_mul _ _
    simp only [Finset.sum_apply, Fintype.sum_sigma, hTerms] at hs
    rw [Finset.sum_eq_single s] at hs
    · simpa [Factors, Rows] using hs
    · intro t _ ht
      simp [ht]
    · simp
  let e (s : ι) : Fin (N s) ≃ Factors s := (Fintype.equivFinOfCardEq (hCount s)).symm
  let x : PluckerTensorIndex (Fin n) r N := fun p ↦ (e p.1 p.2).1
  refine ⟨x,?_⟩
  rw [abstractFlagPrefixTensor, Fintype.prod_sigma, MvPolynomial.monomial_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sigma]
  rw [map_one, one_mul]
  apply Finset.prod_congr rfl
  intro s _
  calc
    _ = ∏ p : Factors s, MvPolynomial.X (⟨s,p.1⟩ : FlagPrefixMinorIndex ι n r) :=
      Equiv.prod_comp (e s) _
    _ = _ := by
      rw [Fintype.prod_sigma]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      apply Finset.prod_congr (by ext u; simp)
      intro u _
      rfl

end QtSelection.LR.Horn
