import QtSelection.LR.Horn.Spectra.FlagPluckerSpan

/-!
# Prefix products supported on one frame per flag

Identifying prefix copies of the same flag frame preserves the prefix
counts and specializes every abstract minor to that shared frame.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {r N : ι → ℕ}

private abbrev renameFrameEntries (flag : ι → σ) : (ι × Fin n × Fin n) → σ × Fin n × Fin n :=
  fun (s,i,j) ↦ (flag s,i,j)

omit [Fintype ι] [DecidableEq ι] in
private theorem rename_flagPrefixMinorPolynomial (h : ∀ s, r s ≤ n) (flag : ι → σ)
    (x : FlagPrefixMinorIndex ι n r) :
    MvPolynomial.rename (renameFrameEntries flag) (flagPrefixMinorPolynomial h id x) =
      flagPrefixMinorPolynomial h flag x := by
  rw [flagPrefixMinorPolynomial, AlgHom.map_det]
  congr 1
  ext i j
  simp [flagPrefixFrame]

omit [Fintype ι] [DecidableEq ι] in
private theorem rename_aeval_flagPrefixMinorPolynomial (h : ∀ s, r s ≤ n) (flag : ι → σ)
    (P : MvPolynomial (FlagPrefixMinorIndex ι n r) ℂ) :
    MvPolynomial.rename (renameFrameEntries flag) (MvPolynomial.aeval (flagPrefixMinorPolynomial h id) P) =
      MvPolynomial.aeval (flagPrefixMinorPolynomial h flag) P := by
  have hMap : (MvPolynomial.rename (renameFrameEntries flag)).comp
      (MvPolynomial.aeval (flagPrefixMinorPolynomial h id)) = MvPolynomial.aeval (flagPrefixMinorPolynomial h flag) := by
    apply MvPolynomial.algHom_ext
    intro x
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X] using rename_flagPrefixMinorPolynomial h flag x
  exact congrArg (fun g : MvPolynomial (FlagPrefixMinorIndex ι n r) ℂ →ₐ[ℂ] _ ↦ g P) hMap

/-- After the prefix copies are collapsed to the underlying flags,
the Plücker pullback is in the actual graded flag-minor product space. -/
theorem rename_flagPluckerPullback_mem_flagPrefixMinorProductSpace (h : ∀ s, r s ≤ n) (flag : ι → σ)
    {q : MvPolynomial (PluckerTensorIndex (Fin n) r N) ℂ} {d : ℕ} (hq : q.IsHomogeneous d) :
    MvPolynomial.rename (renameFrameEntries flag) (flagPluckerPullback h N q) ∈
      flagPrefixMinorProductSpace h flag (d • N) := by
  obtain ⟨P,hP,hEq⟩ := flagPluckerPullback_mem_flagPrefixMinorProductSpace h N hq
  refine ⟨P,hP,?_⟩
  change MvPolynomial.aeval (flagPrefixMinorPolynomial h flag) P =
    MvPolynomial.rename (renameFrameEntries flag) (flagPluckerPullback h N q)
  rw [← rename_aeval_flagPrefixMinorPolynomial h flag P]
  exact congrArg (MvPolynomial.rename (renameFrameEntries flag)) hEq

end QtSelection.LR.Horn
