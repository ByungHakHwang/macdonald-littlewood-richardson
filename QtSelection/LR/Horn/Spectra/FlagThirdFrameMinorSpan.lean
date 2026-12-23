import QtSelection.LR.Horn.Spectra.FlagFullPolynomialSpan
import QtSelection.LR.Horn.Spectra.FlagThirdFrameSlice

/-!
# Fixed-frame specialization of flag minor products

Slicing the third frame evaluates its factor at that frame. The other
two factors therefore retain their prescribed one-flag minor spans.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev MPoly (n : ℕ) := MvPolynomial (Fin (n+1) × Fin (n+1)) ℂ
private abbrev FPoly (m n : ℕ) := MvPolynomial (Fin m × Fin (n+1) × Fin (n+1)) ℂ
private abbrev Frame (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ

private abbrev sliceHom (J : Frame n) : FPoly 3 n →ₐ[ℂ] FPoly 2 n :=
  MvPolynomial.aeval (fun (s,i,j) ↦ Fin.lastCases (MvPolynomial.C (J i j))
    (fun k : Fin 2 ↦ MvPolynomial.X (k,i,j)) s)

private theorem slice_castSucc (J : Frame n) (s : Fin 2) (P : MPoly n) :
    sliceHom J (flagFramePolynomial s.castSucc P) = flagFramePolynomial s P := by
  change ((sliceHom J).comp (flagFramePolynomial s.castSucc)) P = flagFramePolynomial s P
  congr 1
  apply MvPolynomial.algHom_ext
  rintro ⟨i,j⟩
  simp [sliceHom, flagFramePolynomial]

private theorem slice_last (J : Frame n) (P : MPoly n) :
    sliceHom J (flagFramePolynomial (Fin.last 2) P) = algebraMap ℂ (FPoly 2 n)
      (MvPolynomial.eval (fun (i,j) ↦ J i j) P) := by
  let f := (Algebra.ofId ℂ (FPoly 2 n)).comp (MvPolynomial.aeval (fun (i,j) ↦ J i j))
  change ((sliceHom J).comp (flagFramePolynomial (Fin.last 2))) P = f P
  congr 1
  apply MvPolynomial.algHom_ext
  rintro ⟨i,j⟩
  simp only [AlgHom.comp_apply, sliceHom, flagFramePolynomial, MvPolynomial.rename_X,
    MvPolynomial.aeval_X, f, Algebra.ofId_apply, MvPolynomial.algebraMap_eq]
  exact Fin.lastCases_last

/-- Slicing preserves the product of the first two prescribed
submodules, for any fixed matrix in the third frame. -/
theorem flagThirdFrameSlice_mem_flagFrameProductSpan (J : Frame n) (V : Fin 3 → Submodule ℂ (MPoly n))
    {P : FPoly 3 n} (hP : P ∈ flagFrameProductSpan V) :
    flagThirdFrameSlice J P ∈ flagFrameProductSpan (V ∘ Fin.castSucc) := by
  refine (Submodule.span_le (p := (flagFrameProductSpan (V ∘ Fin.castSucc)).comap
    (sliceHom J).toLinearMap)).mpr ?_ hP
  rintro _ ⟨q, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_prod,
    Fin.prod_univ_castSucc, slice_last, mul_comm, ← Algebra.smul_def]
  simp_rw [slice_castSucc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (fun (s : Fin 2) ↦ q s.castSucc)))

/-- The prescribed weights of the two surviving flags are unchanged. -/
theorem flagThirdFrameSlice_mem_flagWeightProductSpan (J : Frame n)
    (a : Fin 3 → Fin (n+1) → ℕ) (ha : ∀ s, Antitone (a s)) {P : FPoly 3 n}
    (hP : P ∈ flagWeightProductSpan a ha) :
    flagThirdFrameSlice J P ∈ flagWeightProductSpan (a ∘ Fin.castSucc) (fun s ↦ ha s.castSucc) :=
  flagThirdFrameSlice_mem_flagFrameProductSpan J
    (fun s ↦ flagMinorSpan ℂ (YoungDiagram.colLen_zero_ofRowLensFin_le (a s) (ha s))) hP

end QtSelection.LR.Horn
