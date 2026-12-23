import QtSelection.LR.Horn.Spectra.RationalOffDiagonalPerturbation
import QtSelection.LR.Horn.Spectra.IrreducibleSeed
import QtSelection.LR.Horn.Spectra.SpectralContinuity

/-!
# Rational density among realized nonnegative Hermitian spectra

In the first summand's eigenframe, approximate by rational spectra
with a simple first summand and a second summand having every off-diagonal
entry nonzero. Local openness of the output trace slice then gives a
rational realized output without invoking Horn inequalities.
-/

noncomputable section

open Filter Matrix
open scoped Topology Matrix ComplexOrder

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Herm (n : ℕ) := selfAdjoint.submodule ℝ (Square n)
private abbrev Triple (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)

/-- Every ordinary open neighborhood of the spectra of a positive
semidefinite pair and its sum contains a rational nonnegative realized
triple of ordered spectra. -/
theorem exists_rational_hermitianSpectra_in_open_of_posSemidef {n : ℕ}
    {A B : Square n} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {V : Set (Triple n)} (hV : IsOpen V)
    (hMem : (sortedSpectrum hA.isHermitian, sortedSpectrum hB.isHermitian,
      sortedSpectrum (hA.add hB).isHermitian) ∈ V) :
    ∃ a b c : Fin n → ℚ, Antitone a ∧ Antitone b ∧ Antitone c ∧
      (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ c i) ∧
      HermitianSpectra (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) (fun i ↦ (c i : ℝ)) ∧
      ((fun i ↦ (a i : ℝ)), (fun i ↦ (b i : ℝ)), (fun i ↦ (c i : ℝ))) ∈ V := by
  classical
  by_cases hn : n = 0
  · subst n
    let z (i : Fin 0) := ((0 : Fin 0 → ℚ) i : ℝ)
    have hAll (x : Fin 0 → ℝ) : x = z := funext fun i ↦ Fin.elim0 i
    refine ⟨0, 0, 0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_, ?_⟩
    · exact ⟨A, B, hA.isHermitian, hB.isHermitian, hAll _, hAll _, hAll _⟩
    · simpa only [hAll (sortedSpectrum hA.isHermitian), hAll (sortedSpectrum hB.isHermitian),
        hAll (sortedSpectrum (hA.add hB).isHermitian)] using hMem
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  let a₀ := sortedSpectrum hA.isHermitian
  let U := hA.isHermitian.eigenvectorUnitary
  let Q := Unitary.conjStarAlgAut ℂ (Square n) (star U)
  let B₀ := Q B
  let hB₀ : B₀.IsHermitian := isHermitian_unitary_conjugate hB.isHermitian (star U)
  have hSortedB₀ : sortedSpectrum hB₀ = sortedSpectrum hB.isHermitian :=
    sortedSpectrum_unitary_conjugate hB.isHermitian (star U)
  have hB₀Pos : B₀.PosSemidef := by
    apply (posSemidef_iff_sortedSpectrum_nonneg hB₀).mpr
    rw [hSortedB₀]
    exact (posSemidef_iff_sortedSpectrum_nonneg hB.isHermitian).mp hB
  let D (a : Fin n → ℝ) := conjugateSpectrum a (1 : unitary (Square n))
  have hD (a : Fin n → ℝ) : (D a).IsHermitian := conjugateSpectrum_isHermitian a 1
  have hDcont : Continuous D := continuous_conjugateSpectrum continuous_id continuous_const
  have hQA : Q A = D a₀ := by
    have hUnit : star U * U = 1 := by rw [Unitary.star_eq_inv, inv_mul_cancel]
    calc
      Q A = Q (conjugateSpectrum a₀ U) := congrArg Q (matrix_eq_conjugateSpectrum hA.isHermitian rfl)
      _ = D a₀ := by
        simp only [Q, D, conjugateSpectrum, ← Unitary.conjStarAlgAut_mul_apply, hUnit]
  let B₀h : Herm n := ⟨B₀, hB₀⟩
  let C (p : (Fin n → ℝ) × Herm n) : Herm n :=
    ⟨D p.1 + p.2.val, (hD p.1).add p.2.property⟩
  let F (p : (Fin n → ℝ) × Herm n) : Triple n :=
    (p.1, sortedSpectrum (show p.2.val.IsHermitian from p.2.property),
      sortedSpectrum (show (C p).val.IsHermitian from (C p).property))
  have hCcont : Continuous C :=
    ((hDcont.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hFcont : Continuous F := continuous_fst.prodMk
    ((continuous_sortedSpectrum.comp continuous_snd).prodMk (continuous_sortedSpectrum.comp hCcont))
  have hFC₀ : sortedSpectrum (show (C (a₀, B₀h)).val.IsHermitian from (C (a₀, B₀h)).property) =
      sortedSpectrum (hA.add hB).isHermitian := by
    have hEq : (C (a₀, B₀h)).val = Q (A + B) := by
      change D a₀ + Q B = Q (A + B)
      rw [← hQA, map_add]
    exact (sortedSpectrum_congr hEq _ _).trans
      (sortedSpectrum_unitary_conjugate (hA.add hB).isHermitian (star U))
  have hF₀ : F (a₀, B₀h) ∈ V := by
    change (a₀, sortedSpectrum hB₀, _) ∈ V
    rw [hSortedB₀, hFC₀]
    exact hMem
  obtain ⟨Va, hVa, Vb, hVb, hProd⟩ := mem_nhds_prod_iff.mp ((hV.preimage hFcont).mem_nhds hF₀)
  obtain ⟨a, ha, ha₀, haVa⟩ := exists_rational_strictAnti_spectrum_in_nhds a₀
    (sortedSpectrum_antitone hA.isHermitian) ((posSemidef_iff_sortedSpectrum_nonneg hA.isHermitian).mp hA) hVa
  rw [nhds_subtype _ B₀h] at hVb
  obtain ⟨W, hW, hWSub⟩ := Filter.mem_comap.mp hVb
  obtain ⟨B', hB', b, hB'W, hB'Off, hSpecB⟩ := exists_rational_posSemidef_offDiagonal_in_nhds B₀ hB₀Pos hW
  let a' (i : Fin n) := (a i : ℝ)
  let b' (i : Fin n) := (b i : ℝ)
  let A' := D a'
  let hA' := hD a'
  have hSpecA : sortedSpectrum hA' = a' := sortedSpectrum_conjugateSpectrum a'
    (fun i j hij ↦ Rat.cast_le.mpr (ha.antitone hij)) 1
  have hA'Pos : A'.PosSemidef := by
    apply (posSemidef_iff_sortedSpectrum_nonneg hA').mpr
    rw [hSpecA]
    exact fun i ↦ Rat.cast_nonneg.mpr (ha₀ i)
  let c₀ := sortedSpectrum (hA'.add hB'.isHermitian)
  have hPoint : (a', b', c₀) ∈ V := by
    have hB'Vb : (⟨B', hB'.isHermitian⟩ : Herm n) ∈ Vb := hWSub hB'W
    have hPair : (a', (⟨B', hB'.isHermitian⟩ : Herm n)) ∈ Va ×ˢ Vb := ⟨haVa, hB'Vb⟩
    have hIn := hProd hPair
    change (a', sortedSpectrum hB'.isHermitian, c₀) ∈ V at hIn
    simpa only [hSpecB] using hIn
  have hComm : ∀ T : tracelessHermitian n, Commute T.val A' → Commute T.val B' → T = 0 := by
    have hEq : A' = Matrix.diagonal fun i ↦ (a' ((spectrumIndex n).symm i) : ℂ) := by
      simp [A', D, conjugateSpectrum]
    rw [hEq]
    apply diagonal_pair_traceless_commutant_eq_zero_of_offdiag hn' _ hB'Off
    exact (Rat.cast_injective.comp ha.injective).comp (spectrumIndex n).symm.injective
  have hLocal := eventually_hermitianSpectra_of_traceless_commutant hA' hB'.isHermitian hComm
  rw [hSpecA, hSpecB] at hLocal
  let Vc : Set (Fin n → ℝ) := {c | (a', b', c) ∈ V}
  have hVc : Vc ∈ 𝓝 c₀ :=
    (hV.preimage (continuous_const.prodMk (continuous_const.prodMk continuous_id))).mem_nhds hPoint
  have hTogether : {c | c ∈ Vc ∧ (Antitone c → HermitianSpectra a' b' c)} ∈
      𝓝[{s | TraceCondition a' b' s}] c₀ :=
    inter_mem (mem_nhdsWithin_of_mem_nhds hVc) hLocal
  have hTrace : TraceCondition a' b' c₀ :=
    hermitianSpectra_trace ⟨A', B', hA', hB'.isHermitian, hSpecA, hSpecB, rfl⟩
  have hcPos : ∀ i, 0 ≤ c₀ i :=
    (posSemidef_iff_sortedSpectrum_nonneg (hA'.add hB'.isHermitian)).mp (hA'Pos.add hB')
  obtain ⟨c, hc, hc₀, hcNear⟩ := exists_rational_spectrum_in_traceSlice_nhds a b
    hTrace (sortedSpectrum_antitone _) hcPos hTogether
  have hSpecB' : sortedSpectrum hB'.isHermitian = b' := hSpecB
  have hb : Antitone b := fun i j hij ↦ Rat.cast_le.mp (by
    change b' j ≤ b' i
    rw [← hSpecB']
    exact sortedSpectrum_antitone hB'.isHermitian hij)
  have hb₀ (i : Fin n) : 0 ≤ b i := Rat.cast_nonneg.mp (by
    change 0 ≤ b' i
    rw [← hSpecB']
    exact (posSemidef_iff_sortedSpectrum_nonneg hB'.isHermitian).mp hB' i)
  exact ⟨a, b, c, ha.antitone, hb, hc, ha₀, hb₀, hc₀,
    hcNear.2 (fun i j hij ↦ Rat.cast_le.mpr (hc hij)), hcNear.1⟩

end QtSelection.LR.Horn
