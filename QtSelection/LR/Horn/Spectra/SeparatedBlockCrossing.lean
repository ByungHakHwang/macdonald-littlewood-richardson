import QtSelection.LR.Horn.Spectra.CompensatedRotationCurve
import QtSelection.LR.Horn.Spectra.MixedBlockAlgebra
import QtSelection.LR.Horn.Spectra.PartialTracePerturbation
import QtSelection.LR.Horn.Spectra.SeparatedBlockTrace

/-!
# Ordered spectral crossings for arbitrary separated Hermitian blocks
-/

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator Topology
open Filter Asymptotics

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev BlockSquare (p q : ℕ) := Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ

variable {p q : ℕ}

/-- The block diagonal matrix in sum coordinates, before indexing by `Fin`. -/
def blockPair (A : Square p) (B : Square q) : BlockSquare p q :=
  Matrix.fromBlocks A 0 0 B

theorem blockPair_isHermitian {A : Square p} {B : Square q}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (blockPair A B).IsHermitian := hA.fromBlocks (by simp) hB

private theorem blockPair_add (A C : Square p) (B D : Square q) :
    blockPair A B + blockPair C D = blockPair (A+C) (B+D) := by
  simp [blockPair, Matrix.fromBlocks_add]

private theorem blockPair_smul (r : ℝ) (A : Square p) (B : Square q) :
    r • blockPair A B = blockPair (r • A) (r • B) := by
  simp [blockPair, Matrix.fromBlocks_smul]

private theorem separated_direction_curve
    {p q : ℕ} {A C : Square p} {B D : Square q} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hC : C.IsHermitian) (hD : D.IsHermitian)
    {α β γ : Fin (p+q) → ℝ} (hγ : StrictAnti γ)
    (e : Fin p ⊕ Fin q ≃ Fin (p+q))
    (hαSpec : sortedSpectrum ((blockPair_isHermitian hA hB).submatrix finSumFinEquiv.symm) =
      α)
    (hβSpec : sortedSpectrum ((blockPair_isHermitian hC hD).submatrix finSumFinEquiv.symm) =
      β)
    (hγSpec : sortedSpectrum (((blockPair_isHermitian hA hB).add
      (blockPair_isHermitian hC hD)).submatrix finSumFinEquiv.symm) = γ)
    (hLeft : sortedSpectrum (hA.add hC) = fun i ↦ γ (e (.inl i)))
    (hRight : sortedSpectrum (hB.add hD) = fun i ↦ γ (e (.inr i)))
    (hN : IsUnit (sylvesterDifference (A+C) (B+D)).det)
    (u : Matrix (Fin (p*q)) (Fin 1) ℂ) {v : ℝ}
    (hv : ((uᴴ*(sylvesterDifference C D - sylvesterDifference C D *
      (sylvesterDifference (A+C) (B+D))⁻¹*sylvesterDifference C D)*u) 0 0).re = v)
    (hv₀ : v ≠ 0) :
    ∃ σ : ℝ → Fin (p+q) → ℝ, Continuous σ ∧ σ 0 = γ ∧
      (∀ t, HermitianSpectra α β (σ t)) ∧
      ∀ᶠ t in 𝓝[>] 0,
        0 < (-v)*((∑ i ∈ interleavedLeftSlots e, σ t i) -
          ∑ i ∈ interleavedLeftSlots e, γ i) := by
  let E := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q))
  let F := blockPair A B
  let G := blockPair C D
  let M := sylvesterDifference C D
  let N := sylvesterDifference (A+C) (B+D)
  let X := sylvesterRect (p := p) (q := q) u
  let Y := sylvesterRect (p := p) (q := q) (N⁻¹*(M*u))
  let K := skewMix X
  let L := skewMix Y
  let hF : F.IsHermitian := blockPair_isHermitian hA hB
  let hG : G.IsHermitian := blockPair_isHermitian hC hD
  have hK := skewMix_conjTranspose X
  have hL := skewMix_conjTranspose Y
  obtain ⟨hFirst, P₁, P₂, hP₁, hP₂, hSecond, hTr⟩ :=
    compensated_mixed_coefficients hA hB hC hD hN u
  change matrixCommutator K G-matrixCommutator L (blockPair (A+C) (B+D)) = 0 at hFirst
  change ((1/2 : ℝ) • matrixCommutator K (matrixCommutator K G) -
    matrixCommutator L (matrixCommutator K G) +
    (1/2 : ℝ) • matrixCommutator L (matrixCommutator L (blockPair (A+C) (B+D)))) =
    blockPair P₁ P₂ at hSecond
  rw [hv] at hTr
  have hSum : F+G = blockPair (A+C) (B+D) := blockPair_add A C B D
  let C₁ (t : ℝ) := A+C+t^2 • P₁
  let C₂ (t : ℝ) := B+D+t^2 • P₂
  let hC₁ (t : ℝ) : (C₁ t).IsHermitian := (hA.add hC).add (hP₁.smul (IsSelfAdjoint.all (t^2)))
  let hC₂ (t : ℝ) : (C₂ t).IsHermitian := (hB.add hD).add (hP₂.smul (IsSelfAdjoint.all (t^2)))
  let O (t : ℝ) := Matrix.reindex E E (compensatedRotationCurve F G K L t)
  let P (t : ℝ) := Matrix.reindex E E (blockPair (C₁ t) (C₂ t))
  let hO (t : ℝ) : (O t).IsHermitian :=
    (compensatedRotationCurve_isHermitian hF hG hK hL t).submatrix E.symm
  let hP (t : ℝ) : (P t).IsHermitian := (blockPair_isHermitian (hC₁ t) (hC₂ t)).submatrix E.symm
  let σ (t : ℝ) := sortedSpectrum (hO t)
  have hContinuous : Continuous σ :=
    continuous_sortedSpectrum_compensatedRotationCurve E hF hG hK hL
  have hσ₀ : σ 0 = γ := by
    change sortedSpectrum (hO 0) = γ
    exact (sortedSpectrum_congr
      (congrArg (Matrix.reindex E E) (compensatedRotationCurve_zero F G K L)) _ _).trans hγSpec
  have hσReal (t : ℝ) : HermitianSpectra α β (σ t) := by
    have h := hermitianSpectra_compensatedRotationCurve E hF hG hK hL t
    rw [hαSpec, hβSpec] at h
    exact h
  refine ⟨σ, hContinuous, hσ₀, hσReal, ?_⟩
  have hSmall : (fun t ↦ O t-P t) =o[𝓝 0] (fun t : ℝ ↦ t^2) := by
    have h := matrix_reindex_isLittleO E (compensated_exp_conjugation_sub_quadratic_isLittleO F G K L)
    refine h.congr_left fun t ↦ ?_
    change Matrix.reindex E E (compensatedRotationCurve F G K L t -
      (F+G+t • (matrixCommutator K G-matrixCommutator L (F+G)) +
        t^2 • ((1/2 : ℝ) • matrixCommutator K (matrixCommutator K G) -
          matrixCommutator L (matrixCommutator K G) +
          (1/2 : ℝ) • matrixCommutator L (matrixCommutator L (F+G))))) = O t-P t
    rw [hSum, hFirst, hSecond, smul_zero, add_zero, blockPair_smul, blockPair_add]
    rfl
  have hC₁c : Continuous C₁ := continuous_const.add ((continuous_id.pow 2).smul continuous_const)
  have hC₂c : Continuous C₂ := continuous_const.add ((continuous_id.pow 2).smul continuous_const)
  have hC₁0 : C₁ 0 = A+C := by simp [C₁]
  have hC₂0 : C₂ 0 = B+D := by simp [C₂]
  have hLeft₀ : sortedSpectrum (hC₁ 0) = fun i ↦ γ (e (.inl i)) :=
    (sortedSpectrum_congr hC₁0 _ _).trans hLeft
  have hRight₀ : sortedSpectrum (hC₂ 0) = fun i ↦ γ (e (.inr i)) :=
    (sortedSpectrum_congr hC₂0 _ _).trans hRight
  have hSimple : StrictAnti (interleaveSpectra e (sortedSpectrum (hC₁ 0)) (sortedSpectrum (hC₂ 0))) := by
    rw [interleaveSpectra_eq_of_parts e hLeft₀ hRight₀]
    exact hγ
  have hApprox := eventually_sum_sortedSpectrum_blockDirectSum_left e hC₁ hC₂
    hC₁c.continuousAt hC₂c.continuousAt hSimple
  let I := interleavedLeftSlots e
  have hPTr : ∀ᶠ t in 𝓝 0, (∑ i ∈ I, sortedSpectrum (hP t) i) = (C₁ t).trace.re := hApprox
  have hBaseEq : P 0 = O 0 := by
    change Matrix.reindex E E (blockPair (C₁ 0) (C₂ 0)) =
      Matrix.reindex E E (compensatedRotationCurve F G K L 0)
    rw [hC₁0, hC₂0, compensatedRotationCurve_zero, hSum]
  have hP₀ : sortedSpectrum (hP 0) = γ :=
    (sortedSpectrum_congr hBaseEq (hP 0) (hO 0)).trans hσ₀
  have hTr₀ : ∑ i ∈ I, γ i = (A+C).trace.re := by
    have he := hPTr.self_of_nhds
    rwa [hP₀, hC₁0] at he
  apply eventually_partialSpectrum_sign_of_quadratic hO hP I (neg_ne_zero.mpr hv₀) hSmall
  filter_upwards [hPTr] with t ht
  rw [ht, hTr₀]
  change ((A+C+t^2 • P₁).trace).re = _
  rw [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.smul_re, hTr]
  rfl

/-- Opposite signs of the Schur form give opposite motions of any
separated ordered output block, without changing either input spectrum. -/
theorem hermitianSpectra_cross_block_of_schur_signs
    {A C : Square p} {B D : Square q}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hC : C.IsHermitian) (hD : D.IsHermitian)
    {α β γ : Fin (p+q) → ℝ} (hγ : StrictAnti γ)
    (e : Fin p ⊕ Fin q ≃ Fin (p+q))
    (hαSpec : sortedSpectrum ((blockPair_isHermitian hA hB).submatrix finSumFinEquiv.symm) = α)
    (hβSpec : sortedSpectrum ((blockPair_isHermitian hC hD).submatrix finSumFinEquiv.symm) = β)
    (hγSpec : sortedSpectrum (((blockPair_isHermitian hA hB).add
      (blockPair_isHermitian hC hD)).submatrix finSumFinEquiv.symm) = γ)
    (hLeft : sortedSpectrum (hA.add hC) = fun i ↦ γ (e (.inl i)))
    (hRight : sortedSpectrum (hB.add hD) = fun i ↦ γ (e (.inr i)))
    (hN : IsUnit (sylvesterDifference (A+C) (B+D)).det)
    (u v : Matrix (Fin (p*q)) (Fin 1) ℂ)
    (hu : 0 < ((uᴴ*(sylvesterDifference C D - sylvesterDifference C D *
      (sylvesterDifference (A+C) (B+D))⁻¹*sylvesterDifference C D)*u) 0 0).re)
    (hv : ((vᴴ*(sylvesterDifference C D - sylvesterDifference C D *
      (sylvesterDifference (A+C) (B+D))⁻¹*sylvesterDifference C D)*v) 0 0).re < 0) :
    let I := interleavedLeftSlots e
    ∀ V ∈ 𝓝 γ,
      (∃ δ ∈ V, (∑ k ∈ I, γ k) < (∑ k ∈ I, δ k) ∧ HermitianSpectra α β δ) ∧
      (∃ δ ∈ V, (∑ k ∈ I, δ k) < (∑ k ∈ I, γ k) ∧ HermitianSpectra α β δ) := by
  obtain ⟨σ, hσ, hσ₀, hσReal, hσSign⟩ :=
    separated_direction_curve hA hB hC hD hγ e hαSpec hβSpec hγSpec hLeft hRight hN v rfl hv.ne
  obtain ⟨τ, hτ, hτ₀, hτReal, hτSign⟩ :=
    separated_direction_curve hA hB hC hD hγ e hαSpec hβSpec hγSpec hLeft hRight hN u rfl hu.ne'
  dsimp only
  intro V hV
  have hσIn : ∀ᶠ t in 𝓝[>] (0 : ℝ), σ t ∈ V := by
    have ht := hσ.continuousAt (x := 0)
    rw [ContinuousAt, hσ₀] at ht
    exact (ht.mono_left nhdsWithin_le_nhds) hV
  have hτIn : ∀ᶠ t in 𝓝[>] (0 : ℝ), τ t ∈ V := by
    have ht := hτ.continuousAt (x := 0)
    rw [ContinuousAt, hτ₀] at ht
    exact (ht.mono_left nhdsWithin_le_nhds) hV
  obtain ⟨t, htV, htSign⟩ := (hσIn.and hσSign).exists
  obtain ⟨s, hsV, hsSign⟩ := (hτIn.and hτSign).exists
  refine ⟨⟨σ t, htV, ?_, hσReal t⟩, ⟨τ s, hsV, ?_, hτReal s⟩⟩
  · exact sub_pos.mp (pos_of_mul_pos_right htSign (neg_pos.mpr hv).le)
  · rcases mul_pos_iff.mp hsSign with h | h
    · exact ((neg_neg_of_pos hu).not_gt h.1).elim
    · exact sub_neg.mp h.2

end QtSelection.LR.Horn
