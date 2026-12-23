import QtSelection.LR.Horn.Spectra.SpectralNeighborhood

/-!
# An irreducible Hermitian sum for simple input spectra

A unitary acting by the imaginary unit on the constant line produces a
conjugated diagonal matrix with every off-diagonal entry nonzero. Paired
with the other simple diagonal matrix, it has only scalar commutants.
-/

noncomputable section

open scoped Matrix Topology
open Filter

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private def constantProjection (n : ℕ) : Square n :=
  Matrix.of fun _ _ ↦ Complex.ofReal ((n : ℝ)⁻¹)

private theorem constantProjection_sq (hn : 0 < n) :
    constantProjection n * constantProjection n = constantProjection n := by
  ext i j
  simp only [constantProjection, Matrix.mul_apply, Matrix.of_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hCast : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  congr 1
  field_simp

private theorem constantProjection_H (n : ℕ) :
    (constantProjection n)ᴴ = constantProjection n := by
  ext i j
  change star (Complex.ofReal ((n : ℝ)⁻¹)) = Complex.ofReal ((n : ℝ)⁻¹)
  exact Complex.conj_ofReal _

private def η : ℂ := Complex.I - 1

private theorem eta_norm_identity : η + star η + η * star η = 0 := by
  apply Complex.ext <;> norm_num [η, Complex.mul_re, Complex.mul_im]

/-- A unitary that acts by `1 + η` on the constant line and by the
identity on its orthogonal complement. -/
def constantLineUnitary (hn : 0 < n) (η : ℂ)
    (hNorm : η + star η + η * star η = 0) : unitary (Square n) := by
  let U : Square n := 1 + η • constantProjection n
  have h : U * Uᴴ = 1 := by
    have hU : Uᴴ = 1 + star η • constantProjection n := by
      simp [U, Matrix.conjTranspose_smul, constantProjection_H]
    rw [hU]
    change (1 + η • constantProjection n) * (1 + star η • constantProjection n) = _
    rw [Matrix.add_mul, Matrix.mul_add (1 : Square n), Matrix.mul_add (η • constantProjection n)]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      constantProjection_sq hn]
    have hEq : 1 + star η • constantProjection n + (η • constantProjection n +
        (η * star η) • constantProjection n) =
        1 + (η + star η + η * star η) • constantProjection n := by
      simp only [add_smul]
      abel
    rw [mul_comm (star η) η, hEq, hNorm, zero_smul, add_zero]
  exact ⟨U, Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp h, h⟩⟩

theorem constantLineUnitary_apply (hn : 0 < n) (η : ℂ)
    (hNorm : η + star η + η * star η = 0) (i j : Fin n) :
    (constantLineUnitary hn η hNorm).val i j =
      (1 : Square n) i j + η * Complex.ofReal ((n : ℝ)⁻¹) := rfl

private def imaginaryLineUnitary (hn : 0 < n) : unitary (Square n) :=
  constantLineUnitary hn η eta_norm_identity

/-- A unitary perturbation of the identity by one constant matrix. -/
theorem exists_unitary_add_constant (hn : 0 < n) :
    ∃ U : unitary (Square n), ∀ i j : Fin n,
      U.val i j = (1 : Square n) i j + (Complex.I - 1) * Complex.ofReal ((n : ℝ)⁻¹) :=
  ⟨imaginaryLineUnitary hn, fun _ _ ↦ rfl⟩

/-- The imaginary part of the constant-line phase detects any pair of
unequal diagonal entries in the conjugated matrix. -/
theorem offdiag_constantLineUnitary_conjugate_diagonal_nonzero (hn : 0 < n)
    (η : ℂ) (hNorm : η + star η + η * star η = 0) (hEta : η.im ≠ 0)
    {β : Fin n → ℝ} (hβ : Function.Injective β) {i j : Fin n} (hij : i ≠ j) :
    Unitary.conjStarAlgAut ℂ _ (constantLineUnitary hn η hNorm)
      (Matrix.diagonal fun k ↦ (β k : ℂ)) i j ≠ 0 := by
  let P := constantProjection n
  let D := Matrix.diagonal fun k ↦ (β k : ℂ)
  let B := Unitary.conjStarAlgAut ℂ _ (constantLineUnitary hn η hNorm) D
  have he : B = D + η • (P * D) + star η • (D * P) +
      (η * star η) • (P * D * P) := by
    unfold B
    rw [Unitary.conjStarAlgAut_apply]
    change (1 + η • P) * D * (1 + η • P)ᴴ = _
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      constantProjection_H, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (star η) η]
    unfold P
    abel
  have hImD : (D i j).im = 0 := by simp [D, Matrix.diagonal_apply_ne _ hij]
  have hImPDP : ((P * D * P) i j).im = 0 := by
    rw [Matrix.mul_apply, Complex.im_sum]
    apply Finset.sum_eq_zero
    intro k _
    simp [Matrix.mul_diagonal, P, constantProjection, D, Complex.mul_im, Complex.mul_re]
  have hReEta : (η * star η).im = 0 := by
    simp [Complex.mul_im, mul_comm η.im η.re]
  have hPD : (P * D) i j = P i j * (β j : ℂ) := Matrix.mul_diagonal _ _ _ _
  have hDP : (D * P) i j = (β i : ℂ) * P i j := Matrix.diagonal_mul _ _ _ _
  have hEntry : (B i j).im = (n : ℝ)⁻¹ * η.im * (β j - β i) := by
    rw [he]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.add_im,
      hPD, hDP, Complex.mul_im, hImD, hImPDP, hReEta]
    have hPij : P i j = Complex.ofReal ((n : ℝ)⁻¹) := rfl
    rw [hPij]
    simp [Complex.mul_re]
    ring
  intro hz
  change B i j = 0 at hz
  rw [hz, Complex.zero_im] at hEntry
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  exact hij (hβ ((sub_eq_zero.mp ((mul_eq_zero.mp hEntry.symm).resolve_left
    (mul_ne_zero (inv_ne_zero hnR) hEta))).symm))

/-- A simple diagonal summand and a summand whose off-diagonal entries
are all nonzero have no nonzero common traceless Hermitian commutant. -/
theorem diagonal_pair_traceless_commutant_eq_zero_of_offdiag (hn : 0 < n)
    {α : Fin n → ℝ} (hα : Function.Injective α) {B : Square n}
    (hB : ∀ ⦃i j : Fin n⦄, i ≠ j → B i j ≠ 0) :
    ∀ T : tracelessHermitian n,
      Commute T.val (Matrix.diagonal fun i ↦ (α i : ℂ)) → Commute T.val B → T = 0 := by
  intro T hTA hTB
  have ht := (mem_tracelessHermitian.mp T.property).1
  have hTrace := (mem_tracelessHermitian.mp T.property).2
  have hDg : T.val = Matrix.diagonal fun i ↦ T.val i i := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · have h := congrFun (congrFun hTA.eq i) j
      change (T.val * Matrix.diagonal (fun k ↦ (α k : ℂ))) i j =
        (Matrix.diagonal (fun k ↦ (α k : ℂ)) * T.val) i j at h
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (T.val i j)] at h
      have hZero : ((α j : ℂ) - (α i : ℂ)) * T.val i j = 0 := by rw [sub_mul, h, sub_self]
      rw [Matrix.diagonal_apply_ne _ hij]
      exact (mul_eq_zero.mp hZero).resolve_left
        (sub_ne_zero.mpr (fun hEq ↦ hij (hα (Complex.ofReal_injective hEq.symm))))
  have hConst (i j : Fin n) : T.val i i = T.val j j := by
    by_cases hij : i = j
    · subst j
      rfl
    · have hDgB : Commute (Matrix.diagonal fun k ↦ T.val k k) B := by
        rwa [← hDg]
      have h := congrFun (congrFun hDgB.eq i) j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (B i j)] at h
      have hZero : (T.val i i - T.val j j) * B i j = 0 := by rw [sub_mul, h, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_right
        (hB hij))
  let k : Fin n := ⟨0, hn⟩
  have hTconst : T.val = Matrix.diagonal fun _ ↦ T.val k k := by
    calc
      T.val = Matrix.diagonal (fun i ↦ T.val i i) := hDg
      _ = _ := congrArg Matrix.diagonal (funext fun i ↦ hConst i k)
  have hTr0 : T.val.trace = 0 := by
    rw [← trace_eq_ofReal_re_of_isHermitian ht, hTrace, Complex.ofReal_zero]
  rw [hTconst, Matrix.trace_diagonal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hTr0
  have hTkk : T.val k k = 0 := (mul_eq_zero.mp hTr0).resolve_left
    (by exact_mod_cast (Nat.ne_of_gt hn))
  apply Subtype.ext
  rw [hTconst, hTkk]
  exact Matrix.diagonal_zero

end QtSelection.LR.Horn
