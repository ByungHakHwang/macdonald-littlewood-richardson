import QtSelection.LR.Horn.Spectra.SchubertGenericFiniteness
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Moving row incidence in the central Chevalley coordinates

A fixed change of frame identifies the central row kernel with the
omitted coordinates of the central second flag. The adjugate of the
moving second frame transports the row equation polynomially, with
identity gauge at the central pair.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Vectors (n : ℕ) := Fin n → ℂ

variable {n p : ℕ}

/-- A polynomial in the moving frames, normalized to the identity at
the invertible central pair. -/
def schubertChevalleyRowGauge (B₀ G₀ B G : Square n) : Square n :=
  B₀.det⁻¹ • (((B₀ * G₀⁻¹) * G) * B.adjugate)

theorem schubertChevalleyRowGauge_central (B₀ G₀ : Square n) (hB₀ : B₀.det ≠ 0) (hG₀ : G₀.det ≠ 0) :
    schubertChevalleyRowGauge B₀ G₀ B₀ G₀ = 1 := by
  rw [schubertChevalleyRowGauge, Matrix.nonsing_inv_mul_cancel_right G₀ B₀ (isUnit_iff_ne_zero.mpr hG₀),
    Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hB₀, one_smul]

private theorem analyticAt_matrixMulEntry {E ι κ ι' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype κ] {A : E → Matrix ι κ ℂ} {B : E → Matrix κ ι' ℂ} {x : E}
    (hA : ∀ i j, AnalyticAt ℂ (fun z ↦ A z i j) x) (hB : ∀ i j, AnalyticAt ℂ (fun z ↦ B z i j) x)
    (i : ι) (j : ι') : AnalyticAt ℂ (fun z ↦ (A z * B z) i j) x := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ (fun a _ ↦ (hA i a).mul (hB a j))

/-- Analytic families of moving frames give an analytic row gauge
entrywise, including where a moving frame loses rank. -/
theorem analyticAt_schubertChevalleyRowGauge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B₀ G₀ : Square n) (B G : E → Square n) (y : E)
    (hB : ∀ i j, AnalyticAt ℂ (fun z ↦ B z i j) y)
    (hG : ∀ i j, AnalyticAt ℂ (fun z ↦ G z i j) y) (i j : Fin n) :
    AnalyticAt ℂ (fun z ↦ schubertChevalleyRowGauge B₀ G₀ (B z) (G z) i j) y := by
  have hAdj (a b : Fin n) : AnalyticAt ℂ (fun z ↦ (B z).adjugate a b) y := by
    simp only [Matrix.adjugate_apply, Matrix.det_apply']
    apply Finset.analyticAt_fun_sum
    intro e _
    apply analyticAt_const.mul
    apply Finset.analyticAt_fun_prod
    intro k _
    simp only [Matrix.updateRow_apply]
    split
    · exact analyticAt_const
    · exact hB (e k) k
  have hPG (a b : Fin n) : AnalyticAt ℂ (fun z ↦ ((B₀ * G₀⁻¹) * G z) a b) y :=
    analyticAt_matrixMulEntry (A := fun _ ↦ B₀ * G₀⁻¹) (fun _ _ ↦ analyticAt_const) hG a b
  simp only [schubertChevalleyRowGauge, Matrix.smul_apply, smul_eq_mul]
  exact analyticAt_const.mul (analyticAt_matrixMulEntry hPG hAdj i j)

private theorem schubertChevalleyRowGauge_mulVec_mem_iff (B₀ G₀ B G : Square n)
    (hB₀ : B₀.det ≠ 0) (hG₀ : G₀.det ≠ 0) (hB : B.det ≠ 0) (S : Finset (Fin n))
    (hSpecial : (coordinateHead n (n-p)).comap G₀.mulVecLin =
      (flagCoordinateSubspace Sᶜ).comap B₀.mulVecLin) (v : Vectors n) :
    (schubertChevalleyRowGauge B₀ G₀ B G * B) *ᵥ v ∈ flagCoordinateSubspace Sᶜ ↔
      v ∈ (coordinateHead n (n-p)).comap G.mulVecLin := by
  have hScale : B₀.det⁻¹ * B.det ≠ 0 := mul_ne_zero (inv_ne_zero hB₀) hB
  have hProduct : schubertChevalleyRowGauge B₀ G₀ B G * B =
      (B₀.det⁻¹ * B.det) • ((B₀ * G₀⁻¹) * G) := by
    rw [schubertChevalleyRowGauge, Matrix.smul_mul, Matrix.mul_assoc ((B₀ * G₀⁻¹) * G),
      Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have hU := Iff.of_eq (congrArg
    (fun U : Submodule ℂ (Vectors n) ↦ G₀⁻¹ *ᵥ (G *ᵥ v) ∈ U) hSpecial)
  change G₀ *ᵥ (G₀⁻¹ *ᵥ (G *ᵥ v)) ∈ coordinateHead n (n-p) ↔
    B₀ *ᵥ (G₀⁻¹ *ᵥ (G *ᵥ v)) ∈ flagCoordinateSubspace Sᶜ at hU
  rw [Matrix.mulVec_mulVec (G *ᵥ v) G₀ G₀⁻¹, Matrix.mul_nonsing_inv G₀ (isUnit_iff_ne_zero.mpr hG₀),
    Matrix.one_mulVec, Matrix.mulVec_mulVec v G₀⁻¹ G, Matrix.mulVec_mulVec v B₀ (G₀⁻¹ * G),
    ← Matrix.mul_assoc] at hU
  change _ ↔ G *ᵥ v ∈ coordinateHead n (n-p)
  rw [hProduct, Matrix.smul_mulVec, hU]
  constructor
  · intro h
    have hInv := (flagCoordinateSubspace Sᶜ).smul_mem (B₀.det⁻¹ * B.det)⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ hScale, one_smul] at hInv
  · exact (flagCoordinateSubspace Sᶜ).smul_mem _

private theorem submatrix_mulVec_eq_zero_iff_of_image (s : Fin p → Fin n) (S : Finset (Fin n))
    (hs : Finset.univ.image s = S) (M : Matrix (Fin n) (Fin p) ℂ) (u : Vectors p) :
    (M.submatrix s id) *ᵥ u = 0 ↔ M *ᵥ u ∈ flagCoordinateSubspace Sᶜ := by
  rw [mem_flagCoordinateSubspace]
  constructor
  · intro h i hi
    have hiS : i ∈ S := Finset.notMem_compl.mp hi
    rw [← hs, Finset.mem_image] at hiS
    obtain ⟨j, _, rfl⟩ := hiS
    exact congrFun h j
  · intro h
    funext j
    change (M *ᵥ u) (s j) = 0
    apply h
    apply Finset.notMem_compl.mpr
    rw [← hs]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩

/-- In normalized plane coordinates the moving row incidence is exactly
the vanishing of a single determinant. -/
theorem det_submatrix_schubertChevalleyRowGauge_eq_zero_iff (B₀ G₀ B G : Square n)
    (hB₀ : B₀.det ≠ 0) (hG₀ : G₀.det ≠ 0) (hB : B.det ≠ 0) (S : Finset (Fin n))
    (hSpecial : (coordinateHead n (n-p)).comap G₀.mulVecLin =
      (flagCoordinateSubspace Sᶜ).comap B₀.mulVecLin)
    (s : Fin p → Fin n) (hs : Finset.univ.image s = S) (t : Fin p → Fin n)
    (A : Matrix (Fin n) (Fin p) ℂ) (hNorm : A.submatrix t id = 1)
    (W : Submodule ℂ (Vectors n)) (hRange : A.mulVecLin.range = W.map B.mulVecLin) :
    ((schubertChevalleyRowGauge B₀ G₀ B G * A).submatrix s id).det = 0 ↔
      W ⊓ (coordinateHead n (n-p)).comap G.mulVecLin ≠ ⊥ := by
  let R := schubertChevalleyRowGauge B₀ G₀ B G
  have hA (u : Vectors p) (hu : A *ᵥ u = 0) : u = 0 := by
    have he : (A.submatrix t id) *ᵥ u = 0 := funext (fun j ↦ congrFun hu (t j))
    rwa [hNorm, Matrix.one_mulVec] at he
  have hV (u : Vectors p) (v : Vectors n) (hv : B.mulVecLin v = A.mulVecLin u) :
      ((R * A).submatrix s id) *ᵥ u = 0 ↔ v ∈ (coordinateHead n (n-p)).comap G.mulVecLin := by
    rw [submatrix_mulVec_eq_zero_iff_of_image s S hs]
    change B *ᵥ v = A *ᵥ u at hv
    rw [← Matrix.mulVec_mulVec, ← hv, Matrix.mulVec_mulVec]
    exact schubertChevalleyRowGauge_mulVec_mem_iff B₀ G₀ B G hB₀ hG₀ hB S hSpecial v
  change ((R * A).submatrix s id).det = 0 ↔ _
  rw [← Matrix.exists_mulVec_eq_zero_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨u, hu, hz⟩
    have hAu : A.mulVecLin u ∈ W.map B.mulVecLin :=
      hRange ▸ LinearMap.mem_range_self A.mulVecLin u
    obtain ⟨v, hv, he⟩ := hAu
    refine ⟨v, ⟨hv, (hV u v he).mp hz⟩, ?_⟩
    intro hv₀
    apply hu (hA u ?_)
    simpa only [hv₀, map_zero, Matrix.mulVecLin_apply] using he.symm
  · rintro ⟨v, hv, hv₀⟩
    have hAv : B.mulVecLin v ∈ A.mulVecLin.range := hRange.symm ▸ ⟨v, hv.1, rfl⟩
    obtain ⟨u, hu⟩ := hAv
    refine ⟨u, ?_, (hV u v hu.symm).mpr hv.2⟩
    intro hu₀
    apply hv₀
    apply Matrix.mulVec_injective_of_det_ne_zero hB
    change B.mulVecLin v = B.mulVecLin 0
    simpa only [hu₀, map_zero] using hu.symm

end QtSelection.LR.Horn
