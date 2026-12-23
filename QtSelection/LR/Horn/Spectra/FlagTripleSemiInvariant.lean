import QtSelection.LR.Horn.Spectra.FlagFrameDeterminantDensity
import QtSelection.LR.Horn.Spectra.FlagSemiInvariantDensity
import QtSelection.LR.Horn.Spectra.FlagTripleInversePolynomial
import QtSelection.LR.Horn.Spectra.SpectralBoundaryFlagRealization

/-!
# Semi-invariants from a diagram flag quotient

An equivariant quotient of the two input modules onto the output
module gives a nonzero polynomial with the three boundary weights.
The determinant-twisted inverse formula is enough to check its
covariance on invertible third frames.
-/

noncomputable section

open scoped Matrix TensorProduct

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev Frame (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
private abbrev hr (i : Fin (n+1)) : i.val+1 ≤ n+1 := Nat.succ_le_of_lt i.isLt
private abbrev gaps (D : YoungDiagram) (i : Fin (n+1)) : ℕ := D.rowLen i - D.rowLen (i.val+1)

private theorem exists_pairFrames_eval_ne_zero {D E : YoungDiagram} {hD : D.colLen 0 ≤ n+1}
    {hE : E.colLen 0 ≤ n+1} (f : Module.Dual ℂ (diagramFlagSpace D hD ⊗[ℂ] diagramFlagSpace E hE))
    (hf : f ≠ 0) :
    ∃ (X Y : Frame n), f (diagramFlagFrameVector D hD X ⊗ₜ[ℂ] diagramFlagFrameVector E hE Y) ≠ 0 := by
  by_contra! h
  let S := Set.image2 (fun v w ↦ v ⊗ₜ[ℂ] w)
    (Set.range (diagramFlagFrameVector D hD)) (Set.range (diagramFlagFrameVector E hE))
  have hMap := Submodule.map₂_span_span ℂ (TensorProduct.mk ℂ (diagramFlagSpace D hD) (diagramFlagSpace E hE))
    (Set.range (diagramFlagFrameVector D hD)) (Set.range (diagramFlagFrameVector E hE))
  have hDSpan := span_range_cyclicFlagVector (hr (n := n)) (gaps D)
  have hESpan := span_range_cyclicFlagVector (hr (n := n)) (gaps E)
  change Submodule.span ℂ (Set.range (diagramFlagFrameVector D hD)) = ⊤ at hDSpan
  change Submodule.span ℂ (Set.range (diagramFlagFrameVector E hE)) = ⊤ at hESpan
  rw [hDSpan,hESpan,TensorProduct.map₂_mk_top_top_eq_top] at hMap
  have hSpan : Submodule.span ℂ S = ⊤ := hMap.symm
  have hKer : Submodule.span ℂ S ≤ LinearMap.ker f := Submodule.span_le.mpr (by
    rintro _ ⟨_, ⟨X,rfl⟩, _, ⟨Y,rfl⟩, rfl⟩
    exact LinearMap.mem_ker.mpr (h X Y))
  rw [hSpan] at hKer
  exact hf (LinearMap.ker_eq_top.mp (top_unique hKer))

private theorem reverseUpper_isLower {U : Frame n} (hU : U.IsUpperTriangular) :
    (U.submatrix Fin.rev Fin.rev).IsLowerTriangular := by
  intro i j hij
  exact hU (Fin.rev_lt_rev.mpr hij)

private theorem reversedWeight_product (F : YoungDiagram) (U : Frame n) (hU : U.IsUpperTriangular) :
    (∏ i : Fin (n+1), U i.rev i.rev ^ F.rowLen i) * (∏ i : Fin (n+1), U i i ^ (F.rowLen 0 - F.rowLen i.rev)) =
      U.det^F.rowLen 0 := by
  have hRev : (∏ i : Fin (n+1), U i.rev i.rev ^ F.rowLen i) = ∏ i : Fin (n+1), U i i ^ F.rowLen i.rev :=
    Fintype.prod_equiv Fin.revPerm _ _ (fun i ↦ by simp)
  rw [hRev, ← Finset.prod_mul_distrib, Matrix.det_of_isUpperTriangular hU, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_add, Nat.add_sub_of_le (F.rowLen_anti 0 _ (Nat.zero_le _))]

set_option maxHeartbeats 1200000 in
/-- An equivariant quotient onto the output diagram flag gives a
nonzero semi-invariant at the exact spectral boundary weights. -/
theorem exists_flagSemiInvariant_of_diagramFlagQuotient
    (D E F : YoungDiagram) (hD : D.colLen 0 ≤ n+1) (hE : E.colLen 0 ≤ n+1) (hF : F.colLen 0 ≤ n+1)
    (L : diagramFlagSpace D hD ⊗[ℂ] diagramFlagSpace E hE →ₗ[ℂ] diagramFlagSpace F hF)
    (hSurj : Function.Surjective L)
    (hL : ∀ (G : Frame n) z,
      L (((diagramFlagRepresentation D hD).tprod (diagramFlagRepresentation E hE)) G z) =
        diagramFlagRepresentation F hF G (L z)) :
    ∃ P : MvPolynomial (Fin 3 × Fin (n+1) × Fin (n+1)) ℂ,
      P ≠ 0 ∧ FlagSemiInvariant (spectralBoundaryFlagWeight D E F) P := by
  obtain ⟨P,hP⟩ := exists_flagTriplePolynomial_of_diagramFlagLinearMap D E F hD hE hF L
  let head := diagramFlagHeadEval F hF
  let ρ := diagramFlagRepresentation F hF
  let J := reversalFlagFrame n
  have hDetJ : J.det ≠ 0 := reversalFrame_det_ne_zero n
  have hJ : J*J = 1 := reversalFlagFrame_mul_self n
  let input (X : Fin 3 → Frame n) :=
    diagramFlagFrameVector D hD (X 0) ⊗ₜ[ℂ] diagramFlagFrameVector E hE (X 1)
  let f : Module.Dual ℂ (diagramFlagSpace D hD ⊗[ℂ] diagramFlagSpace E hE) := head.comp L
  have hf : f ≠ 0 := by
    intro hZero
    obtain ⟨z,hz⟩ := hSurj (diagramFlagFrameVector F hF (1 : Frame n))
    have h := LinearMap.congr_fun hZero z
    change head (L z) = 0 at h
    rw [hz, show head = diagramFlagHeadEval F hF from rfl, diagramFlagHeadEval_identity] at h
    exact one_ne_zero h
  obtain ⟨X,Y,hXY⟩ := exists_pairFrames_eval_ne_zero f hf
  have hP₀ : P ≠ 0 := by
    intro hZero
    have h := hP (![X,Y,J] : Fin 3 → Frame n) hDetJ
    change flagFrameEval (![X,Y,J] : Fin 3 → Frame n) P =
      (J*J).det^F.rowLen 0 * head (ρ (J*J)⁻¹ (L (diagramFlagFrameVector D hD X ⊗ₜ[ℂ] diagramFlagFrameVector E hE Y))) at h
    simp only [hJ, Matrix.det_one, one_pow, inv_one, map_one, Module.End.one_apply, one_mul] at h
    change _ = f _ at h
    rw [hZero, show flagFrameEval (![X,Y,J] : Fin 3 → Frame n) 0 = 0 from map_zero (MvPolynomial.eval _)] at h
    exact hXY h.symm
  refine ⟨P,hP₀,flagSemiInvariant_of_invertible_upperTriangular _ P ?_ ?_⟩
  · intro G hG X
    refine eq_of_every_invertible_third_frame ((continuous_flagFrameEval P).comp
      (continuous_pi fun s ↦ continuous_const.mul (continuous_apply s))) (continuous_flagFrameEval P) ?_ X
    intro X hX
    let Z := X 2 * J
    let Z' := (G * X 2) * J
    have hX' : (G * X 2).det ≠ 0 := by rw [Matrix.det_mul,hG,one_mul]; exact hX
    have hDet : Z.det ≠ 0 := by
      change (X 2 * J).det ≠ 0
      rw [Matrix.det_mul]
      exact mul_ne_zero hX hDetJ
    have hZ : Z' = G*Z := Matrix.mul_assoc G (X 2) J
    have hDet' : Z'.det = Z.det := by rw [hZ,Matrix.det_mul,hG,one_mul]
    have hInv : Z'⁻¹ * G = Z⁻¹ := by
      calc
        _ = (Z'⁻¹ * G) * (Z * Z⁻¹) := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hDet), Matrix.mul_one]
        _ = (Z'⁻¹ * Z') * Z⁻¹ := by rw [hZ]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rwa [hDet'])), Matrix.one_mul]
    have hAction : L (input (fun s ↦ G*X s)) = ρ G (L (input X)) := by
      change L (_ ⊗ₜ[ℂ] _) = _
      rw [← diagramFlagFrameVector_left D hD G (X 0), ← diagramFlagFrameVector_left E hE G (X 1),
        ← TensorProduct.map_tmul, ← Representation.tprod_apply, hL]
    change flagFrameEval (fun s ↦ G * X s) P = flagFrameEval X P
    rw [hP (fun s ↦ G * X s) hX', hP X hX]
    change Z'.det^F.rowLen 0 * head (ρ Z'⁻¹ (L (input (fun s ↦ G*X s)))) =
      Z.det^F.rowLen 0 * head (ρ Z⁻¹ (L (input X)))
    rw [hDet', hAction, ← Module.End.mul_apply, ← map_mul, hInv]
  · intro X U hU hUDet
    let c := ∏ s : Fin 3, ∏ i : Fin (n+1), U s i i ^ spectralBoundaryFlagWeight D E F s i
    change flagFrameEval (fun s ↦ X s * U s) P = c * flagFrameEval X P
    apply eq_of_every_invertible_third_frame ((continuous_flagFrameEval P).comp
      (continuous_pi fun s ↦ (continuous_apply s).mul continuous_const))
      ((continuous_flagFrameEval P).const_mul c) _ X
    intro X hX
    let Z := X 2 * J
    let Z' := (X 2 * U 2) * J
    let B := (U 2).submatrix Fin.rev Fin.rev
    let A₀ := ∏ i : Fin (n+1), U 0 i i ^ D.rowLen i
    let A₁ := ∏ i : Fin (n+1), U 1 i i ^ E.rowLen i
    let A₂ := ∏ i : Fin (n+1), U 2 i i ^ (F.rowLen 0 - F.rowLen i.rev)
    let b := ∏ i : Fin (n+1), B i i ^ F.rowLen i
    have hc : c = A₀*A₁*A₂ := by simp [c,A₀,A₁,A₂,Fin.prod_univ_three,spectralBoundaryFlagWeight]
    have hX' : (X 2 * U 2).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hX (hUDet 2)
    have hDet : Z.det ≠ 0 := by
      change (X 2 * J).det ≠ 0
      rw [Matrix.det_mul]
      exact mul_ne_zero hX hDetJ
    have hDet' : Z'.det ≠ 0 := by
      change ((X 2 * U 2) * J).det ≠ 0
      rw [Matrix.det_mul]
      exact mul_ne_zero hX' hDetJ
    have hZ : Z' = Z*B := by
      change (X 2 * U 2) * J = (X 2 * J) * B
      rw [Matrix.mul_assoc, mul_reversalFlagFrame_eq_reverseConj, ← Matrix.mul_assoc]
    have hPow : Z'.det^F.rowLen 0 = Z.det^F.rowLen 0 * (b*A₂) := by
      rw [hZ, Matrix.det_mul, show B.det = (U 2).det from Matrix.det_submatrix_equiv_self Fin.revPerm _, mul_pow]
      exact congrArg (fun v : ℂ ↦ Z.det^F.rowLen 0 * v) (reversedWeight_product F (U 2) (hU 2)).symm
    have hInv : B * Z'⁻¹ = Z⁻¹ := by
      calc
        _ = ((Z⁻¹*Z)*B)*Z'⁻¹ := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDet), Matrix.one_mul]
        _ = Z⁻¹ * (Z' * Z'⁻¹) := by rw [hZ]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hDet'), Matrix.mul_one]
    have hHead : head (ρ Z⁻¹ (L (input X))) = b * head (ρ Z'⁻¹ (L (input X))) := by
      rw [← hInv, map_mul, Module.End.mul_apply]
      exact diagramFlagHeadEval_lower F hF B (reverseUpper_isLower (hU 2)) _
    have hInput : input (fun s ↦ X s * U s) = (A₀*A₁) • input X := by
      change _ ⊗ₜ[ℂ] _ = _
      rw [diagramFlagFrameVector_right D hD _ _ (hU 0), diagramFlagFrameVector_right E hE _ _ (hU 1),
        TensorProduct.smul_tmul_smul]
    change flagFrameEval (fun s ↦ X s * U s) P = c * flagFrameEval X P
    rw [hP (fun s ↦ X s * U s) hX', hP X hX]
    change Z'.det^F.rowLen 0 * head (ρ Z'⁻¹ (L (input (fun s ↦ X s * U s)))) =
      c * (Z.det^F.rowLen 0 * head (ρ Z⁻¹ (L (input X))))
    rw [hInput, map_smul, map_smul, map_smul, smul_eq_mul, hPow, hHead, hc]
    ring

/-- An exact flag representation quotient realizes the integral
Hermitian boundary under its trace identity. -/
theorem hermitianSpectra_of_diagramFlagQuotient
    (D E F : YoungDiagram) (hD : D.colLen 0 ≤ n+1) (hE : E.colLen 0 ≤ n+1) (hF : F.colLen 0 ≤ n+1)
    (hTr : TraceCondition (diagramSpectrum (n := n+1) D) (diagramSpectrum (n := n+1) E)
      (diagramSpectrum (n := n+1) F))
    (L : diagramFlagSpace D hD ⊗[ℂ] diagramFlagSpace E hE →ₗ[ℂ] diagramFlagSpace F hF)
    (hSurj : Function.Surjective L)
    (hL : ∀ (G : Frame n) z,
      L (((diagramFlagRepresentation D hD).tprod (diagramFlagRepresentation E hE)) G z) =
        diagramFlagRepresentation F hF G (L z)) :
    HermitianSpectra (diagramSpectrum (n := n+1) D) (diagramSpectrum E) (diagramSpectrum F) := by
  obtain ⟨P,hP,hSemi⟩ := exists_flagSemiInvariant_of_diagramFlagQuotient D E F hD hE hF L hSurj hL
  exact hermitianSpectra_of_spectralBoundaryFlagSemiInvariant D E F hTr P hP hSemi

end QtSelection.LR.Horn
