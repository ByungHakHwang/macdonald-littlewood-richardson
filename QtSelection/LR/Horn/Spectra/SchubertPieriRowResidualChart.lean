import QtSelection.LR.Horn.Spectra.SchubertRowHeadIncidence
import QtSelection.LR.Horn.Spectra.SchubertRowResidualPolynomial

/-!
# The residual equations in a row incidence chart

The omitted rows of the row frame applied to the normalized plane
columns give a rectangular matrix. Its nonzero kernel cuts out the
weak row incidence. An invertible square block eliminates all but the
last column, so the condition becomes a vector of Schur equations.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p m d a : ℕ}

/-- The omitted coordinates for a head subspace. -/
abbrev PieriOmittedRow (n a : ℕ) := {i : Fin n // i ∉ spectralPrefix n a}

/-- The omitted rows of the plane coordinates, after clearing the
determinant of the frame in which the plane columns are normalized. -/
def pieriRowCutMatrix {R : Type*} [CommRing R]
    (e : Fin m ⊕ Fin d ≃ PieriOmittedRow n a) (c : Fin m ⊕ Unit ≃ Fin p)
    (F G : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) :
    Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Unit) R :=
  (G * F.adjugate * B).submatrix (Subtype.val ∘ e) c

/-- The polynomial chart equations after eliminating the invertible block. -/
def pieriRowCutResidual {R : Type*} [CommRing R]
    (M : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Unit) R) : Fin d → R :=
  rowResidualColumn M.toBlocks₁₁ (M.toBlocks₁₂ · ()) M.toBlocks₂₁ (M.toBlocks₂₂ · ())

private theorem mulVec_unit_column {k : Type*} [Field k] {ι : Type*}
    (B : Matrix ι Unit k) (w : Unit → k) :
    B *ᵥ w = w () • (B · ()) := by
  funext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- An invertible upper block makes the vector residual equivalent to
existence of a nonzero vector annihilated by the full matrix. -/
theorem exists_ne_zero_mulVec_eq_zero_iff_pieriRowCutResidual {k : Type*} [Field k]
    (M : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Unit) k) (hM : M.toBlocks₁₁.det ≠ 0) :
    (∃ x : Fin m ⊕ Unit → k, x ≠ 0 ∧ M *ᵥ x = 0) ↔ pieriRowCutResidual M = 0 := by
  have hBlock (x : Fin m ⊕ Unit → k) :
      M *ᵥ x = Sum.elim
        (M.toBlocks₁₁ *ᵥ (x ∘ Sum.inl) + x (.inr ()) • (M.toBlocks₁₂ · ()))
        (M.toBlocks₂₁ *ᵥ (x ∘ Sum.inl) + x (.inr ()) • (M.toBlocks₂₂ · ())) := by
    rw [← Matrix.fromBlocks_toBlocks M, Matrix.fromBlocks_mulVec,
      mulVec_unit_column, mulVec_unit_column]
    simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂, Function.comp_apply]
  have hZero (x : Fin m ⊕ Unit → k) : x = 0 ↔ (x ∘ Sum.inl, x (.inr ())) = (0 : (Fin m → k) × k) := by
    constructor
    · rintro rfl
      rfl
    · intro hx
      funext i
      rcases i with i | ⟨⟩
      · exact congrFun (congrArg Prod.fst hx) i
      · exact congrArg Prod.snd hx
  rw [pieriRowCutResidual, ← exists_ne_zero_rowKernel_iff_residualColumn_eq_zero _ hM]
  constructor
  · rintro ⟨x, hx, hKer⟩
    rw [hBlock] at hKer
    exact ⟨(x ∘ Sum.inl, x (.inr ())), fun h ↦ hx ((hZero x).mpr h),
      funext (fun i ↦ congrFun hKer (.inl i)), funext (fun i ↦ congrFun hKer (.inr i))⟩
  · rintro ⟨z, hz, hA, hC⟩
    let x : Fin m ⊕ Unit → k := Sum.elim z.1 (fun _ ↦ z.2)
    refine ⟨x, fun hx ↦ hz ((hZero x).mp hx), ?_⟩
    rw [hBlock]
    funext i
    rcases i with i | i
    · exact congrFun hA i
    · exact congrFun hC i

private theorem pieriRowCutMatrix_mulVec_eq_zero_iff
    (e : Fin m ⊕ Fin d ≃ PieriOmittedRow n a) (c : Fin m ⊕ Unit ≃ Fin p)
    (F G : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin p) ℂ)
    (x : Fin m ⊕ Unit → ℂ) :
    pieriRowCutMatrix e c F G B *ᵥ x = 0 ↔
      (G * F.adjugate * B) *ᵥ (x ∘ c.symm) ∈ coordinateHead n a := by
  rw [pieriRowCutMatrix, Matrix.submatrix_mulVec_equiv, coordinateHead, mem_flagCoordinateSubspace]
  constructor
  · intro h i hi
    have he := congrFun h (e.symm ⟨i, hi⟩)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, Pi.zero_apply] using he
  · intro h
    funext i
    exact h (e i).val (e i).property

/-- The omitted row matrix has nonzero kernel exactly when the plane
meets the required head subspace in the row frame. -/
theorem exists_ne_zero_pieriRowCutMatrix_mulVec_eq_zero_iff
    (e : Fin m ⊕ Fin d ≃ PieriOmittedRow n a) (c : Fin m ⊕ Unit ≃ Fin p)
    (F G : Matrix (Fin n) (Fin n) ℂ) (hF : F.det ≠ 0)
    (B : Matrix (Fin n) (Fin p) ℂ) (hB : Function.Injective B.mulVecLin)
    (W : Submodule ℂ (Fin n → ℂ)) (hW : B.mulVecLin.range = W.map F.mulVecLin) :
    (∃ x : Fin m ⊕ Unit → ℂ, x ≠ 0 ∧ pieriRowCutMatrix e c F G B *ᵥ x = 0) ↔
      W ⊓ (coordinateHead n a).comap G.mulVecLin ≠ ⊥ := by
  have hMembership (u : Fin p → ℂ) (w : Fin n → ℂ) (hw : F.mulVecLin w = B.mulVecLin u) :
      (G * F.adjugate * B) *ᵥ u ∈ coordinateHead n a ↔
        w ∈ (coordinateHead n a).comap G.mulVecLin := by
    have hMul : (G * F.adjugate * B) *ᵥ u = F.det • (G *ᵥ w) := by
      rw [← Matrix.mulVec_mulVec]
      change (G * F.adjugate) *ᵥ B.mulVecLin u = _
      rw [← hw, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]
    rw [hMul, (coordinateHead n a).smul_mem_iff hF]
    rfl
  have hFunZero (x : Fin m ⊕ Unit → ℂ) : x ∘ c.symm = 0 ↔ x = 0 := by
    constructor
    · intro h
      funext j
      have hj := congrFun h (c j)
      simpa only [Function.comp_apply, Equiv.symm_apply_apply, Pi.zero_apply] using hj
    · rintro rfl
      rfl
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x, hx, hKer⟩
    let u := x ∘ c.symm
    have hIm : B.mulVecLin u ∈ W.map F.mulVecLin := hW ▸ LinearMap.mem_range_self B.mulVecLin u
    obtain ⟨w, hwW, hw⟩ := hIm
    refine ⟨w, ⟨hwW, (hMembership u w hw).mp ((pieriRowCutMatrix_mulVec_eq_zero_iff e c F G B x).mp hKer)⟩, ?_⟩
    intro hw₀
    apply hx ((hFunZero x).mp (hB ?_))
    simpa only [hw₀, map_zero] using hw.symm
  · rintro ⟨w, hw, hw₀⟩
    have hIm : F.mulVecLin w ∈ B.mulVecLin.range := hW.symm ▸ ⟨w, hw.1, rfl⟩
    obtain ⟨u, hu⟩ := hIm
    let x := u ∘ c
    have hU : x ∘ c.symm = u := funext (fun i ↦ by simp [x])
    refine ⟨x, ?_, (pieriRowCutMatrix_mulVec_eq_zero_iff e c F G B x).mpr ?_⟩
    · intro hx
      apply hw₀ (Matrix.mulVec_injective_of_det_ne_zero hF ?_)
      have hu₀ : u = 0 := hU.symm.trans ((hFunZero x).mpr hx)
      simpa only [hu₀, map_zero, Matrix.mulVecLin_apply, Matrix.mulVec_zero] using hu.symm
    · rw [hU]
      exact (hMembership u w hu.symm).mpr hw.2

/-- The wider row Schubert condition becomes a vector of polynomial
residual equations on an invertible block chart. -/
theorem rowHeadIncidence_iff_pieriRowCutResidual (hp : p ≤ n) (hp₀ : 0 < p)
    (R : SchubertLabel n p) (hR : R.val = rowShape d)
    (e : Fin m ⊕ Fin d ≃ PieriOmittedRow n (n-p+1-d)) (c : Fin m ⊕ Unit ≃ Fin p)
    (F G : Matrix (Fin n) (Fin n) ℂ) (hF : F.det ≠ 0) (hG : G.det ≠ 0)
    (B : Matrix (Fin n) (Fin p) ℂ) (hB : Function.Injective B.mulVecLin)
    (W : Submodule ℂ (Fin n → ℂ)) (hW : Module.finrank ℂ W = p)
    (hRange : B.mulVecLin.range = W.map F.mulVecLin)
    (hBlock : (pieriRowCutMatrix e c F G B).toBlocks₁₁.det ≠ 0) :
    (∀ k ≤ n, (schubertLabelSlots hp (schubertLabelDual hp R) ∩ spectralPrefix n k).card ≤
      Module.finrank ℂ ↥(W ⊓ (coordinateHead n k).comap G.mulVecLin)) ↔
    pieriRowCutResidual (pieriRowCutMatrix e c F G B) = 0 :=
  (rowHeadIncidence_iff hp hp₀ R hR W hW G hG).trans
    ((exists_ne_zero_pieriRowCutMatrix_mulVec_eq_zero_iff e c F G hF B hB W hRange).symm.trans
      (exists_ne_zero_mulVec_eq_zero_iff_pieriRowCutResidual _ hBlock))

end QtSelection.LR.Horn
