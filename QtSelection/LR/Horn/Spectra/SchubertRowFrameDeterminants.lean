import QtSelection.LR.Horn.Spectra.SchubertDisjointIntervals

/-!
# The augmented determinants for a row flag meeting

Restrict the excluded rows of the third frame to the interval support,
then append evaluation at one supported coordinate. Invertibility of
this square matrix makes the intersection a line detected by that
coordinate.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Vectors (n : ℕ) := Fin n → ℂ
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

/-- The excluded third-frame rows on `U`, followed by evaluation at `a`. -/
def augmentedRowFrame (U : Finset (Fin n)) (t : Fin n) (hU : U.card = t.val + 1)
    (a : Fin n) (B : Square n) : Square (t.val + 1) :=
  Matrix.of fun i j ↦ Fin.lastCases (if U.orderEmbOfFin hU j = a then 1 else 0)
    (fun k ↦ B (Fin.castLE t.isLt.le k) (U.orderEmbOfFin hU j)) i

private theorem augmentedRowFrame_mulVec_last (U : Finset (Fin n)) (t : Fin n)
    (hU : U.card = t.val + 1) {a : Fin n} (ha : a ∈ U) (B : Square n) (v : Vectors (t.val+1)) :
    (augmentedRowFrame U t hU a B *ᵥ v) (Fin.last t.val) =
      v ((U.orderIsoOfFin hU).symm ⟨a, ha⟩) := by
  let j := (U.orderIsoOfFin hU).symm ⟨a, ha⟩
  have hj : U.orderEmbOfFin hU j = a := congrArg Subtype.val ((U.orderIsoOfFin hU).apply_symm_apply ⟨a, ha⟩)
  simp only [Matrix.mulVec, dotProduct, augmentedRowFrame, Matrix.of_apply, Fin.lastCases_last]
  rw [Fintype.sum_eq_single j (fun k hk ↦ ?_), hj, ite_eq_left rfl, one_mul]
  have hNe : U.orderEmbOfFin hU k ≠ a := fun h ↦ hk ((U.orderEmbOfFin hU).injective (h.trans hj.symm))
  rw [ite_eq_right hNe, zero_mul]

private theorem sum_supported_rows (U : Finset (Fin n)) {m : ℕ} (hU : U.card = m)
    (B : Square n) {w : Vectors n} (hw : w ∈ flagCoordinateSubspace U) (i : Fin n) :
    (∑ j : Fin m, B i (U.orderEmbOfFin hU j) * w (U.orderEmbOfFin hU j)) = (B *ᵥ w) i := by
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (s₁ := U) (s₂ := Finset.univ) (Finset.subset_univ U)
    (fun j _ hj ↦ by rw [(mem_flagCoordinateSubspace _ _).mp hw j hj, mul_zero]),
    ← Finset.sum_coe_sort U]
  exact Equiv.sum_comp (U.orderIsoOfFin hU).toEquiv (fun j ↦ B i j.val * w j.val)

private theorem zero_of_mem_row_meeting_and_vanishes (U : Finset (Fin n)) (t : Fin n)
    (hU : U.card = t.val + 1) {a : Fin n} (ha : a ∈ U) (B : Square n)
    (hDet : (augmentedRowFrame U t hU a B).det ≠ 0) {w : Vectors n}
    (hw : w ∈ (flagCoordinateSubspace (Finset.Ici t)).comap B.mulVecLin ⊓ flagCoordinateSubspace U)
    (haZero : w a = 0) : w = 0 := by
  let v : Vectors (t.val+1) := fun j ↦ w (U.orderEmbOfFin hU j)
  have hProd : augmentedRowFrame U t hU a B *ᵥ v = 0 := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [augmentedRowFrame_mulVec_last U t hU ha]
      change w (U.orderEmbOfFin hU ((U.orderIsoOfFin hU).symm ⟨a, ha⟩)) = 0
      rw [show U.orderEmbOfFin hU ((U.orderIsoOfFin hU).symm ⟨a, ha⟩) = a from
        congrArg Subtype.val ((U.orderIsoOfFin hU).apply_symm_apply ⟨a, ha⟩)]
      exact haZero
    · simp only [Matrix.mulVec, dotProduct, augmentedRowFrame, Matrix.of_apply, Fin.lastCases_castSucc]
      change (∑ k, B (Fin.castLE t.isLt.le j) (U.orderEmbOfFin hU k) * w (U.orderEmbOfFin hU k)) = 0
      rw [sum_supported_rows U hU B hw.2]
      exact (mem_flagCoordinateSubspace _ _).mp hw.1 _ (by
        simp only [Finset.mem_Ici, not_le]
        exact j.isLt)
  have hv : v = 0 := Matrix.mulVec_injective_of_det_ne_zero hDet (hProd.trans (Matrix.mulVec_zero _).symm)
  funext j
  by_cases hj : j ∈ U
  · let k := (U.orderIsoOfFin hU).symm ⟨j, hj⟩
    have hk : U.orderEmbOfFin hU k = j := congrArg Subtype.val ((U.orderIsoOfFin hU).apply_symm_apply ⟨j, hj⟩)
    simpa only [v, hk, Pi.zero_apply] using congrFun hv k
  · exact (mem_flagCoordinateSubspace _ _).mp hw.2 j hj

/-- A square augmented minor certifies that a row-flag meeting is a
line. Every coordinate with a nonzero such minor detects that line. -/
theorem exists_row_meeting_line (U : Finset (Fin n)) (t : Fin n) (hU : U.card = t.val + 1)
    (D : Finset (Fin n)) (hD : D.Nonempty) (hDU : D ⊆ U) (B : Square n)
    (hDet : ∀ a ∈ D, (augmentedRowFrame U t hU a B).det ≠ 0) :
    let H := (flagCoordinateSubspace (Finset.Ici t)).comap B.mulVecLin
    ∃ w : Vectors n, w ≠ 0 ∧ H ⊓ flagCoordinateSubspace U = ℂ ∙ w ∧ ∀ a ∈ D, w a ≠ 0 := by
  let H := (flagCoordinateSubspace (Finset.Ici t)).comap B.mulVecLin
  let P := flagCoordinateSubspace U
  let f : P →ₗ[ℂ] (Fin t.val → ℂ) := LinearMap.pi fun j ↦
    (LinearMap.proj (Fin.castLE t.isLt.le j)).comp (B.mulVecLin.comp P.subtype)
  have hKer : 0 < Module.finrank ℂ f.ker := by
    have hR := f.finrank_range_add_finrank_ker
    have hL := Submodule.finrank_le f.range
    change _ + _ = Module.finrank ℂ (flagCoordinateSubspace U) at hR
    rw [finrank_flagCoordinateSubspace, hU] at hR
    rw [Module.finrank_fin_fun] at hL
    omega
  obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := ↥f.ker)).mp hKer
  let w : Vectors n := (v.val : P).val
  have hw : w ≠ 0 := fun h ↦ hv (Subtype.ext (Subtype.ext h))
  have hwP : w ∈ P := v.val.property
  have hwH : w ∈ H := by
    apply (mem_flagCoordinateSubspace _ _).mpr
    intro i hi
    have hi' : i.val < t.val := lt_of_not_ge (fun hh ↦ hi (Finset.mem_Ici.mpr hh))
    have he : (Fin.castLE t.isLt.le (⟨i.val, hi'⟩ : Fin t.val)) = i := Fin.ext rfl
    have hEval := congrFun (LinearMap.mem_ker.mp v.property) (⟨i.val, hi'⟩ : Fin t.val)
    change (B *ᵥ w) (Fin.castLE t.isLt.le (⟨i.val, hi'⟩ : Fin t.val)) = 0 at hEval
    rwa [he] at hEval
  have hW (a : Fin n) (ha : a ∈ D) : w a ≠ 0 := fun haZero ↦ hw
    (zero_of_mem_row_meeting_and_vanishes U t hU (hDU ha) B (hDet a ha) ⟨hwH, hwP⟩ haZero)
  refine ⟨w, hw, ?_, hW⟩
  obtain ⟨a, ha⟩ := hD
  have hwHP : w ∈ H ⊓ P := ⟨hwH, hwP⟩
  apply le_antisymm _ ((Submodule.span_singleton_le_iff_mem w (H ⊓ P)).mpr hwHP)
  intro x hx
  let c := x a / w a
  have hSub : x - c • w ∈ H ⊓ P := (H ⊓ P).sub_mem hx ((H ⊓ P).smul_mem c ⟨hwH, hwP⟩)
  have hAt : (x - c • w) a = 0 := by
    change x a - (x a / w a) * w a = 0
    rw [div_mul_cancel₀ _ (hW a ha), sub_self]
  have hEq := zero_of_mem_row_meeting_and_vanishes U t hU (hDU ha) B (hDet a ha) hSub hAt
  exact Submodule.mem_span_singleton.mpr ⟨c, (sub_eq_zero.mp hEq).symm⟩

/-- An explicit third frame has all its restricted equations equate the
supported coordinates to a single reference coordinate. -/
def rowReferenceFrame (U : Finset (Fin n)) (t : Fin n) (hU : U.card = t.val + 1) : Square n :=
  Matrix.of fun i j ↦ if hi : i.val < t.val then
    (if j = U.orderEmbOfFin hU (Fin.castSucc ⟨i.val, hi⟩) then 1 else 0) -
      (if j = U.orderEmbOfFin hU (Fin.last t.val) then 1 else 0)
    else 0

/-- The explicit third frame supplies a simultaneous nonvanishing witness
for all supported coordinate evaluations. -/
theorem augmentedRowFrame_reference_det_ne_zero (U : Finset (Fin n)) (t : Fin n)
    (hU : U.card = t.val + 1) {a : Fin n} (ha : a ∈ U) :
    (augmentedRowFrame U t hU a (rowReferenceFrame U t hU)).det ≠ 0 := by
  let F := augmentedRowFrame U t hU a (rowReferenceFrame U t hU)
  change F.det ≠ 0
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det F).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  have hEval (v : Vectors (t.val+1)) (i : Fin t.val) :
      (F *ᵥ v) i.castSucc = v i.castSucc - v (Fin.last t.val) := by
    have hEntry (j : Fin (t.val+1)) :
        rowReferenceFrame U t hU (Fin.castLE t.isLt.le i) (U.orderEmbOfFin hU j) =
          (if j = i.castSucc then 1 else 0) - (if j = Fin.last t.val then 1 else 0) := by
      simp only [rowReferenceFrame, Matrix.of_apply, Fin.val_castLE, dite_eq_left i.isLt,
        (U.orderEmbOfFin hU).injective.eq_iff]
    simp only [F, Matrix.mulVec, dotProduct, augmentedRowFrame, Matrix.of_apply, Fin.lastCases_castSucc, hEntry]
    simp [sub_mul, Finset.sum_sub_distrib]
  intro v w he
  have hDiff : F *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub, he, sub_self]
  have hConst (j : Fin (t.val+1)) : (v - w) j = (v - w) (Fin.last t.val) := by
    refine Fin.lastCases rfl (fun i ↦ ?_) j
    have h := congrFun hDiff i.castSucc
    rw [hEval] at h
    exact sub_eq_zero.mp h
  have hZero := congrFun hDiff (Fin.last t.val)
  change (augmentedRowFrame U t hU a (rowReferenceFrame U t hU) *ᵥ (v - w)) (Fin.last t.val) = 0 at hZero
  rw [augmentedRowFrame_mulVec_last U t hU ha, hConst] at hZero
  exact sub_eq_zero.mp (funext fun j ↦ (hConst j).trans hZero)

end QtSelection.LR.Horn
