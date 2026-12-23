import QtSelection.Geometry.Character.KoszulTrace

/-!
# Alternating exterior traces in a relabelled coordinate basis
-/

noncomputable section

namespace QtSelection.Geometry.Character

variable {K I A : Type*} [CommRing K] [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

omit [DecidableEq I] in
private theorem exteriorTrace_toLin_det_aux [LinearOrder I] (d : DecidableEq I) (M : Matrix I I K) :
    let _ : DecidableEq I := d
    (∑ p ∈ Finset.range (Fintype.card I + 1), (-1 : K) ^ p * LinearMap.trace K (⋀[K]^p (I → K))
      (exteriorPower.map p (Matrix.toLin (Pi.basisFun K I) (Pi.basisFun K I) M))) = (1 - M).det := by
  have hd : d = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  subst d
  dsimp only
  rw [alternating_exteriorTrace_eq_det (Pi.basisFun K I), LinearMap.toMatrix_toLin]

private theorem exteriorTrace_toLin_det (M : Matrix I I K) :
    (∑ p ∈ Finset.range (Fintype.card I + 1), (-1 : K) ^ p * LinearMap.trace K (⋀[K]^p (I → K))
      (exteriorPower.map p (Matrix.toLin (Pi.basisFun K I) (Pi.basisFun K I) M))) = (1 - M).det := by
  let e := Fintype.equivFin I
  let d := (inferInstance : DecidableEq I)
  let _ : LinearOrder I := LinearOrder.lift' e e.injective
  exact exteriorTrace_toLin_det_aux d M

/-- A simultaneous relabelling of the two indices of the equation matrix
preserves the alternating exterior trace. -/
theorem alternating_exteriorTrace_matrix_reindex (e : I ≃ A) (M : Matrix I I K) :
    (∑ p ∈ Finset.range (Fintype.card I + 1), (-1 : K) ^ p * LinearMap.trace K (⋀[K]^p (I → K))
      (exteriorPower.map p (Matrix.toLin (Pi.basisFun K I) (Pi.basisFun K I) M))) =
    ∑ p ∈ Finset.range (Fintype.card A + 1), (-1 : K) ^ p * LinearMap.trace K (⋀[K]^p (A → K))
      (exteriorPower.map p (Matrix.toLin (Pi.basisFun K A) (Pi.basisFun K A) (Matrix.reindex e e M))) := by
  rw [exteriorTrace_toLin_det, exteriorTrace_toLin_det]
  let f := Matrix.reindexAlgEquiv K K e
  change (1 - M).det = (1 - f M).det
  rw [← map_one f, ← map_sub f, Matrix.det_reindexAlgEquiv]

omit [Fintype A] in
/-- The equation matrix with a common permutation on two axes becomes
the two weighted permutation blocks after relabelling. -/
theorem weightedPermutationMatrix_reindex (e : I ≃ A ⊕ A) (q : Equiv.Perm I) (p : Equiv.Perm A)
    (h : e.permCongr q = Equiv.Perm.sumCongr p p) (w : I → K) (a b : K)
    (ha : ∀ i : A, w (e.symm (.inl i)) = a) (hb : ∀ i : A, w (e.symm (.inr i)) = b) :
    Matrix.reindex e e (Matrix.diagonal w * (q⁻¹).permMatrix K) =
      Matrix.fromBlocks (a • (p⁻¹).permMatrix K) 0 0 (b • (p⁻¹).permMatrix K) := by
  have hinv : e.permCongr q⁻¹ = Equiv.Perm.sumCongr p⁻¹ p⁻¹ := by
    change e.permCongrHom q⁻¹ = _
    rw [map_inv, show e.permCongrHom q = Equiv.Perm.sumCongr p p from h, Equiv.Perm.sumCongr_inv]
  have hq (i : A ⊕ A) : q⁻¹ (e.symm i) = e.symm (Equiv.Perm.sumCongr p⁻¹ p⁻¹ i) := by
    apply e.injective
    simpa only [Equiv.permCongr_apply, Equiv.apply_symm_apply] using DFunLike.congr_fun hinv i
  ext i j
  cases i <;> cases j <;> simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_mul,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hq, ha, hb, Matrix.smul_apply, smul_eq_mul]

/-- The alternating exterior trace of the weighted matrix in the geometric
coordinate ordering equals the same trace in the two axis blocks. -/
theorem alternating_exteriorTrace_weightedPermutation_reindex
    (e : I ≃ A ⊕ A) (q : Equiv.Perm I) (p : Equiv.Perm A)
    (h : e.permCongr q = Equiv.Perm.sumCongr p p) (w : I → K) (a b : K)
    (ha : ∀ i : A, w (e.symm (.inl i)) = a) (hb : ∀ i : A, w (e.symm (.inr i)) = b) :
    (∑ r ∈ Finset.range (Fintype.card I + 1), (-1 : K) ^ r * LinearMap.trace K (⋀[K]^r (I → K))
      (exteriorPower.map r (Matrix.toLin (Pi.basisFun K I) (Pi.basisFun K I)
        (Matrix.diagonal w * (q⁻¹).permMatrix K)))) =
    ∑ r ∈ Finset.range (Fintype.card (A ⊕ A) + 1), (-1 : K) ^ r * LinearMap.trace K (⋀[K]^r (A ⊕ A → K))
      (exteriorPower.map r (permutationCoordinateMap p⁻¹ a b)) := by
  rw [alternating_exteriorTrace_matrix_reindex e, weightedPermutationMatrix_reindex e q p h w a b ha hb]
  rfl

end QtSelection.Geometry.Character
