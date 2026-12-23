import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A polynomial numerator for an inverse minor

Replace the chosen columns of a square matrix by standard basis
columns. The determinant is its determinant times the corresponding
minor of the inverse. This gives the numerator with the signs already
fixed by the order of the two column lists.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {m k R : Type*}

/-- Replace column `e a` by the coordinate vector indexed by `f a`.
The other columns retain their original entries. -/
def replaceMinorColumns [DecidableEq m] [Zero R] [One R] (e : k ↪ m) (f : k → m)
    (G : Matrix m m R) : Matrix m m R := by
  classical
  exact Matrix.of fun i j ↦
    if h : ∃ a, e a = j then (if i = f (Classical.choose h) then 1 else 0) else G i j

@[simp] theorem replaceMinorColumns_apply_selected [DecidableEq m] [Zero R] [One R]
    (e : k ↪ m) (f : k → m) (G : Matrix m m R) (i : m) (a : k) :
    replaceMinorColumns e f G i (e a) = if i = f a then 1 else 0 := by
  classical
  simp [replaceMinorColumns]

theorem replaceMinorColumns_apply_other [DecidableEq m] [Zero R] [One R]
    (e : k ↪ m) (f : k → m) (G : Matrix m m R) (i j : m) (h : j ∉ Set.range e) :
    replaceMinorColumns e f G i j = G i j := by
  classical
  have h' : ¬ ∃ a, e a = j := h
  simp [replaceMinorColumns, h']

/-- Replacing columns commutes with a ring homomorphism. -/
theorem mapMatrix_replaceMinorColumns {S : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R] [NonAssocSemiring S]
    (g : R →+* S) (e : k ↪ m) (f : k → m) (G : Matrix m m R) :
    g.mapMatrix (replaceMinorColumns e f G) = replaceMinorColumns e f (g.mapMatrix G) := by
  classical
  ext i j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨a,rfl⟩ := hj
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, replaceMinorColumns_apply_selected, replaceMinorColumns_apply_selected]
    split <;> simp
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, replaceMinorColumns_apply_other e f _ _ _ hj]

/-- An inverse minor needs only one determinant in the denominator.
The same numerator formula covers empty and full minors. -/
theorem det_mul_inverseMinor_eq_det_replaceMinorColumns
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Field R]
    (e : k ↪ m) (f : k → m) (G : Matrix m m R) (hG : G.det ≠ 0) :
    G.det * ((G⁻¹).submatrix e f).det = (replaceMinorColumns e f G).det := by
  classical
  let H := G⁻¹ * replaceMinorColumns e f G
  have hSelected (i : m) (a : k) : H i (e a) = G⁻¹ i (f a) := by
    simp [H, Matrix.mul_apply]
  have hOther (i j : m) (hj : j ∉ Set.range e) : H i j = (1 : Matrix m m R) i j := by
    have hEntry : H i j = (G⁻¹ * G) i j := by
      simp only [H, Matrix.mul_apply, replaceMinorColumns_apply_other e f G _ _ hj]
    simpa only [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG)] using hEntry
  let T := {i : m // i ∉ Set.range e}
  let E : k ⊕ T ≃ m :=
    ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl T)).trans
      (Equiv.sumCompl (fun i : m ↦ i ∈ Set.range e))
  have hLeft (a : k) : E (.inl a) = e a := rfl
  have hRight (a : T) : E (.inr a) = a.val := rfl
  let C := Matrix.of fun (i : T) (j : k) ↦ G⁻¹ i.val (f j)
  have hBlocks : H.submatrix E E = Matrix.fromBlocks ((G⁻¹).submatrix e f) 0 C 1 := by
    ext i j
    rcases i with a|a <;> rcases j with b|b
    · exact hSelected (e a) b
    · change H (E (.inl a)) (E (.inr b)) = 0
      rw [hLeft, hRight, hOther _ _ b.property]
      exact Matrix.one_apply_ne (fun h ↦ b.property ⟨a,h⟩)
    · exact hSelected a.val b
    · change H (E (.inr a)) (E (.inr b)) = (1 : Matrix T T R) a b
      rw [hRight, hRight, hOther _ _ b.property]
      rw [Matrix.one_apply, Matrix.one_apply]
      simp only [Subtype.coe_inj]
  have hDet : H.det = ((G⁻¹).submatrix e f).det := by
    rw [← Matrix.det_submatrix_equiv_self E H, hBlocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  calc
    G.det * ((G⁻¹).submatrix e f).det = G.det * H.det := by rw [hDet]
    _ = (G * H).det := (Matrix.det_mul _ _).symm
    _ = (replaceMinorColumns e f G).det := by
      rw [show G * H = G * (G⁻¹ * replaceMinorColumns e f G) from rfl,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG), Matrix.one_mul]

end QtSelection.LR.Horn
