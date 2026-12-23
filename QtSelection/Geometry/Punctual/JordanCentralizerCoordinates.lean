import QtSelection.Geometry.Punctual.JordanCentralizer

/-!
# Affine coordinates for the Jordan centralizer

The free coordinates are the allowed entries in the first column of each
source block. Opposite Jordan shifts determine all remaining entries.
-/

namespace QtSelection.Geometry.Punctual

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : Type*} [CommSemiring K]

/-- The first-column entries allowed by the zero condition at the end of
each source chain. The indices are target block, source block, and position. -/
abbrev JordanCoordinate (s : ι → ℕ) :=
  Σ i : ι, Σ j : ι, {e : Fin (s i) // s i ≤ s j + e.val}

/-- The algebra of all matrices commuting with the given Jordan shift. -/
def jordanCentralizer (K : Type*) [CommSemiring K] (s : ι → ℕ) :
    Subalgebra K (Matrix (JordanCell s) (JordanCell s) K) :=
  Subalgebra.centralizer K {jordanShift s}

theorem mem_jordanCentralizer_iff {s : ι → ℕ} {A : Matrix (JordanCell s) (JordanCell s) K} :
    A ∈ jordanCentralizer K s ↔ Commute (jordanShift s) A := by
  rw [jordanCentralizer, Subalgebra.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff]
  exact ⟨fun h ↦ h _ rfl, fun h g hg ↦ hg.symm ▸ h.eq⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Recover a commuting matrix from its free first-column coordinates. -/
def jordanMatrixOfCoordinates {s : ι → ℕ} (c : JordanCoordinate s → K) :
    Matrix (JordanCell s) (JordanCell s) K := fun a b ↦
  if h : b.2.val ≤ a.2.val ∧ s a.1 + b.2.val ≤ s b.1 + a.2.val then
    c ⟨a.1, b.1, ⟨⟨a.2.val - b.2.val, by have := a.2.isLt; omega⟩, by
      change s a.1 ≤ s b.1 + (a.2.val - b.2.val)
      omega⟩⟩
  else 0

omit [Fintype ι] [DecidableEq ι] in
private theorem jordanEntry_ofCoordinates {s : ι → ℕ} (c : JordanCoordinate s → K)
    {i j : ι} {e d : ℕ} (he : e < s i) (hd : d < s j) :
    jordanEntry s (jordanMatrixOfCoordinates c) i e j d =
      if h : d ≤ e ∧ s i + d ≤ s j + e then
        c ⟨i, j, ⟨⟨e - d, by omega⟩, by change s i ≤ s j + (e - d); omega⟩⟩
      else 0 := by
  simp only [jordanEntry, he, hd, dite_eq_left]
  rfl

/-- Arbitrary values of the free entries give a matrix commuting with the shift. -/
theorem jordanMatrixOfCoordinates_commute {s : ι → ℕ} (c : JordanCoordinate s → K) :
    Commute (jordanShift s) (jordanMatrixOfCoordinates c) := by
  show jordanShift s * jordanMatrixOfCoordinates c = jordanMatrixOfCoordinates c * jordanShift s
  ext a b : 1
  rw [jordanShift_mul_entry, mul_jordanShift_entry]
  let i := a.1
  let j := b.1
  let e := a.2.val
  let d := b.2.val
  have he : e < s i := a.2.isLt
  have hd : d < s j := b.2.isLt
  change (if e = 0 then 0 else jordanEntry s (jordanMatrixOfCoordinates c) i (e - 1) j d) =
    jordanEntry s (jordanMatrixOfCoordinates c) i e j (d + 1)
  by_cases he₀ : e = 0
  · rw [ite_eq_left he₀]
    by_cases hd' : d + 1 < s j
    · rw [jordanEntry_ofCoordinates c he hd', dite_eq_right (by omega)]
    · simp [jordanEntry, he, hd']
  · rw [ite_eq_right he₀, jordanEntry_ofCoordinates c (by omega) hd]
    by_cases hd' : d + 1 < s j
    · rw [jordanEntry_ofCoordinates c he hd']
      by_cases hp : d ≤ e - 1 ∧ s i + d ≤ s j + (e - 1)
      · have hp' : d + 1 ≤ e ∧ s i + (d + 1) ≤ s j + e := by omega
        rw [dite_eq_left hp, dite_eq_left hp']
        apply congrArg c
        apply congrArg (Sigma.mk i)
        apply congrArg (Sigma.mk j)
        apply Subtype.ext
        apply Fin.ext
        change e - 1 - d = e - (d + 1)
        omega
      · have hp' : ¬ (d + 1 ≤ e ∧ s i + (d + 1) ≤ s j + e) := by omega
        rw [dite_eq_right hp, dite_eq_right hp']
    · have hp : ¬ (d ≤ e - 1 ∧ s i + d ≤ s j + (e - 1)) := by omega
      rw [dite_eq_right hp]
      simp [jordanEntry, he, hd']

omit [Fintype ι] [DecidableEq ι] in
/-- Read the allowed first-column entries of a matrix. -/
def jordanCoordinatesOfMatrix {s : ι → ℕ} (A : Matrix (JordanCell s) (JordanCell s) K)
    (c : JordanCoordinate s) : K :=
  jordanEntry s A c.1 c.2.2.val.val c.2.1 0

private theorem jordanMatrixOfCoordinates_coordinatesOf_commute {s : ι → ℕ}
    (A : Matrix (JordanCell s) (JordanCell s) K) (hA : Commute (jordanShift s) A) :
    jordanMatrixOfCoordinates (jordanCoordinatesOfMatrix A) = A := by
  ext a b : 1
  by_cases h : b.2.val ≤ a.2.val ∧ s a.1 + b.2.val ≤ s b.1 + a.2.val
  · rw [← jordanEntry_inRange s A a b, jordanEntry_eq_firstColumn A hA a.2.isLt b.2.isLt.le,
      ite_eq_left h.1]
    exact dite_eq_left h
  · rw [show jordanMatrixOfCoordinates (jordanCoordinatesOfMatrix A) a b = 0 from dite_eq_right h]
    by_contra hne
    exact h (jordanEntry_support A hA a b (Ne.symm hne))

omit [Fintype ι] [DecidableEq ι] in
private theorem jordanCoordinatesOfMatrix_matrixOf {s : ι → ℕ} (c : JordanCoordinate s → K) :
    jordanCoordinatesOfMatrix (jordanMatrixOfCoordinates c) = c := by
  funext x
  rcases x with ⟨i, j, e⟩
  let d := e.val.val
  have hd : d < s i := e.val.isLt
  have hs : s i ≤ s j + d := e.property
  have hj : 0 < s j := by omega
  change jordanEntry s (jordanMatrixOfCoordinates c) i d j 0 = c ⟨i, j, e⟩
  rw [jordanEntry_ofCoordinates c hd hj, dite_eq_left (show 0 ≤ d ∧ s i + 0 ≤ s j + d by omega)]
  congr 2

/-- The Jordan centralizer is a free module on its allowed first-column entries. -/
def jordanCentralizerCoordinateEquiv (K : Type*) [CommSemiring K] (s : ι → ℕ) :
    jordanCentralizer K s ≃ₗ[K] (JordanCoordinate s → K) where
  toFun A := jordanCoordinatesOfMatrix A.val
  invFun c := ⟨jordanMatrixOfCoordinates c,
    mem_jordanCentralizer_iff.mpr (jordanMatrixOfCoordinates_commute c)⟩
  left_inv A := Subtype.ext (jordanMatrixOfCoordinates_coordinatesOf_commute A.val
    (mem_jordanCentralizer_iff.mp A.property))
  right_inv := jordanCoordinatesOfMatrix_matrixOf
  map_add' A B := by
    funext c
    have hd := c.2.2.val.isLt
    have hs := c.2.2.property
    have hj : 0 < s c.2.1 := by omega
    change jordanCoordinatesOfMatrix (A + B).val c =
      jordanCoordinatesOfMatrix A.val c + jordanCoordinatesOfMatrix B.val c
    simp only [jordanCoordinatesOfMatrix, jordanEntry, hd, hj, dite_eq_left, Subalgebra.coe_add,
      Matrix.add_apply]
  map_smul' k A := by
    funext c
    have hd := c.2.2.val.isLt
    have hs := c.2.2.property
    have hj : 0 < s c.2.1 := by omega
    change jordanCoordinatesOfMatrix (k • A).val c = k * jordanCoordinatesOfMatrix A.val c
    simp only [jordanCoordinatesOfMatrix, jordanEntry, hd, hj, dite_eq_left, Subalgebra.coe_smul,
      Matrix.smul_apply, smul_eq_mul]

/-- The top block reads precisely the position-zero first-column coordinates
for the two chains of equal positive length. -/
theorem jordanTopBlock_eq_coordinate {s : ι → ℕ} (A : jordanCentralizer K s)
    (k : ℕ) (hk : 0 < k) (i j : JordanMultiplicity s k) :
    jordanTopBlock A.val k i j = jordanCentralizerCoordinateEquiv K s A
      ⟨i.val, j.val, ⟨⟨0, i.property.symm ▸ hk⟩,
        by simpa only [i.property, j.property, Nat.add_zero] using le_rfl (a := k)⟩⟩ := rfl

end QtSelection.Geometry.Punctual
