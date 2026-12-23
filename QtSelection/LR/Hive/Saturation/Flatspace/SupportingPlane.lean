import QtSelection.LR.Hive.Saturation.Flatspace.Slopes
import QtSelection.LR.Hive.Saturation.Flatspace

/-!
# Comparing labels along paths in the triangular lattice

Diagonal segments followed by coordinate segments compare all labels with
the label at an anchor, when the incident slopes have the corresponding
signs in the four sectors. This comparison will be applied to a hive after
subtracting the affine function of a unit triangle.
-/

namespace QtSelection.LR.Hive.Saturation

private theorem le_anchor_of_slopeBounds (g : ℕ → ℕ → ℝ) {n j₀ i₀ : ℕ}
    (hBase : j₀ ≤ i₀) (hBaseN : i₀ ≤ n)
    (hVp : ∀ j i, j ≤ i → i < n → i₀ ≤ i → i₀ - j₀ ≤ i - j → g j (i+1) ≤ g j i)
    (hVm : ∀ j i, j ≤ i → i < n → i < i₀ → i - j < i₀ - j₀ → g j i ≤ g j (i+1))
    (hHp : ∀ j i, j < i → i ≤ n → j₀ ≤ j → i - j ≤ i₀ - j₀ → g (j+1) i ≤ g j i)
    (hHm : ∀ j i, j < i → i ≤ n → j < j₀ → i₀ - j₀ < i - j → g j i ≤ g (j+1) i)
    (hDp : ∀ j i, j ≤ i → i < n → j₀ ≤ j → i₀ ≤ i → g (j+1) (i+1) ≤ g j i)
    (hDm : ∀ j i, j ≤ i → i < n → j ≤ j₀ → i ≤ i₀ → g j i ≤ g (j+1) (i+1))
    {j i : ℕ} (hTarget : j ≤ i) (hTargetN : i ≤ n) : g j i ≤ g j₀ i₀ := by
  rcases le_total j₀ j with hj | hj <;> rcases le_total i₀ i with hi | hi
  · have hSteps (m : ℕ) (hm : i₀ + m ≤ i) : g (j₀+m) (i₀+m) ≤ g j₀ i₀ := by
      have h := le_of_step_le (fun k ↦ g (j₀+k) (i₀+k)) (Nat.zero_le m) (fun k _ hk ↦ by
        simp only [← Nat.add_assoc]
        exact hDp (j₀+k) (i₀+k) (by omega) (by omega) (by omega) (by omega))
      simpa only [Nat.add_zero] using h
    rcases le_total (j - j₀) (i - i₀) with hGap | hGap
    · let m := j - j₀
      have hD := hSteps m (by dsimp [m]; omega)
      have hJ : j₀ + m = j := by dsimp [m]; omega
      rw [hJ] at hD
      have hV : g j i ≤ g j (i₀ + m) :=
        le_of_step_le (g j) (by dsimp [m]; omega) fun k hk hki ↦
          hVp j k (by dsimp [m] at hk; omega) (by omega) (by omega)
            (by dsimp [m] at hk; omega)
      exact hV.trans hD
    · let m := i - i₀
      have hD := hSteps m (by dsimp [m]; omega)
      have hI : i₀ + m = i := by dsimp [m]; omega
      rw [hI] at hD
      have hH : g j i ≤ g (j₀+m) i :=
        le_of_step_le (fun k ↦ g k i) (by dsimp [m]; omega) fun k hk hkj ↦
          hHp k i (by omega) hTargetN (by omega) (by dsimp [m] at hk; omega)
      exact hH.trans hD
  · have hV : g j₀ i ≤ g j₀ i₀ :=
      le_of_step_le (α := ℝᵒᵈ) (g j₀) hi fun k hk hki ↦
        hVm j₀ k (by omega) (by omega) hki (by omega)
    have hH : g j i ≤ g j₀ i :=
      le_of_step_le (fun k ↦ g k i) hj fun k hk hkj ↦
        hHp k i (by omega) hTargetN hk (by omega)
    exact hH.trans hV
  · have hH : g j i₀ ≤ g j₀ i₀ :=
      le_of_step_le (α := ℝᵒᵈ) (fun k ↦ g k i₀) hj fun k _ hkj ↦
        hHm k i₀ (by omega) hBaseN hkj (by omega)
    have hV : g j i ≤ g j i₀ :=
      le_of_step_le (g j) hi fun k hk hki ↦
        hVp j k (by omega) (by omega) hk (by omega)
    exact hV.trans hH
  · have hSteps (m : ℕ) (hmJ : j+m ≤ j₀) (hmI : i+m ≤ i₀) : g j i ≤ g (j+m) (i+m) := by
      have h := le_of_step_le (α := ℝᵒᵈ) (fun k ↦ g (j+k) (i+k)) (Nat.zero_le m) (fun k _ hk ↦ by
        simp only [← Nat.add_assoc]
        exact hDm (j+k) (i+k) (by omega) (by omega) (by omega) (by omega))
      exact h
    rcases le_total (j₀ - j) (i₀ - i) with hGap | hGap
    · let m := j₀ - j
      have hD := hSteps m (by dsimp [m]; omega) (by dsimp [m]; omega)
      have hJ : j + m = j₀ := by dsimp [m]; omega
      rw [hJ] at hD
      have hV : g j₀ (i + m) ≤ g j₀ i₀ :=
        le_of_step_le (α := ℝᵒᵈ) (g j₀) (by dsimp [m]; omega) fun k hk hki ↦
          hVm j₀ k (by dsimp [m] at hk; omega) (by omega) hki
            (by dsimp [m] at hk; omega)
      exact hD.trans hV
    · let m := i₀ - i
      have hD := hSteps m (by dsimp [m]; omega) (by dsimp [m]; omega)
      have hI : i + m = i₀ := by dsimp [m]; omega
      rw [hI] at hD
      have hH : g (j+m) i₀ ≤ g j₀ i₀ :=
        le_of_step_le (α := ℝᵒᵈ) (fun k ↦ g k i₀) (by dsimp [m]; omega) fun k _ hkj ↦
          hHm k i₀ (by omega) hBaseN hkj (by omega)
      exact hD.trans hH

variable {n : ℕ}

open Measure (valueAt valueAt_chart)

private theorem affineLabel_supports_of_slopes (f : Vertex n → ℝ) (hf : RhombusConcave f)
    (a : AffineLabel) {j₀ i₀ jv ih : ℕ} (hBase : j₀ ≤ i₀) (hN : i₀ < n)
    (hjv : j₀ ≤ jv ∧ jv ≤ j₀ + 1 ∧ jv ≤ i₀)
    (hih : i₀ ≤ ih ∧ ih ≤ i₀ + 1 ∧ j₀ < ih)
    (hV : a.deltaI = verticalSlope f jv i₀) (hH : a.deltaJ = horizontalSlope f j₀ ih)
    (hD : a.deltaI + a.deltaJ = diagonalSlope f j₀ i₀)
    (hAt : a.atVertex (Vertex.chart n j₀ i₀ hBase hN.le) =
      f (Vertex.chart n j₀ i₀ hBase hN.le)) (p : Vertex n) : f p ≤ a.atVertex p := by
  let g (j i : ℕ) := valueAt f j i - (a.deltaJ * j + a.deltaI * i + a.intercept)
  have gV : ∀ j i, j ≤ i → i < n → i₀ ≤ i → i₀ - j₀ ≤ i - j → g j (i+1) ≤ g j i := by
    intro j i hji hin hi hGap
    have hs := verticalSlope_le hf hjv.2.2 hN hji hin hi (by omega)
    rw [← hV, verticalSlope] at hs
    simp only [g, Nat.cast_add, Nat.cast_one]
    linarith only [hs]
  have gV' : ∀ j i, j ≤ i → i < n → i < i₀ → i - j < i₀ - j₀ → g j i ≤ g j (i+1) := by
    intro j i hji hin hi hGap
    have hs := verticalSlope_le hf hji hin hjv.2.2 hN hi.le (by omega)
    rw [← hV, verticalSlope] at hs
    simp only [g, Nat.cast_add, Nat.cast_one]
    linarith only [hs]
  have gH : ∀ j i, j < i → i ≤ n → j₀ ≤ j → i - j ≤ i₀ - j₀ → g (j+1) i ≤ g j i := by
    intro j i hji hin hj hGap
    have hs := horizontalSlope_le hf hih.2.2 (by omega) hji hin hj (by omega)
    rw [← hH, horizontalSlope] at hs
    simp only [g, Nat.cast_add, Nat.cast_one]
    linarith only [hs]
  have gH' : ∀ j i, j < i → i ≤ n → j < j₀ → i₀ - j₀ < i - j → g j i ≤ g (j+1) i := by
    intro j i hji hin hj hGap
    have hs := horizontalSlope_le hf hji hin hih.2.2 (by omega) hj.le (by omega)
    rw [← hH, horizontalSlope] at hs
    simp only [g, Nat.cast_add, Nat.cast_one]
    linarith only [hs]
  have gD : ∀ j i, j ≤ i → i < n → j₀ ≤ j → i₀ ≤ i → g (j+1) (i+1) ≤ g j i := by
    intro j i hji hin hj hi
    have hs := diagonalSlope_le hf hBase hN hji hin hj hi
    rw [← hD, diagonalSlope] at hs
    simp only [g, Nat.cast_add, Nat.cast_one]
    linarith only [hs]
  have gD' : ∀ j i, j ≤ i → i < n → j ≤ j₀ → i ≤ i₀ → g j i ≤ g (j+1) (i+1) := by
    intro j i hji hin hj hi
    have hs := diagonalSlope_le hf hji hin hBase hN hj hi
    rw [← hD, diagonalSlope] at hs
    simp only [g, Nat.cast_add, Nat.cast_one]
    linarith only [hs]
  have hZero : g j₀ i₀ = 0 := by
    unfold g
    rw [valueAt_chart f hBase hN.le]
    exact sub_eq_zero.mpr hAt.symm
  rcases p with ⟨⟨j,i⟩,hji⟩
  have hp : (j : ℕ) ≤ (i : ℕ) := hji
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
  have hv := le_anchor_of_slopeBounds g hBase hN.le gV gV' gH gH' gD gD' hp hi
  rw [hZero] at hv
  unfold g at hv
  rw [valueAt_chart f hp hi] at hv
  exact sub_nonpos.mp hv

/-- Every affine interpolant of a hive unit triangle supports the labeling
from above at every lattice vertex. -/
theorem label_le_triangleAffine {f : Vertex n → ℝ} (hf : RhombusConcave f)
    (t : UnitTriangle n) (p : Vertex n) : f p ≤ (triangleAffine f t).atVertex p := by
  rcases t with ⟨⟨j,i⟩,hji⟩ | ⟨⟨j,i⟩,hji⟩
  · have hj : (j : ℕ) ≤ (i : ℕ) := hji
    have hi : (i : ℕ) < n := i.isLt
    let a := triangleAffine f (.inl ⟨(j,i),hji⟩)
    have hV : a.deltaI = verticalSlope f j i := by
      rw [verticalSlope, valueAt_chart f (j := (j : ℕ)) (i := (i : ℕ)+1) (by omega) (by omega),
        valueAt_chart f hj hi.le]
      rfl
    have hH : a.deltaJ = horizontalSlope f j ((i : ℕ)+1) := by
      rw [horizontalSlope,
        valueAt_chart f (j := (j : ℕ)+1) (i := (i : ℕ)+1) (by omega) (by omega),
        valueAt_chart f (j := (j : ℕ)) (i := (i : ℕ)+1) (by omega) (by omega)]
      rfl
    have hD : a.deltaI + a.deltaJ = diagonalSlope f j i := by
      rw [hV, hH, verticalSlope, horizontalSlope, diagonalSlope]
      abel
    have hAt : a.atVertex (Vertex.chart n j i hj hi.le) = f (Vertex.chart n j i hj hi.le) :=
      triangleAffine_atVertex f (.inl ⟨(j,i),hji⟩) (Finset.mem_insert_self ..)
    exact affineLabel_supports_of_slopes f hf a hj hi ⟨le_rfl, Nat.le_succ _, hj⟩
      ⟨Nat.le_succ _, le_rfl, by omega⟩ hV hH hD hAt p
  · have hj : (j : ℕ) < (i : ℕ) := hji
    have hi : (i : ℕ) < n := i.isLt
    let a := triangleAffine f (.inr ⟨(j,i),hji⟩)
    have hV : a.deltaI = verticalSlope f ((j : ℕ)+1) i := by
      rw [verticalSlope,
        valueAt_chart f (j := (j : ℕ)+1) (i := (i : ℕ)+1) (by omega) (by omega),
        valueAt_chart f (j := (j : ℕ)+1) (i := (i : ℕ)) (by omega) hi.le]
      rfl
    have hH : a.deltaJ = horizontalSlope f j i := by
      rw [horizontalSlope,
        valueAt_chart f (j := (j : ℕ)+1) (i := (i : ℕ)) (by omega) hi.le,
        valueAt_chart f hj.le hi.le]
      rfl
    have hD : a.deltaI + a.deltaJ = diagonalSlope f j i := by
      rw [hV, hH, verticalSlope, horizontalSlope, diagonalSlope]
      abel
    have hAt : a.atVertex (Vertex.chart n j i hj.le hi.le) = f (Vertex.chart n j i hj.le hi.le) :=
      triangleAffine_atVertex f (.inr ⟨(j,i),hji⟩) (Finset.mem_insert_self ..)
    exact affineLabel_supports_of_slopes f hf a hj.le hi ⟨Nat.le_succ _, le_rfl, by omega⟩
      ⟨le_rfl, Nat.le_succ _, hj⟩ hV hH hD hAt p

end QtSelection.LR.Hive.Saturation
