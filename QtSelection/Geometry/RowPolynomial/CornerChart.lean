import QtSelection.Geometry.RowPolynomial.TangentChart

/-!
# Corner-direction points of the row chart

The readings of a degree `(−1,0)` tangent vector deform only the
coefficients next to the leading row coefficients. An explicit family of
monic row polynomials realizes each such tangent vector.
-/

noncomputable section

namespace QtSelection.Geometry.RowPolynomials

open MonomialTangent Polynomial TrivSqZeroExt

variable {R : Type*} [CommRing R]

private def cornerRowPolynomial : ℕ → R → Polynomial (DualNumber R)
  | 0, _ => 1
  | n + 1, r => X ^ n * (X - C (inr r))

private theorem cornerRowPolynomial_monic (d : ℕ) (r : R) :
    (cornerRowPolynomial d r).Monic := by
  cases d
  · exact monic_one
  · exact (monic_X.pow _).mul (monic_X_sub_C _)

private theorem cornerRowPolynomial_map_residue (d : ℕ) (r : R) :
    (cornerRowPolynomial d r).map dualResidue = X ^ d := by
  cases d <;> simp [cornerRowPolynomial, dualResidue, pow_succ]

private theorem cornerRowPolynomial_coeff_snd (d : ℕ) (r : R) (a : ℕ) :
    ((cornerRowPolynomial d r).coeff a).snd = if 0 < d ∧ a = d - 1 then -r else 0 := by
  cases d with
  | zero =>
      simp only [cornerRowPolynomial, coeff_one, not_lt_zero, false_and, ite_false]
      split <;> simp
  | succ n =>
      have hm : (X ^ n * (X - C (inr r)) : Polynomial (DualNumber R)) =
          X ^ (n + 1) - C (inr r) * X ^ n := by rw [pow_succ]; ring
      rw [cornerRowPolynomial, hm, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow]
      simp only [Nat.succ_pos, Nat.succ_sub_one, true_and, snd_sub]
      split_ifs <;> simp_all

private theorem cornerRowPolynomial_mul_succ (m n : ℕ) (r s : R) :
    cornerRowPolynomial (m + 1) r * cornerRowPolynomial (n + 1) s =
      cornerRowPolynomial (m + n + 2) (r + s) := by
  change (X ^ m * (X - C (inr r))) * (X ^ n * (X - C (inr s))) =
    X ^ (m + n + 1) * (X - C (inr (r + s)))
  have hz : (C (inr r) : Polynomial (DualNumber R)) * C (inr s) = 0 := by
    rw [← map_mul, inr_mul_inr, map_zero]
  rw [inr_add, map_add, pow_succ, pow_add X m n]
  calc
    _ = ((X ^ m * X ^ n) * X) * (X - (C (inr r) + C (inr s))) +
        (X ^ m * X ^ n) * (C (inr r) * C (inr s)) := by ring
    _ = _ := by rw [hz, mul_zero, add_zero]

private theorem cornerRowPolynomial_dvd {d e : ℕ} (hle : e ≤ d) {r s : R}
    (heq : e = d → r = s) : cornerRowPolynomial e s ∣ cornerRowPolynomial d r := by
  by_cases h : e = d
  · rw [heq h, h]
  · by_cases hz : e = 0
    · simp [hz, cornerRowPolynomial]
    · have hd : e < d := lt_of_le_of_ne hle h
      obtain ⟨m, hm⟩ : ∃ m : ℕ, e = m + 1 := ⟨e-1, by omega⟩
      obtain ⟨n, hn⟩ : ∃ n : ℕ, d = m + n + 2 := ⟨d-e-1, by omega⟩
      refine ⟨cornerRowPolynomial (n + 1) (r - s), ?_⟩
      rw [hm, hn, cornerRowPolynomial_mul_succ, add_comm s, sub_add_cancel]

private theorem reading_eq_zero_of_rowLen_eq_zero (μ : YoungDiagram)
    (f : readingSubmodule R μ 1 0) {i : ℕ} (h : μ.rowLen i = 0) : f.val i = 0 :=
  reading_zero_off_eligible R f (fun hi ↦ by have hlen := hi.1; omega)

/-- Construct the row chart of the monomial fibre from its corner readings. -/
def ofCornerReadings (μ : YoungDiagram) (f : readingSubmodule R μ 1 0) :
    RowPolynomials (DualNumber R) (μ.colLen 0) where
  polynomial i := cornerRowPolynomial (μ.rowLen i) (f.val i)
  monic i := cornerRowPolynomial_monic _ _
  adjacent_dvd i := by
    apply cornerRowPolynomial_dvd (μ.rowLen_anti i (i + 1) (Nat.le_succ i))
    intro he
    by_cases h : μ.rowLen i = 0
    · rw [reading_eq_zero_of_rowLen_eq_zero μ f h,
        reading_eq_zero_of_rowLen_eq_zero μ f (he.trans h)]
    · apply reading_eq_next R f
      change 1 ≤ μ.rowLen i ∧ μ.rowLen i - 1 < μ.rowLen (i + 1)
      omega
  tail_eq_one i hi := by
    have hz : μ.rowLen i = 0 := by
      by_contra h
      exact (Nat.not_lt_of_ge hi) ((rowLen_pos_iff_lt_height μ i).mp (Nat.pos_of_ne_zero h))
    simp [hz, cornerRowPolynomial]

@[simp] theorem ofCornerReadings_map_residue (μ : YoungDiagram)
    (f : readingSubmodule R μ 1 0) (i : ℕ) :
    ((ofCornerReadings μ f).polynomial i).map dualResidue = X ^ μ.rowLen i :=
  cornerRowPolynomial_map_residue _ _

@[simp] theorem tangentReading_ofCornerReadings [Nontrivial R] (μ : YoungDiagram)
    (f : readingSubmodule R μ 1 0) (i : ℕ) :
    tangentReading ((ofCornerReadings μ f).polynomial i) = f.val i := by
  let D := ofCornerReadings μ f
  have hd : (D.polynomial i).natDegree = μ.rowLen i :=
    natDegree_eq_of_reduction (D.monic i) (ofCornerReadings_map_residue μ f i)
  by_cases hz : μ.rowLen i = 0
  · rw [tangentReading_eq_zero_of_natDegree_zero (hd.trans hz),
      reading_eq_zero_of_rowLen_eq_zero μ f hz]
  · have hp : 0 < (D.polynomial i).natDegree := by omega
    have hp' : 0 < μ.rowLen i := Nat.pos_of_ne_zero hz
    rw [tangentReading_of_natDegree_pos hp, hd]
    change -((cornerRowPolynomial (μ.rowLen i) (f.val i)).coeff (μ.rowLen i - 1)).snd = f.val i
    rw [cornerRowPolynomial_coeff_snd]
    simp [hp']

private theorem tangentHom_ofCornerReadings_mem_cornerSector (μ : YoungDiagram)
    (f : readingSubmodule R μ 1 0) :
    (ofCornerReadings μ f).tangentHom (ofCornerReadings_map_residue μ f) ∈ lowerSector R μ 1 0 := by
  apply tangentHom_mem_cornerSector
  intro i a ha
  change ((cornerRowPolynomial (μ.rowLen i) (f.val i)).coeff a).snd = 0
  rw [cornerRowPolynomial_coeff_snd]
  simp [ha]

/-- The explicit row chart realizes the corner tangent vector determined by its readings. -/
theorem tangentHom_ofCornerReadings [IsDomain R] (μ : YoungDiagram)
    (f : readingSubmodule R μ 1 0) :
    (ofCornerReadings μ f).tangentHom (ofCornerReadings_map_residue μ f) =
      ((lowerSectorEquivReadings R μ 1 0).symm f).val := by
  let D := ofCornerReadings μ f
  let φ : lowerSector R μ 1 0 :=
    ⟨D.tangentHom (ofCornerReadings_map_residue μ f),
      tangentHom_ofCornerReadings_mem_cornerSector μ f⟩
  have h : lowerSectorEquivReadings R μ 1 0 φ = f := by
    apply Subtype.ext
    funext i
    change rowReading R μ 1 0 (D.tangentHom (ofCornerReadings_map_residue μ f)) i = f.val i
    rw [rowReading_tangentHom, tangentReading_ofCornerReadings]
  have hh := (LinearEquiv.eq_symm_apply _).mpr h
  exact congrArg Subtype.val hh

end QtSelection.Geometry.RowPolynomials
