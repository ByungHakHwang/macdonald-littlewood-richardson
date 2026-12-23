import QtSelection.ContentRule.RowSumsDegeneration
import QtSelection.ContentRule.GraphTangents
import QtSelection.Geometry.RowPolynomial.TangentChart
import QtSelection.Geometry.MonomialTangent.HorizontalReading

/-!
# The row spaces of a row sum contain the sums of those of the summands

The intersection of the row space `W_{j₁}` of `U` and the row space `W_{j₂}` of `V` lies in the row
space `W_{j₁ + j₂}` of the row sum of `U` and `V`. The first-order parts
`-v_i x ^ (u_i - j₁) (x - 1) ^ (v_i - j₂) y ^ (i + l)` are compatible with multiples of the given
tangent vectors by units, and their top parts have the readings `v_i`.
-/

noncomputable section

namespace QtSelection.ContentRule

open Module MvPolynomial Geometry Geometry.MonomialTangent Geometry.Replication RowPolynomials
  QtSelection.DualPolynomial

local notation "P" => MvPolynomial (Fin 2) ℂ

section RowPoly

/-- The polynomial `f(x) y ^ k`. -/
def rowPoly (k : ℕ) (f : Polynomial ℂ) : P := Polynomial.aeval (X 0) f * X 1 ^ k

theorem planeEquiv_aeval (f : Polynomial ℂ) :
    planeEquiv ℂ (Polynomial.aeval (X 0) f) = Polynomial.C f := by
  rw [← Polynomial.aeval_algHom_apply, planeEquiv_X_zero]
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul]

theorem planeEquiv_rowPoly (k : ℕ) (f : Polynomial ℂ) :
    planeEquiv ℂ (rowPoly k f) = Polynomial.monomial k f := by
  rw [rowPoly, map_mul, map_pow, planeEquiv_aeval, planeEquiv_X_one,
    Polynomial.C_mul_X_pow_eq_monomial]

private theorem coeff_rowPoly (k : ℕ) (f : Polynomial ℂ) (d : Fin 2 →₀ ℕ) :
    (rowPoly k f).coeff d = if d 1 = k then f.coeff (d 0) else 0 := by
  have hd : d = cellExponent (d 1, d 0) := by
    ext a
    fin_cases a <;> simp
  rw [hd, ← planeEquiv_coeff_cellExponent, planeEquiv_rowPoly, Polynomial.coeff_monomial]
  simp only [cellExponent_one, cellExponent_zero]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)

theorem rowPoly_add (k : ℕ) (f g : Polynomial ℂ) :
    rowPoly k (f + g) = rowPoly k f + rowPoly k g := by
  simp [rowPoly, add_mul]

private theorem rowPoly_neg (k : ℕ) (f : Polynomial ℂ) : rowPoly k (-f) = -rowPoly k f := by
  simp [rowPoly]

private theorem aeval_mul_rowPoly (k : ℕ) (f g : Polynomial ℂ) :
    Polynomial.aeval (X 0) g * rowPoly k f = rowPoly k (g * f) := by
  simp [rowPoly, mul_assoc]

private theorem rowPoly_mem_diagramIdeal_iff (μ : YoungDiagram) (k : ℕ) (f : Polynomial ℂ) :
    rowPoly k f ∈ diagramIdeal ℂ μ ↔ Polynomial.X ^ μ.rowLen k ∣ f := by
  rw [← planeIdeal_atCentre_zero, mem_planeIdeal_iff, planeEquiv_rowPoly]
  constructor
  · intro h
    simpa using h k
  · intro h k'
    rw [Polynomial.coeff_monomial]
    split_ifs with hk
    · subst hk
      simpa using h
    · exact dvd_zero _

private theorem xAffine_aeval (a b : ℂ) (ha : a ≠ 0) (f : Polynomial ℂ) :
    xAffine a b ha (Polynomial.aeval (X 0) f) =
      Polynomial.aeval (X 0) (f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)) := by
  rw [← Polynomial.aeval_algHom_apply, Polynomial.aeval_comp]
  congr 1
  simp

private theorem xAffine_rowPoly (a b : ℂ) (ha : a ≠ 0) (k : ℕ) (f : Polynomial ℂ) :
    xAffine a b ha (rowPoly k f) =
      rowPoly k (f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)) := by
  rw [rowPoly, rowPoly, map_mul, map_pow, xAffine_aeval, xAffine_X_one]

/-- A monomial of the plane as a row polynomial. -/
theorem monomial_cellExponent (i j : ℕ) (c : ℂ) :
    monomial (cellExponent (i, j)) c = rowPoly i (Polynomial.C c * Polynomial.X ^ j) := by
  ext d
  rw [coeff_rowPoly, coeff_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hd : cellExponent (i, j) = d ↔ d 1 = i ∧ d 0 = j := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h1, h0⟩
      ext a
      fin_cases a <;> simp [h0, h1]
  by_cases h1 : d 1 = i <;> by_cases h0 : d 0 = j <;> simp [hd, h1, h0]

end RowPoly

section Lower

private theorem rowGenerator_coe (μ : YoungDiagram) (i : GeneratorRow μ) :
    (rowGenerator ℂ μ i : P) = X 0 ^ μ.rowLen i * X 1 ^ (i : ℕ) := rfl

private theorem lowerSector_apply_row {μ : YoungDiagram} {j l : ℕ}
    {φ : diagramIdeal ℂ μ →ₗ[P] P ⧸ diagramIdeal ℂ μ} (hφ : φ ∈ lowerSector ℂ μ j l) (i : ℕ) :
    φ ⟨_, X_pow_mul_X_pow_mem_diagramIdeal μ i⟩ = Ideal.Quotient.mk _
      (rowPoly (i + l)
        (Polynomial.C (rowReading ℂ μ j l φ i) * Polynomial.X ^ (μ.rowLen i - j))) := by
  by_cases hi : i ≤ μ.colLen 0
  · have h := lowerSector_image_eq_monomial ℂ μ j l hφ ⟨i, Nat.lt_succ_of_le hi⟩
    rw [lowerTarget, monomial_cellExponent] at h
    exact h
  · have hz : μ.rowLen i = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
    have hr (k : ℕ) (hk : μ.colLen 0 ≤ k) : rowReading ℂ μ j l φ k = 0 := by
      refine rowReading_of_not_eligible ℂ μ j l φ fun he ↦ ?_
      have h1 := he.1
      have h2 := he.2
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hk,
        YoungDiagram.rowLen_eq_zero_of_colLen_le (hk.trans (Nat.le_add_right k l))] at h2
      omega
    have hm : (⟨_, X_pow_mul_X_pow_mem_diagramIdeal μ i⟩ : diagramIdeal ℂ μ) =
        (X 1 ^ (i - μ.colLen 0) : P) • rowGenerator ℂ μ ⟨μ.colLen 0, Nat.lt_succ_self _⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_smul, rowGenerator_coe, smul_eq_mul]
      simp only
      rw [hz, YoungDiagram.rowLen_eq_zero_of_colLen_le le_rfl, pow_zero, one_mul, one_mul,
        ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hm, map_smul, lowerSector_image_eq_monomial ℂ μ j l hφ, hr _ le_rfl, hr _ (by omega),
      map_zero, Polynomial.C_0, zero_mul]
    simp [rowPoly]

end Lower

section Multiples

variable {T : DiagramTriple} (hOne : LR.coefficient T.left T.right T.output = 1)
include hOne

private theorem X_pow_smul_mem {j l : ℕ} {φ : DiagramTangentFamily ℂ T.diagram}
    (hφ : φ ∈ graphTangentSpace T ⊓ tangentFamilySector ℂ T.diagram (-(j : ℤ)) l) (k : ℕ) :
    (X 0 ^ k : Plane ℂ) • φ ∈ graphTangentSpace T := by
  have hlow (r : Role) : φ r ∈ lowerSector ℂ (T.diagram r) j l := by
    rw [lowerSector_eq_homogeneousSector]
    exact (mem_tangentFamilySector ℂ T.diagram _ _ _).mp hφ.2 r
  have h1 (k : ℕ) (hk : k ≤ j) : (X 0 ^ k : Plane ℂ) • φ ∈
      graphTangentSpace T ⊓ tangentFamilySector ℂ T.diagram (-((j - k : ℕ) : ℤ)) l := by
    have hs (k : ℕ) (hk : k ≤ j) : (X 0 ^ k : Plane ℂ) • φ ∈
        tangentFamilySector ℂ T.diagram (-((j - k : ℕ) : ℤ)) l := by
      rw [mem_tangentFamilySector]
      intro r
      rw [← lowerSector_eq_homogeneousSector]
      refine horizontal_smul_mem_lowerSector ℂ (T.diagram r) (j - k) k l ?_
      rw [Nat.sub_add_cancel hk]
      exact hlow r
    induction k with
    | zero => simpa using hφ
    | succ k ih =>
      refine ⟨?_, hs _ hk⟩
      rw [pow_succ', mul_smul]
      exact X_smul_mem_graphTangentSpace hOne (ih (by omega))
  by_cases hk : k ≤ j
  · exact (h1 k hk).1
  · have h0 : (X 0 ^ j : Plane ℂ) • φ = 0 := by
      have h2 : (X 0 ^ j : Plane ℂ) • φ ∈ tangentFamilySector ℂ T.diagram 0 l := by
        simpa using (h1 j le_rfl).2
      funext r
      have hr := (mem_tangentFamilySector ℂ T.diagram _ _ _).mp h2 r
      rw [homogeneousSector_eq_bot_of_nonneg ℂ _ le_rfl (Nat.cast_nonneg l)] at hr
      exact (Submodule.mem_bot ℂ).mp hr
    rw [show k = (k - j) + j by omega, pow_add, mul_smul, h0]
    convert zero_mem (graphTangentSpace T)
    exact smul_zero (A := DiagramTangentFamily ℂ T.diagram) (X 0 ^ (k - j) : Plane ℂ)

private theorem aeval_smul_mem {j l : ℕ} {φ : DiagramTangentFamily ℂ T.diagram}
    (hφ : φ ∈ graphTangentSpace T ⊓ tangentFamilySector ℂ T.diagram (-(j : ℤ)) l)
    (q : Polynomial ℂ) : (Polynomial.aeval (X 0) q : Plane ℂ) • φ ∈ graphTangentSpace T := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    convert add_mem hp hq using 1
    exact add_smul (M := DiagramTangentFamily ℂ T.diagram) _ _ _
  | monomial n a =>
    rw [Polynomial.aeval_monomial, mul_smul]
    convert Submodule.smul_mem _ a (X_pow_smul_mem hOne hφ n) using 1
    exact algebraMap_smul (M := DiagramTangentFamily ℂ T.diagram) (Plane ℂ) a _

end Multiples

/-- A power of `x - c` with `c ≠ 0` is invertible modulo a power of `x`. -/
theorem exists_inv_mod (a b : ℕ) {c : ℂ} (hc : c ≠ 0) :
    ∃ q : Polynomial ℂ, Polynomial.X ^ a ∣ q * (Polynomial.X - Polynomial.C c) ^ b - 1 := by
  have h : IsCoprime (Polynomial.X - Polynomial.C (0 : ℂ)) (Polynomial.X - Polynomial.C c) :=
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub (by simpa using hc)
  obtain ⟨u, v, huv⟩ := (h.pow (m := a) (n := b))
  refine ⟨v, -u, ?_⟩
  rw [map_zero, sub_zero] at huv
  linear_combination huv

private theorem rowPoly_sub (k : ℕ) (f g : Polynomial ℂ) :
    rowPoly k (f - g) = rowPoly k f - rowPoly k g := by
  simp [rowPoly, sub_mul]

private theorem rowPoly_zero (k : ℕ) : rowPoly k 0 = 0 := by
  simp [rowPoly]

private theorem mk_rowPoly_eq_iff (μ : YoungDiagram) (k : ℕ) (f g : Polynomial ℂ) :
    Ideal.Quotient.mk (diagramIdeal ℂ μ) (rowPoly k f) = Ideal.Quotient.mk _ (rowPoly k g) ↔
      Polynomial.X ^ μ.rowLen k ∣ f - g := by
  rw [Ideal.Quotient.eq, ← rowPoly_sub, rowPoly_mem_diagramIdeal_iff]

theorem smul_mk (I : Ideal P) (a b : P) :
    a • Ideal.Quotient.mk I b = Ideal.Quotient.mk I (a * b) := rfl

/-- The first-order part of a row generator of a union, read in one of the two factors. -/
private theorem components_mem_idealOfHom {μ : YoungDiagram} {j₁ j₂ l e M i : ℕ} {a c : ℂ}
    {φ : diagramIdeal ℂ μ →ₗ[P] P ⧸ diagramIdeal ℂ μ} (hφ : φ ∈ lowerSector ℂ μ j₁ l)
    {q : Polynomial ℂ} (hq : Polynomial.X ^ M ∣ q * (Polynomial.X - Polynomial.C a) ^ j₂ - 1)
    (hM : μ.rowLen 0 ≤ M) (p : Prop) [Decidable p] (hp : p ↔ j₁ ≤ μ.rowLen i ∧ j₂ ≤ e)
    (h₁ : j₁ ≤ μ.rowLen i → j₂ ≤ e → μ.rowLen i - j₁ < μ.rowLen (i + l) →
      c = rowReading ℂ μ j₁ l φ i)
    (h₂ : ¬ j₂ ≤ e → rowReading ℂ μ j₁ l φ i = 0) :
    components (rowPoly i (Polynomial.X ^ μ.rowLen i * (Polynomial.X - Polynomial.C a) ^ e))
      (if p then -rowPoly (i + l) (Polynomial.C c * Polynomial.X ^ (μ.rowLen i - j₁) *
        (Polynomial.X - Polynomial.C a) ^ (e - j₂)) else 0) ∈
      idealOfHom (diagramIdeal ℂ μ) ((Polynomial.aeval (X 0) q : P) • φ) := by
  have hfst : rowPoly i (Polynomial.X ^ μ.rowLen i * (Polynomial.X - Polynomial.C a) ^ e) =
      Polynomial.aeval (X 0) ((Polynomial.X - Polynomial.C a) ^ e) *
        (X 0 ^ μ.rowLen i * X 1 ^ i) := by
    simp only [rowPoly, map_mul, map_pow, Polynomial.aeval_X]
    ring
  have hmem := hfst ▸ Ideal.mul_mem_left _ (Polynomial.aeval (X 0)
    ((Polynomial.X - Polynomial.C a) ^ e)) (X_pow_mul_X_pow_mem_diagramIdeal μ i)
  refine ⟨hmem, ?_⟩
  change Ideal.Quotient.mk _ (if p then -rowPoly (i + l) (Polynomial.C c *
    Polynomial.X ^ (μ.rowLen i - j₁) * (Polynomial.X - Polynomial.C a) ^ (e - j₂)) else 0) =
    -((Polynomial.aeval (X 0) q : P) • φ) ⟨_, hmem⟩
  have hgen : (⟨_, hmem⟩ : diagramIdeal ℂ μ) =
      (Polynomial.aeval (X 0) ((Polynomial.X - Polynomial.C a) ^ e) : P) •
        ⟨_, X_pow_mul_X_pow_mem_diagramIdeal μ i⟩ := Subtype.ext hfst
  have hsnd : (if p then -rowPoly (i + l) (Polynomial.C c * Polynomial.X ^ (μ.rowLen i - j₁) *
      (Polynomial.X - Polynomial.C a) ^ (e - j₂)) else 0) =
      rowPoly (i + l) (if p then -(Polynomial.C c * Polynomial.X ^ (μ.rowLen i - j₁) *
        (Polynomial.X - Polynomial.C a) ^ (e - j₂)) else 0) := by
    split_ifs <;> simp [rowPoly_neg, rowPoly_zero]
  rw [LinearMap.smul_apply, hgen, map_smul,
    lowerSector_apply_row hφ, smul_mk, smul_mk, aeval_mul_rowPoly, aeval_mul_rowPoly, hsnd,
    ← map_neg, ← rowPoly_neg, mk_rowPoly_eq_iff]
  by_cases hρ : rowReading ℂ μ j₁ l φ i = 0
  · rw [hρ, map_zero, zero_mul, mul_zero, mul_zero, neg_zero, sub_zero]
    split_ifs with hp'
    · by_cases hlt : μ.rowLen i - j₁ < μ.rowLen (i + l)
      · rw [h₁ (hp.mp hp').1 (hp.mp hp').2 hlt, hρ]
        simp
      · refine (Dvd.dvd.mul_right ?_ _).neg_right
        exact Dvd.dvd.mul_left (pow_dvd_pow _ (not_lt.mp hlt)) _
    · exact dvd_zero _
  · have he : Eligible μ j₁ l i := by
      by_contra he
      exact hρ (rowReading_of_not_eligible ℂ μ j₁ l φ he)
    have hj₂ : j₂ ≤ e := by
      by_contra h
      exact hρ (h₂ h)
    rw [← h₁ he.1 hj₂ (by have := he.2; omega)]
    simp only [(hp.mpr ⟨he.1, hj₂⟩), ↓reduceIte]
    obtain ⟨t, rfl⟩ : ∃ t, e = t + j₂ := ⟨e - j₂, by omega⟩
    refine (pow_dvd_pow _ ((μ.rowLen_anti 0 _ (Nat.zero_le _)).trans hM)).trans ?_
    convert Dvd.dvd.mul_left hq (Polynomial.C c * Polynomial.X ^ (μ.rowLen i - j₁) *
      (Polynomial.X - Polynomial.C a) ^ t) using 1
    rw [Nat.add_sub_cancel]
    ring

private theorem topPart_rowPoly (n k : ℕ) (f : Polynomial ℂ) :
    topPart n (rowPoly k f) = rowPoly k (Polynomial.C (f.coeff n) * Polynomial.X ^ n) := by
  ext d
  rw [coeff_topPart, coeff_rowPoly, coeff_rowPoly, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  by_cases h1 : d 1 = k <;> by_cases h0 : d 0 = n <;> simp [h1, h0]

theorem natDegree_unionPoly_le (c x : ℂ) (a b : ℕ) :
    (Polynomial.C c * Polynomial.X ^ a * (Polynomial.X - Polynomial.C x) ^ b).natDegree ≤
      a + b :=
  Polynomial.natDegree_mul_le.trans (add_le_add (Polynomial.natDegree_C_mul_X_pow_le c a)
    (Polynomial.natDegree_pow_le.trans (by
      have := Polynomial.natDegree_X_sub_C_le x
      nlinarith)))

private theorem coeff_unionPoly (c x : ℂ) (a b : ℕ) :
    (Polynomial.C c * Polynomial.X ^ a * (Polynomial.X - Polynomial.C x) ^ b).coeff (a + b) =
      c := by
  have hm := (Polynomial.monic_X_sub_C x).pow b
  have hd : ((Polynomial.X - Polynomial.C x) ^ b).natDegree = b := by
    rw [(Polynomial.monic_X_sub_C x).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  have h := hm.coeff_natDegree
  rw [hd] at h
  rw [h, mul_one]

private theorem degree_rowPoly_unionPoly {c x : ℂ} {a b k : ℕ} {d : Fin 2 →₀ ℕ}
    (hd : d ∈ (rowPoly k (Polynomial.C c * Polynomial.X ^ a *
      (Polynomial.X - Polynomial.C x) ^ b)).support) : d 0 ≤ a + b := by
  rw [MvPolynomial.mem_support_iff, coeff_rowPoly] at hd
  by_contra h
  split_ifs at hd
  · exact hd (Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_unionPoly_le c x a b).trans_lt (not_le.mp h)))
  · exact hd rfl

section Inclusion

private theorem topPart_zero (b : ℤ) : topPart b (0 : P) = 0 := by
  ext d
  simp [coeff_topPart]

private theorem rowReading_eq {μ : YoungDiagram} {j l i : ℕ}
    {φ : diagramIdeal ℂ μ →ₗ[P] P ⧸ diagramIdeal ℂ μ}
    (he : Eligible μ j l i) {a : ℂ}
    (h : φ ⟨_, X_pow_mul_X_pow_mem_diagramIdeal μ i⟩ = Ideal.Quotient.mk _
      (rowPoly (i + l) (Polynomial.C a * Polynomial.X ^ (μ.rowLen i - j)))) :
    rowReading ℂ μ j l φ i = a := by
  simp only [rowReading, he, ↓reduceDIte]
  change quotientCoefficients ℂ μ (φ ⟨_, X_pow_mul_X_pow_mem_diagramIdeal μ i⟩) _ = a
  rw [h, ← monomial_cellExponent, quotientCoefficients_monomial]
  simp [lowerTarget]

variable {S U V : DiagramTriple}
  (hS : ∀ r i, (S.diagram r).rowLen i = (U.diagram r).rowLen i + (V.diagram r).rowLen i)

include hS in
private theorem lt_of_rowLen_pos {N : ℕ} (hN : ∀ r, (S.diagram r).colLen 0 ≤ N) {r : Role} {i : ℕ}
    (h : 0 < (U.diagram r).rowLen i ∨ 0 < (V.diagram r).rowLen i) : i < N := by
  refine lt_of_lt_of_le (not_le.mp fun hi ↦ ?_) (hN r)
  have := YoungDiagram.rowLen_eq_zero_of_colLen_le hi
  have := hS r i
  omega

include hS in
/-- The row spaces of a row sum contain the intersections of the row spaces of the summands. -/
theorem inf_le_rowSpace (hOneU : LR.coefficient U.left U.right U.output = 1)
    (hOneV : LR.coefficient V.left V.right V.output = 1)
    (hOne : LR.coefficient S.left S.right S.output = 1) {N : ℕ}
    (hN : ∀ r, (S.diagram r).colLen 0 ≤ N) (l j₁ j₂ : ℕ) :
    rowSpace ℂ U (graphTangentSpace U) N l j₁ ⊓ rowSpace ℂ V (graphTangentSpace V) N l j₂ ≤
      rowSpace ℂ S (graphTangentSpace S) N l (j₁ + j₂) := by
  rintro w ⟨⟨φU, hφU, hwU⟩, ⟨φV, hφV, hwV⟩⟩
  have hF (p : Role × Fin N)
      (hp : ¬ (j₁ ≤ (U.diagram p.1).rowLen p.2 ∧ j₂ ≤ (V.diagram p.1).rowLen p.2)) :
      w p = 0 := by
    rcases not_and_or.mp hp with h | h
    · rw [hwU p (by omega), rowReading_of_not_eligible _ _ _ _ _ (fun he ↦ h he.1)]
    · rw [hwV p (by omega), rowReading_of_not_eligible _ _ _ _ _ (fun he ↦ h he.1)]
  set M := ∑ r, (S.diagram r).rowLen 0
  have hM (r : Role) : (U.diagram r).rowLen 0 ≤ M ∧ (V.diagram r).rowLen 0 ≤ M := by
    have := Finset.single_le_sum (f := fun r ↦ (S.diagram r).rowLen 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    have h := hS r 0
    omega
  obtain ⟨q, hq⟩ := exists_inv_mod M j₂ (one_ne_zero : (1 : ℂ) ≠ 0)
  obtain ⟨q', hq'⟩ := exists_inv_mod M j₁ (neg_ne_zero.mpr one_ne_zero : (-1 : ℂ) ≠ 0)
  let c (r : Role) (i : ℕ) : ℂ := if h : i < N then w (r, ⟨i, h⟩) else 0
  let G (r : Role) (i : ℕ) : P :=
    if j₁ ≤ (U.diagram r).rowLen i ∧ j₂ ≤ (V.diagram r).rowLen i then
      -rowPoly (i + l) (Polynomial.C (c r i) * Polynomial.X ^ ((U.diagram r).rowLen i - j₁) *
        (Polynomial.X - Polynomial.C 1) ^ ((V.diagram r).rowLen i - j₂)) else 0
  have hlowU (r : Role) : φU r ∈ lowerSector ℂ (U.diagram r) j₁ l := by
    rw [lowerSector_eq_homogeneousSector]
    exact (mem_tangentFamilySector ℂ _ _ _ _).mp hφU.2 r
  have hlowV (r : Role) : φV r ∈ lowerSector ℂ (V.diagram r) j₂ l := by
    rw [lowerSector_eq_homogeneousSector]
    exact (mem_tangentFamilySector ℂ _ _ _ _).mp hφV.2 r
  have hcU (r : Role) (i : ℕ) (he : Eligible (U.diagram r) j₁ l i) :
      c r i = rowReading ℂ (U.diagram r) j₁ l (φU r) i := by
    have ha := (U.diagram r).rowLen_anti i (i + l) (Nat.le_add_right i l)
    have hi : i < N := lt_of_rowLen_pos hS hN (r := r) (Or.inl (by have := he.2; omega))
    simp only [c, hi, ↓reduceDIte]
    refine hwU (r, ⟨i, hi⟩) ?_
    change (U.diagram r).rowLen i - (U.diagram r).rowLen (i + l) < j₁
    have := he.2
    have := he.1
    omega
  have hcV (r : Role) (i : ℕ) (he : Eligible (V.diagram r) j₂ l i) :
      c r i = rowReading ℂ (V.diagram r) j₂ l (φV r) i := by
    have ha := (V.diagram r).rowLen_anti i (i + l) (Nat.le_add_right i l)
    have hi : i < N := lt_of_rowLen_pos hS hN (r := r) (Or.inr (by have := he.2; omega))
    simp only [c, hi, ↓reduceDIte]
    refine hwV (r, ⟨i, hi⟩) ?_
    change (V.diagram r).rowLen i - (V.diagram r).rowLen (i + l) < j₂
    have := he.2
    have := he.1
    omega
  have hc0 (r : Role) (i : ℕ)
      (hp : ¬ (j₁ ≤ (U.diagram r).rowLen i ∧ j₂ ≤ (V.diagram r).rowLen i)) : c r i = 0 := by
    simp only [c]
    split_ifs with hi
    · exact hF (r, ⟨i, hi⟩) hp
    · rfl
  have hUD (r : Role) : UnionData (φμ := (Polynomial.aeval (X 0) q : P) • φU r)
      (φν := (Polynomial.aeval (X 0) q' : P) • φV r) (-((j₁ + j₂ : ℕ) : ℤ)) (G r) := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i d hd ↦ ?_⟩
    · have he : unionRowGen 1 (U.diagram r) (V.diagram r) i = rowPoly i
          (Polynomial.X ^ (U.diagram r).rowLen i *
            (Polynomial.X - Polynomial.C 1) ^ (V.diagram r).rowLen i) := by
        simp [unionRowGen, rowPoly]
      rw [he]
      refine components_mem_idealOfHom (hlowU r) hq (hM r).1 _ Iff.rfl
        (fun h₁ _ h₃ ↦ hcU r i ⟨h₁, h₃⟩) fun h ↦ ?_
      by_cases he : Eligible (U.diagram r) j₁ l i
      · rw [← hcU r i he, hc0 r i fun h' ↦ h h'.2]
      · exact rowReading_of_not_eligible _ _ _ _ _ he
    · have he : xAffine 1 1 one_ne_zero (unionRowGen 1 (U.diagram r) (V.diagram r) i) =
          rowPoly i (Polynomial.X ^ (V.diagram r).rowLen i *
            (Polynomial.X - Polynomial.C (-1)) ^ (U.diagram r).rowLen i) := by
        rw [xAffine_unionRowGen_one]
        simp only [rowPoly, map_mul, map_pow, map_neg, map_one, map_add, Polynomial.aeval_X,
          sub_neg_eq_add]
        ring
      have hG : xAffine 1 1 one_ne_zero (G r i) =
          if j₁ ≤ (U.diagram r).rowLen i ∧ j₂ ≤ (V.diagram r).rowLen i then
            -rowPoly (i + l) (Polynomial.C (c r i) * Polynomial.X ^ ((V.diagram r).rowLen i - j₂) *
              (Polynomial.X - Polynomial.C (-1)) ^ ((U.diagram r).rowLen i - j₁)) else 0 := by
        simp only [G]
        split_ifs
        · rw [map_neg, xAffine_rowPoly]
          congr 2
          simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp,
            Polynomial.X_comp, Polynomial.sub_comp, Polynomial.one_comp, map_neg, map_one,
            sub_neg_eq_add, one_mul]
          ring
        · exact map_zero _
      rw [he, hG]
      refine components_mem_idealOfHom (hlowV r) hq' (hM r).2 _ and_comm
        (fun h₁ _ h₃ ↦ hcV r i ⟨h₁, h₃⟩) fun h ↦ ?_
      by_cases he : Eligible (V.diagram r) j₂ l i
      · rw [← hcV r i he, hc0 r i fun h' ↦ h h'.1]
      · exact rowReading_of_not_eligible _ _ _ _ _ he
    · simp only [G] at hd
      split_ifs at hd with h
      · rw [MvPolynomial.support_neg] at hd
        have := degree_rowPoly_unionPoly hd
        push_cast
        omega
      · simp at hd
  have hU' := (mem_graphTangentSpace hOneU).mp (aeval_smul_mem hOneU hφU q)
  have hV' := (mem_graphTangentSpace hOneV).mp (aeval_smul_mem hOneV hφV q')
  obtain ⟨φS, hφS, hcomp⟩ := exists_graphTangent_of_rowSum hS hU' hV' hUD
  set j := j₁ + j₂
  let c' (r : Role) (i : ℕ) : ℂ :=
    if j₁ ≤ (U.diagram r).rowLen i ∧ j₂ ≤ (V.diagram r).rowLen i then c r i else 0
  have himg (r : Role) (i : ℕ) : φS r ⟨_, X_pow_mul_X_pow_mem_diagramIdeal (S.diagram r) i⟩ =
      Ideal.Quotient.mk _ (rowPoly (i + l)
        (Polynomial.C (c' r i) * Polynomial.X ^ ((S.diagram r).rowLen i - j))) := by
    obtain ⟨hm, hmk⟩ := hcomp r i
    rw [components_snd] at hmk
    have h2 : φS r ⟨_, X_pow_mul_X_pow_mem_diagramIdeal (S.diagram r) i⟩ =
        -Ideal.Quotient.mk _ (topPart (((S.diagram r).rowLen i : ℤ) + -(j : ℤ)) (G r i)) := by
      rw [hmk, neg_neg]
      rfl
    rw [h2, ← map_neg]
    simp only [G, c']
    split_ifs with h
    · have hb : ((S.diagram r).rowLen i : ℤ) + -(j : ℤ) =
          (((U.diagram r).rowLen i - j₁ + ((V.diagram r).rowLen i - j₂) : ℕ) : ℤ) := by
        have := hS r i
        omega
      rw [hb, ← rowPoly_neg, topPart_rowPoly, ← rowPoly_neg, Polynomial.coeff_neg,
        coeff_unionPoly, map_neg, neg_mul, neg_neg, show (S.diagram r).rowLen i - j =
          (U.diagram r).rowLen i - j₁ + ((V.diagram r).rowLen i - j₂) by have := hS r i; omega]
    · rw [topPart_zero, neg_zero, map_zero, map_zero, zero_mul, rowPoly_zero, map_zero]
  have hlowS (r : Role) : φS r ∈ lowerSector ℂ (S.diagram r) j l := by
    refine mem_lowerSector_of_images ℂ _ j l (φS r)
      (fun i ↦ if Eligible (S.diagram r) j l i then c' r i else 0)
      (fun i h ↦ by simp only [h, ↓reduceIte]) fun i ↦ ?_
    change φS r ⟨_, X_pow_mul_X_pow_mem_diagramIdeal (S.diagram r) i⟩ = _
    rw [himg, lowerTarget, monomial_cellExponent, mk_rowPoly_eq_iff]
    split_ifs with he
    · simp
    · by_cases hc : c' r i = 0
      · simp [hc]
      · have h : j₁ ≤ (U.diagram r).rowLen i ∧ j₂ ≤ (V.diagram r).rowLen i := by
          by_contra h
          exact hc (by simp only [c', h, ↓reduceIte])
        have hle : (S.diagram r).rowLen (i + l) ≤ (S.diagram r).rowLen i - j := by
          by_contra hlt
          exact he ⟨by have := hS r i; omega, not_le.mp hlt⟩
        rw [map_zero, zero_mul, sub_zero]
        exact Dvd.dvd.mul_left (pow_dvd_pow _ hle) _
  refine ⟨φS, ⟨(mem_graphTangentSpace hOne).mpr hφS, (mem_tangentFamilySector ℂ _ _ _ _).mpr
    fun r ↦ (lowerSector_eq_homogeneousSector ℂ _ j l) ▸ hlowS r⟩, fun p hp ↦ ?_⟩
  by_cases he : Eligible (S.diagram p.1) j l p.2
  · rw [rowReading_eq he (himg p.1 p.2)]
    simp only [c', c, p.2.isLt, ↓reduceDIte, Fin.eta]
    split_ifs with h
    · rfl
    · exact hF p h
  · rw [rowReading_of_not_eligible _ _ _ _ _ he]
    refine hF p fun h ↦ he ⟨by have := hS p.1 p.2; omega, ?_⟩
    have := hS p.1 p.2
    omega

end Inclusion

end QtSelection.ContentRule
