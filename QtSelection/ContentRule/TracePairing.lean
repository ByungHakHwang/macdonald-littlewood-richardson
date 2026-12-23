import QtSelection.ContentRule.Readings

/-!
# The symplectic form in terms of the readings

Let `φ` and `ψ` be tangent vectors of degrees `(-a-1,l)` and `(a,-l-1)` at the monomial
point of a diagram. If `ξ_m` and `ζ_m` are the readings of `φ` and of the transpose of
`ψ` at the cells of hook `(a,l)`, numbered from top to bottom, then the trace form of `φ`
and `ψ` is the sum of `ξ_m (ζ_m - ζ_{m-1})`, where `ζ_0 = 0`. For the proof, `φ` and `ψ`
are represented by derivatives of the two multiplication matrices that are nonzero only
on the last monomials of the rows and columns, and the difference of the two traces is
telescoped. For a triple of diagrams, the signed sum of the three forms is the form `E`
on the cells of the hook, composed with the inverse of the map `J`.
-/

noncomputable section

namespace QtSelection.ContentRule

open MvPolynomial Geometry Geometry.MonomialTangent Geometry.Replication Geometry.TraceBridge
  Geometry.SymplecticReduction Matrix

section Coefficients

variable {K : Type*} [Field K] {μ : YoungDiagram}

local notation "H" => diagramIdeal K μ →ₗ[Plane K] Plane K ⧸ diagramIdeal K μ

private theorem source_mem {s : ℕ × ℕ} (h : s ∉ μ) :
    monomial (cellExponent s) (1 : K) ∈ diagramIdeal K μ :=
  monomial_mem_planeMonomialIdeal (by simpa using h)

/-- The coefficient of the monomial `t` in the image of the monomial `s`. It is zero
if `s` is standard or `t` is not standard. -/
def arrowCoefficient (φ : H) (s t : ℕ × ℕ) : K :=
  if h : s ∉ μ ∧ t ∈ μ then
    quotientCoefficients K μ (φ ⟨monomial (cellExponent s) 1, source_mem h.1⟩) ⟨t, h.2⟩
  else 0

private theorem arrowCoefficient_of_mem (φ : H) {s : ℕ × ℕ} (t : ℕ × ℕ) (h : s ∈ μ) :
    arrowCoefficient φ s t = 0 := dite_eq_right fun h' ↦ h'.1 h

private theorem arrowCoefficient_of_notMem (φ : H) (s : ℕ × ℕ) {t : ℕ × ℕ} (h : t ∉ μ) :
    arrowCoefficient φ s t = 0 := dite_eq_right fun h' ↦ h h'.2

private theorem arrowCoefficient_eq (φ : H) {s : ℕ × ℕ} (hs : s ∉ μ) (t : StandardCell μ) :
    arrowCoefficient φ s t =
      quotientCoefficients K μ (φ ⟨monomial (cellExponent s) 1, source_mem hs⟩) t :=
  dite_eq_left ⟨hs, t.2⟩

private theorem notMem_add {s : ℕ × ℕ} (hs : s ∉ μ) (e : ℕ × ℕ) : s + e ∉ μ :=
  fun h ↦ hs (μ.up_left_mem (Nat.le_add_right _ _) (Nat.le_add_right _ _) h)

private theorem mem_of_add {t e : ℕ × ℕ} (h : t + e ∈ μ) : t ∈ μ :=
  by_contra fun h' ↦ notMem_add h' e h

private theorem cellExponent_add (s e : ℕ × ℕ) :
    cellExponent (s + e) = cellExponent e + cellExponent s := by
  ext i
  fin_cases i <;> simp [Finsupp.add_apply, add_comm]

private theorem image_add (φ : H) {s : ℕ × ℕ} (hs : s ∉ μ) (e : ℕ × ℕ) :
    φ ⟨monomial (cellExponent (s + e)) 1, source_mem (notMem_add hs e)⟩ =
      monomial (cellExponent e) (1 : K) • φ ⟨monomial (cellExponent s) 1, source_mem hs⟩ := by
  rw [← map_smul]
  refine congrArg φ (Subtype.ext ?_)
  exact (congrArg (monomial · (1 : K)) (cellExponent_add s e)).trans
    ((monomial_mul_monomial ..).trans (by rw [one_mul])).symm

/-- Multiplication by a monomial translates an arrow. -/
private theorem arrowCoefficient_add (φ : H) {s t e : ℕ × ℕ} (hs : s ∉ μ) (ht : t + e ∈ μ) :
    arrowCoefficient φ (s + e) (t + e) = arrowCoefficient φ s t := by
  rw [arrowCoefficient_eq φ (notMem_add hs e) ⟨_, ht⟩,
    arrowCoefficient_eq φ hs ⟨_, mem_of_add ht⟩, image_add φ hs]
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (φ ⟨monomial (cellExponent s) 1, source_mem hs⟩)
  rw [← hp]
  change quotientCoefficients K μ (Ideal.Quotient.mk _ (monomial (cellExponent e) 1 * p)) _ = _
  rw [quotientCoefficients_mk, quotientCoefficients_mk, cellExponent_add, coeff_monomial_mul,
    one_mul]

private theorem arrowCoefficient_add_eq_zero (φ : H) {s t e : ℕ × ℕ} (hs : s ∉ μ) (h : ¬ e ≤ t) :
    arrowCoefficient φ (s + e) t = 0 := by
  by_cases ht : t ∈ μ
  · rw [arrowCoefficient_eq φ (notMem_add hs e) ⟨t, ht⟩, image_add φ hs]
    obtain ⟨p, hp⟩ :=
      Ideal.Quotient.mk_surjective (φ ⟨monomial (cellExponent s) 1, source_mem hs⟩)
    rw [← hp]
    change quotientCoefficients K μ (Ideal.Quotient.mk _ (monomial (cellExponent e) 1 * p)) _ = _
    rw [quotientCoefficients_mk, coeff_monomial_mul', ite_eq_right]
    exact fun he ↦ h ⟨by simpa using he 1, by simpa using he 0⟩
  · exact arrowCoefficient_of_notMem φ _ ht

private theorem arrowCoefficient_eq_zero {u v : ℤ} {φ : H} (hφ : φ ∈ homogeneousSector K μ u v)
    {s t : ℕ × ℕ} (h : ¬ ((t.2 : ℤ) = s.2 + u ∧ (t.1 : ℤ) = s.1 + v)) :
    arrowCoefficient φ s t = 0 := by
  by_cases h' : s ∉ μ ∧ t ∈ μ
  · rw [arrowCoefficient_eq φ h'.1 ⟨t, h'.2⟩]
    exact (homogeneousSector_iff_monomials K μ u v φ).mp hφ _ _ ⟨t, h'.2⟩ (by simpa using h)
  · exact dite_eq_right h'

private theorem rowEnd_notMem (i : ℕ) : (i, μ.rowLen i) ∉ μ :=
  fun h ↦ lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp h)

private theorem rowGenerator_eq (i : GeneratorRow μ) : rowGenerator K μ i =
    ⟨monomial (cellExponent (i, μ.rowLen i)) 1, source_mem (rowEnd_notMem i)⟩ :=
  Subtype.ext (rowPolynomial_eq_monomial K (diagramRowLengths μ) i)

private theorem rowReading_eq (φ : H) {j l i : ℕ} (h : Eligible μ j l i) :
    rowReading K μ j l φ i = arrowCoefficient φ (i, μ.rowLen i) (i + l, μ.rowLen i - j) := by
  rw [rowReading, dite_eq_left h, rowGenerator_eq]
  exact (arrowCoefficient_eq φ (rowEnd_notMem i) ⟨_, lowerTarget_mem h⟩).symm

private theorem arrowCoefficient_transpose (φ : H) (s t : ℕ × ℕ) :
    arrowCoefficient (transposeTangent K μ φ) s.swap t.swap = arrowCoefficient φ s t := by
  by_cases h : s ∉ μ ∧ t ∈ μ
  · have hs : s.swap ∉ μ.transpose := fun h' ↦ h.1 (YoungDiagram.mem_transpose.mp h')
    rw [arrowCoefficient_eq φ h.1 ⟨t, h.2⟩]
    refine (arrowCoefficient_eq _ hs (standardCellSwap μ ⟨t, h.2⟩)).trans ?_
    have hm : (⟨monomial (cellExponent s.swap) 1, source_mem hs⟩ : diagramIdeal K μ.transpose) =
        diagramIdealSwap K μ ⟨monomial (cellExponent s) 1, source_mem h.1⟩ :=
      Subtype.ext (planeSwap_monomial K s 1).symm
    rw [hm, transposeTangent_apply, LinearEquiv.symm_apply_apply, quotientCoefficients_swap]
  · rw [arrowCoefficient, arrowCoefficient, dite_eq_right h, dite_eq_right]
    simpa only [YoungDiagram.mem_transpose, Prod.swap_swap] using h

end Coefficients

section Matrices

variable {K : Type*} [Field K] {μ : YoungDiagram}

local notation "H" => diagramIdeal K μ →ₗ[Plane K] Plane K ⧸ diagramIdeal K μ
local notation "P" => diagramMatrixPoint K μ

/-- For a variable `e`, the derivative of the matrix of multiplication by `e` in the
direction `φ`. It is nonzero only on the last monomials of the rows for the first variable
and of the columns for the second one. -/
def arrowMatrix (φ : H) (e : ℕ × ℕ) : Matrix (StandardCell μ) (StandardCell μ) K :=
  .of fun t s ↦ arrowCoefficient φ (s.1 + e) t.1

private theorem arrowMatrix_apply (φ : H) (e : ℕ × ℕ) (t s : StandardCell μ) :
    arrowMatrix φ e t s = arrowCoefficient φ (s.1 + e) t.1 := rfl

private theorem sum_source (f : ℕ × ℕ → K) (s : ℕ × ℕ) :
    ∑ r : StandardCell μ, f r * (if s = r then 1 else 0) = if s ∈ μ then f s else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem ⟨s, h⟩ (Finset.mem_univ _)]
    · simp
    · exact fun r _ hr ↦ by rw [ite_eq_right fun h' ↦ hr (Subtype.ext h'.symm), mul_zero]
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [ite_eq_right fun h' : s = r.1 ↦ h (h' ▸ r.2), mul_zero]

private theorem sum_target (φ : H) (s e : ℕ × ℕ) (t : StandardCell μ) :
    ∑ r : StandardCell μ, (if r.1 + e = t.1 then 1 else 0) * arrowCoefficient φ s r +
      (if s ∈ μ then arrowCoefficient φ (s + e) t else 0) = arrowCoefficient φ (s + e) t := by
  split_ifs with hs
  · simp [arrowCoefficient_of_mem φ _ hs]
  rw [add_zero]
  by_cases he : e ≤ (t : ℕ × ℕ)
  · obtain ⟨t₀, ht⟩ : ∃ t₀, t₀ + e = t.1 :=
      ⟨(t.1.1 - e.1, t.1.2 - e.2), Prod.ext (Nat.sub_add_cancel he.1) (Nat.sub_add_cancel he.2)⟩
    have hm : t₀ + e ∈ μ := ht ▸ t.2
    rw [Finset.sum_eq_single_of_mem ⟨t₀, mem_of_add hm⟩ (Finset.mem_univ _), ite_eq_left ht,
      one_mul, ← ht, arrowCoefficient_add φ hs hm]
    · intro r _ hr
      rw [ite_eq_right, zero_mul]
      exact fun h ↦ hr (Subtype.ext (add_right_cancel (h.trans ht.symm)))
  · rw [arrowCoefficient_add_eq_zero φ hs he]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [ite_eq_right, zero_mul]
    exact fun h ↦ he (h ▸ ⟨Nat.le_add_left _ _, Nat.le_add_left _ _⟩)

private theorem x_apply (t s : StandardCell μ) :
    (P).x t s = if s.1 + (0, 1) = t.1 then 1 else 0 := diagramMatrixPoint_x_apply K μ t s

private theorem y_apply (t s : StandardCell μ) :
    (P).y t s = if s.1 + (1, 0) = t.1 then 1 else 0 := diagramMatrixPoint_y_apply K μ t s

private theorem closedPair_arrowMatrix (φ : H) :
    closedPair P (arrowMatrix φ (0, 1), arrowMatrix φ (1, 0)) := by
  ext t s
  simp only [Matrix.add_apply, Matrix.mul_apply, x_apply, y_apply, arrowMatrix_apply]
  rw [sum_source (fun r ↦ arrowCoefficient φ (r + (0, 1)) t), sum_target,
    sum_source (fun r ↦ arrowCoefficient φ (r + (1, 0)) t), sum_target, add_right_comm]

/-- The polynomial `f` acts on the cyclic vector as the monomial `s`, and its
derivative gives the image of `s`. -/
private def Represents (φ : H) (f : QuadraticChart.Plane (R := K)) (s : ℕ × ℕ) : Prop :=
  ∀ t : StandardCell μ, (baseEval P f *ᵥ (P).vector) t = (if s = t then 1 else 0) ∧
    (matrixDerivative P _ (closedPair_arrowMatrix φ) f *ᵥ (P).vector) t = arrowCoefficient φ s t

private theorem Represents.mul {φ : H} {f g : QuadraticChart.Plane (R := K)} {s e : ℕ × ℕ}
    (hf : Represents φ f s)
    (hg : ∀ t r : StandardCell μ, baseEval P g t r = if r.1 + e = t.1 then 1 else 0)
    (hg' : matrixDerivative P _ (closedPair_arrowMatrix φ) g = arrowMatrix φ e) :
    Represents φ (g * f) (s + e) := by
  intro t
  constructor
  · rw [map_mul, ← Matrix.mulVec_mulVec, mulVec, dotProduct]
    simp only [hg, (hf _).1]
    rw [sum_source fun r ↦ if r + e = t then 1 else 0]
    split_ifs with h h' h'
    · rfl
    · rfl
    · exact absurd (mem_of_add (h' ▸ t.2 : s + e ∈ μ)) h
    · rfl
  · rw [matrixDerivative_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Pi.add_apply, mulVec, dotProduct, mulVec, dotProduct]
    simp only [hg, hg', (hf _).1, (hf _).2, arrowMatrix_apply]
    rw [sum_source fun r ↦ arrowCoefficient φ (r + e) t, sum_target]

private theorem represents_word (φ : H) (i j : ℕ) :
    Represents φ (MonomialChart.word (j, i)) (i, j) := by
  have hx {f : QuadraticChart.Plane (R := K)} {s} (hf : Represents φ f s) :
      Represents φ (X .x * f) (s + (0, 1)) :=
    hf.mul (fun t r ↦ by rw [baseEval_X_x, x_apply]) (matrixDerivative_X_x _ _ _)
  have hy {f : QuadraticChart.Plane (R := K)} {s} (hf : Represents φ f s) :
      Represents φ (X .y * f) (s + (1, 0)) :=
    hf.mul (fun t r ↦ by rw [baseEval_X_y, y_apply]) (matrixDerivative_X_y _ _ _)
  induction j with
  | zero =>
    induction i with
    | zero =>
      intro t
      have h : MonomialChart.word (R := K) (0, 0) = C 1 := by simp [MonomialChart.word]
      rw [h, matrixDerivative_C, Matrix.zero_mulVec, C_1, map_one, Matrix.one_mulVec,
        diagramMatrixPoint_vector_apply]
      exact ⟨rfl, (arrowCoefficient_of_mem φ _
        (μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) t.2)).symm⟩
    | succ i ih =>
      have h : MonomialChart.word (R := K) (0, i + 1) = X .y * MonomialChart.word (0, i) := by
        simp [MonomialChart.word, pow_succ']
      exact h ▸ hy ih
  | succ j ih =>
    have h : MonomialChart.word (R := K) (j + 1, i) = X .x * MonomialChart.word (j, i) := by
      simp [MonomialChart.word, pow_succ', mul_assoc]
    exact h ▸ hx ih

/-- The commuting deformation attached to a tangent vector. -/
private def deformation (φ : H) : commutingDeformations (P).x (P).y :=
  ⟨(arrowMatrix φ (0, 1), arrowMatrix φ (1, 0)),
    LinearMap.mem_ker.mpr ((closedPair_iff P _).mp (closedPair_arrowMatrix φ))⟩

private theorem deformation_val (φ : H) :
    (deformation φ).val = (arrowMatrix φ (0, 1), arrowMatrix φ (1, 0)) := rfl

private theorem idealTangent_arrowMatrix (φ : H) :
    diagramIdealTangent K μ _ (closedPair_arrowMatrix φ) = φ := by
  refine hom_ext_rows K μ fun i ↦ (quotientCoefficients K μ).injective (funext fun t ↦ ?_)
  have hw : diagramPlaneEquiv K (rowGenerator K μ i) =
      MonomialChart.word (μ.rowLen i, (i : ℕ)) := by
    rw [rowGenerator_eq]
    exact diagramPlaneEquiv_monomial K _
  have h := congrFun (diagramMatrixTangent_coordinates K μ _ (closedPair_arrowMatrix φ)
    (rowGenerator K μ i)) t
  rw [hw, (represents_word φ i (μ.rowLen i) t).2, arrowCoefficient_eq φ (rowEnd_notMem _),
    ← rowGenerator_eq] at h
  exact h

private theorem transport_deformation (φ : H) :
    transportCommutingDeformation P (diagramIdeal K μ) (diagramMatrixTangentEquiv K μ)
      (deformation φ) = φ :=
  (transportCommutingDeformation_apply _ _ _ _).trans (idealTangent_arrowMatrix φ)

private theorem traceForm_arrowMatrix (A B C D : Matrix (StandardCell μ) (StandardCell μ) K) :
    traceForm (A, B) (C, D) = ∑ s, ∑ t, A t s * D s t - ∑ s, ∑ t, C t s * B s t := by
  rw [traceForm_apply, Matrix.trace_sub]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact congrArg _ Finset.sum_comm

private theorem form_eq {ι W : Type*} [Fintype ι] [AddCommMonoid W] [Module K W]
    {X Y : Matrix ι ι K} (B : LinearMap.BilinForm K W) (F : commutingDeformations X Y →ₗ[K] W)
    (h : ∀ p q : commutingDeformations X Y, B (F p) (F q) = traceForm p.val q.val)
    {p q : commutingDeformations X Y} {φ ψ : W} (hp : F p = φ) (hq : F q = ψ) :
    B φ ψ = traceForm p.val q.val := by
  rw [← hp, ← hq, h]

private theorem monomialTraceForm_deformation (φ ψ : H) :
    monomialTraceForm K μ φ ψ = traceForm (deformation φ).val (deformation ψ).val :=
  form_eq (monomialTraceForm K μ) _ (monomialTraceForm_mk K μ) (transport_deformation φ)
    (transport_deformation ψ)

/-- The trace form in terms of the arrows of two tangent vectors. -/
theorem monomialTraceForm_eq_sum (φ ψ : H) : monomialTraceForm K μ φ ψ =
    ∑ s : StandardCell μ, ∑ t : StandardCell μ,
      arrowCoefficient φ (s.1 + (0, 1)) t * arrowCoefficient ψ (t.1 + (1, 0)) s -
    ∑ s : StandardCell μ, ∑ t : StandardCell μ,
      arrowCoefficient ψ (s.1 + (0, 1)) t * arrowCoefficient φ (t.1 + (1, 0)) s :=
  (monomialTraceForm_deformation φ ψ).trans (traceForm_arrowMatrix _ _ _ _)

end Matrices

section Rows

variable {K : Type*} [Field K] {μ : YoungDiagram}

local notation "H" => diagramIdeal K μ →ₗ[Plane K] Plane K ⧸ diagramIdeal K μ

private theorem sum_rowEnds (f : ℕ × ℕ → K) (hf : ∀ s : ℕ × ℕ, s + (0, 1) ∈ μ → f s = 0) :
    ∑ s : StandardCell μ, f s = ∑ i ∈ Finset.range (μ.colLen 0), f (i, μ.rowLen i - 1) := by
  have hpos (i : ℕ) (hi : i ∈ Finset.range (μ.colLen 0)) : 0 < μ.rowLen i :=
    (rowLen_pos_iff_lt_height μ i).mpr (Finset.mem_range.mp hi)
  rw [← Finset.sum_subtype μ.cells (fun _ ↦ YoungDiagram.mem_cells _) f]
  refine (Finset.sum_of_injOn (fun i ↦ (i, μ.rowLen i - 1)) (fun i _ j _ h ↦ congrArg Prod.fst h)
    (fun i hi ↦ ?_) (fun s hs hs' ↦ hf s ?_) fun _ _ ↦ rfl).symm
  · have := hpos i hi
    exact YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.sub_lt this Nat.one_pos)
  · obtain ⟨i, j⟩ := s
    have hj := YoungDiagram.mem_iff_lt_rowLen.mp hs
    refine YoungDiagram.mem_iff_lt_rowLen.mpr (lt_of_le_of_ne (Nat.succ_le_of_lt hj) fun h ↦ hs' ?_)
    refine ⟨i, Finset.mem_coe.mpr (Finset.mem_range.mpr
      ((rowLen_pos_iff_lt_height μ i).mp (by omega))), Prod.ext rfl ?_⟩
    change j + 1 = μ.rowLen i at h
    change μ.rowLen i - 1 = j
    omega

/-- The value of `ζ` at the last site above row `i`, or zero if there is none. -/
private def lastValue (μ : YoungDiagram) (j l : ℕ) (ζ : ℕ → K) (i : ℕ) : K :=
  ∑ k ∈ (Finset.range i).filter fun k ↦ Site μ j l k ∧ ∀ k' < i, Site μ j l k' → k' ≤ k, ζ k

private theorem lastValue_succ (j l : ℕ) (ζ : ℕ → K) (i : ℕ) :
    lastValue μ j l ζ (i + 1) = if Site μ j l i then ζ i else lastValue μ j l ζ i := by
  unfold lastValue
  split_ifs with h
  · refine (congrArg (Finset.sum · ζ) (Finset.ext fun k ↦ ?_)).trans (Finset.sum_singleton ζ i)
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, -, hk'⟩
      have := hk' i (Nat.lt_succ_self i) h
      omega
    · rintro rfl
      exact ⟨Nat.lt_succ_self k, h, fun k' hk' _ ↦ Nat.le_of_lt_succ hk'⟩
  · refine congrArg (Finset.sum · ζ) (Finset.ext fun k ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_range]
    have hne {k' : ℕ} (h' : Site μ j l k') : k' ≠ i := fun he ↦ h (he ▸ h')
    constructor
    · rintro ⟨hk, hs, hk'⟩
      have := hne hs
      exact ⟨by omega, hs, fun k' h' ↦ hk' k' (by omega)⟩
    · rintro ⟨hk, hs, hk'⟩
      exact ⟨by omega, hs, fun k' h' hs' ↦ hk' k' (by have := hne hs'; omega) hs'⟩

/-- The transposed reading of `ψ` at a site. -/
private theorem transposed_reading (ψ : H) {a l i : ℕ} (h : Site μ (a + 1) l i) :
    rowReading K μ.transpose (l + 1) a (transposeTangent K μ ψ) (μ.rowLen i - (a + 1)) =
      arrowCoefficient ψ (i + l + 1, μ.rowLen i - (a + 1)) (i, μ.rowLen i - 1) := by
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  set c := μ.rowLen i - (a + 1) with hc
  have hlen : μ.colLen c = i + l + 1 := by
    refine le_antisymm (le_of_not_gt fun h ↦ h₃ ⟨h₁, ?_⟩) ?_
    · exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h)
    · exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h₂)
  have hca : c + a = μ.rowLen i - 1 := by omega
  have hsub : i + l + 1 - (l + 1) = i := by omega
  have he : Eligible μ.transpose (l + 1) a c := by
    refine ⟨by rw [YoungDiagram.rowLen_transpose, hlen]; omega, ?_⟩
    rw [YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose, hlen, hsub, hca]
    exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  rw [rowReading_eq _ he, YoungDiagram.rowLen_transpose, hlen, hsub, hca]
  exact arrowCoefficient_transpose ψ (i + l + 1, c) (i, μ.rowLen i - 1)

/-- The coefficient in the image of the monomial `x^(μ_{i+l+1}) y^(i+l+1)` under `ψ` is the
transposed reading at the last site up to row `i`, since it does not change at the other rows. -/
private theorem upper_coefficient {ψ : H} {a l : ℕ} {ζ : ℕ → K}
    (hζ : ∀ i, Site μ (a + 1) l i → ζ i =
      arrowCoefficient ψ (i + l + 1, μ.rowLen i - (a + 1)) (i, μ.rowLen i - 1)) (i : ℕ)
    (hi : μ.rowLen (i + l + 1) + a < μ.rowLen i) :
    arrowCoefficient ψ (i + l + 1, μ.rowLen (i + l + 1)) (i, μ.rowLen (i + l + 1) + a) =
      lastValue μ (a + 1) l ζ (i + 1) := by
  have hshift (c : ℕ) (hc : μ.rowLen (i + l + 1) ≤ c) (hc' : c + a < μ.rowLen i) :
      arrowCoefficient ψ (i + l + 1, μ.rowLen (i + l + 1)) (i, μ.rowLen (i + l + 1) + a) =
        arrowCoefficient ψ (i + l + 1, c) (i, c + a) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
    rw [add_right_comm _ d a]
    exact (arrowCoefficient_add (e := (0, d)) ψ (rowEnd_notMem _)
      (YoungDiagram.mem_iff_lt_rowLen.mpr (by change _ + a + d < μ.rowLen i; omega))).symm
  rw [lastValue_succ]
  split_ifs with hs
  · rw [hζ i hs, hshift (μ.rowLen i - (a + 1)) (by omega) (by omega)]
    congr 2
    omega
  have he : μ.rowLen (i + l) + a < μ.rowLen i := by
    by_contra h
    exact hs ⟨⟨by omega, by omega⟩, fun h' ↦ by have := h'.2; omega⟩
  rw [hshift _ (μ.rowLen_anti _ _ (Nat.le_succ _)) he]
  cases i with
  | zero =>
    rw [show lastValue μ (a + 1) l ζ 0 = 0 by simp [lastValue]]
    exact arrowCoefficient_add_eq_zero (e := (1, 0)) ψ (rowEnd_notMem _)
      fun h ↦ Nat.not_succ_le_zero _ h.1
  | succ i =>
    have hl : i + 1 + l = i + l + 1 := by omega
    rw [hl] at he ⊢
    have hi' := he.trans_le (μ.rowLen_anti _ _ (Nat.le_succ i))
    rw [← upper_coefficient hζ i hi']
    exact arrowCoefficient_add (s := (i + l + 1, μ.rowLen (i + l + 1)))
      (t := (i, μ.rowLen (i + l + 1) + a)) (e := (1, 0)) ψ (rowEnd_notMem _)
      (YoungDiagram.mem_iff_lt_rowLen.mpr he)

private theorem sum_single_target {φ : H} {s t₀ : ℕ × ℕ}
    (h : ∀ t ≠ t₀, arrowCoefficient φ s t = 0) (g : ℕ × ℕ → K) :
    ∑ t : StandardCell μ, arrowCoefficient φ s t * g t = arrowCoefficient φ s t₀ * g t₀ := by
  by_cases ht : t₀ ∈ μ
  · refine Finset.sum_eq_single_of_mem (⟨t₀, ht⟩ : StandardCell μ) (Finset.mem_univ _)
      fun t _ hne ↦ ?_
    rw [h _ fun he ↦ hne (Subtype.ext he), zero_mul]
  · rw [arrowCoefficient_of_notMem φ s ht, zero_mul]
    exact Finset.sum_eq_zero fun t _ ↦ by rw [h _ fun he ↦ ht (he ▸ t.2), zero_mul]

variable {a l : ℕ}

private theorem sum_of_standard {φ ψ : H} (s : ℕ × ℕ) (h : s + (0, 1) ∈ μ) :
    ∑ t : StandardCell μ,
      arrowCoefficient φ (s + (0, 1)) t * arrowCoefficient ψ (t.1 + (1, 0)) s = 0 :=
  Finset.sum_eq_zero fun t _ ↦ by rw [arrowCoefficient_of_mem φ _ h, zero_mul]

/-- A row contributes to the trace of `dX(φ) dY(ψ)` if and only if it is a site. -/
private theorem lower_term {φ : H} (hφ : φ ∈ homogeneousSector K μ (-((a + 1 : ℕ) : ℤ)) l)
    (ψ : H) (i : ℕ) :
    ∑ t : StandardCell μ, arrowCoefficient φ (i, μ.rowLen i) t *
        arrowCoefficient ψ (t.1 + (1, 0)) (i, μ.rowLen i - 1) =
      if Site μ (a + 1) l i then rowReading K μ (a + 1) l φ i *
        arrowCoefficient ψ (i + l + 1, μ.rowLen i - (a + 1)) (i, μ.rowLen i - 1) else 0 := by
  rw [sum_single_target (t₀ := (i + l, μ.rowLen i - (a + 1))) (fun t ht ↦ ?_)
    fun t ↦ arrowCoefficient ψ (t + (1, 0)) (i, μ.rowLen i - 1)]
  · by_cases he : Eligible μ (a + 1) l i
    · rw [← rowReading_eq φ he]
      split_ifs with hs
      · rfl
      · have hl : Link μ (a + 1) l i := by_contra fun h ↦ hs ⟨he, h⟩
        have hm : (i + l, μ.rowLen i - (a + 1)) + (1, 0) ∈ μ :=
          YoungDiagram.mem_iff_lt_rowLen.mpr hl.2
        rw [arrowCoefficient_of_mem ψ _ hm, mul_zero]
    · rw [ite_eq_right fun hs : Site μ (a + 1) l i ↦ he hs.1]
      by_cases ha : a + 1 ≤ μ.rowLen i
      · rw [arrowCoefficient_of_notMem φ _ fun h ↦ he ⟨ha, YoungDiagram.mem_iff_lt_rowLen.mp h⟩,
          zero_mul]
      · rw [arrowCoefficient_eq_zero hφ (by dsimp only; omega), zero_mul]
  · refine arrowCoefficient_eq_zero hφ fun h ↦ ht (Prod.ext ?_ ?_) <;> dsimp only at h ⊢ <;> omega

/-- The image of the monomial `x^(μ_{i+l}+a) y^i` under `φ` contains the last monomial of row
`i + l` with coefficient the reading of `φ` at row `i`. -/
private theorem lower_coefficient (φ : H) {i : ℕ} (h : 0 < μ.rowLen (i + l)) :
    arrowCoefficient φ (i, μ.rowLen (i + l) + a) (i + l, μ.rowLen (i + l) - 1) =
      rowReading K μ (a + 1) l φ i := by
  by_cases h₁ : μ.rowLen (i + l) + a < μ.rowLen i
  · rw [arrowCoefficient_of_mem φ _ (YoungDiagram.mem_iff_lt_rowLen.mpr h₁),
      rowReading_of_not_eligible _ _ _ _ _ fun he ↦ by have := he.2; omega]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (not_lt.mp h₁)
  rw [hd]
  by_cases h₂ : a + 1 ≤ μ.rowLen i
  · have hm : (i + l, μ.rowLen i - (a + 1) + d) ∈ μ :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    rw [rowReading_eq φ ⟨h₂, by omega⟩,
      show μ.rowLen (i + l) - 1 = μ.rowLen i - (a + 1) + d by omega]
    exact arrowCoefficient_add (t := (i + l, _)) (e := (0, d)) φ (rowEnd_notMem i) hm
  · rw [rowReading_of_not_eligible _ _ _ _ _ fun he ↦ h₂ he.1]
    exact arrowCoefficient_add_eq_zero (e := (0, d)) φ (rowEnd_notMem i) fun h ↦ by
      have : d ≤ μ.rowLen (i + l) - 1 := h.2
      omega

/-- The row `r = i + l + 1` contributes to the trace of `dX(ψ) dY(φ)` the reading of `φ` at
row `i + 1` times the reading of `ψ` at the last site up to row `i`. -/
private theorem upper_term (φ : H) {ψ : H}
    (hψ : ψ ∈ homogeneousSector K μ a (-((l + 1 : ℕ) : ℤ))) {ζ : ℕ → K}
    (hζ : ∀ i, Site μ (a + 1) l i → ζ i =
      arrowCoefficient ψ (i + l + 1, μ.rowLen i - (a + 1)) (i, μ.rowLen i - 1)) (r : ℕ)
    (hr : r < μ.colLen 0) :
    ∑ t : StandardCell μ, arrowCoefficient ψ (r, μ.rowLen r) t *
        arrowCoefficient φ (t.1 + (1, 0)) (r, μ.rowLen r - 1) =
      if r < l + 1 then 0 else if Link μ (a + 1) l (r - (l + 1)) then 0 else
        rowReading K μ (a + 1) l φ (r - (l + 1) + 1) *
          lastValue μ (a + 1) l ζ (r - (l + 1) + 1) := by
  rw [sum_single_target (t₀ := (r - (l + 1), μ.rowLen r + a)) (fun t ht ↦ ?_)
    fun t ↦ arrowCoefficient φ (t + (1, 0)) (r, μ.rowLen r - 1)]
  · split_ifs with h h'
    · rw [arrowCoefficient_eq_zero hψ (by dsimp only; omega), zero_mul]
    all_goals
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp h)
      rw [Nat.add_sub_cancel] at *
      change ¬ k + l + 1 < l + 1 at h
      change arrowCoefficient ψ (k + l + 1, μ.rowLen (k + l + 1)) (k, μ.rowLen (k + l + 1) + a) *
        arrowCoefficient φ (k + 1, μ.rowLen (k + l + 1) + a)
          (k + l + 1, μ.rowLen (k + l + 1) - 1) = _
    · have := h'.1
      have := h'.2
      rw [arrowCoefficient_of_notMem ψ _ fun h ↦ by
        have := YoungDiagram.mem_iff_lt_rowLen.mp h; omega, zero_mul]
    · have hl : k + l + 1 = k + 1 + l := by omega
      have hpos := (rowLen_pos_iff_lt_height μ _).mpr hr
      change 0 < μ.rowLen (k + l + 1) at hpos
      rw [hl, lower_coefficient φ (hl ▸ hpos), ← hl, mul_comm]
      by_cases hk : μ.rowLen (k + l + 1) + a < μ.rowLen k
      · rw [upper_coefficient hζ k hk]
      · have : ¬ Eligible μ (a + 1) l (k + 1) := fun he ↦ h' ⟨by
          have := he.1; have := μ.rowLen_anti k (k + 1) (Nat.le_succ k); omega, by omega⟩
        rw [rowReading_of_not_eligible _ _ _ _ _ this, zero_mul, zero_mul]
  · refine arrowCoefficient_eq_zero hψ fun h ↦ ht (Prod.ext ?_ ?_) <;> dsimp only at h ⊢ <;> omega

private theorem sum_shift (F : ℕ → K) (N m : ℕ) (hF : ∀ k, N ≤ k + m → F k = 0) :
    ∑ r ∈ Finset.range N, (if r < m then 0 else F (r - m)) = ∑ k ∈ Finset.range N, F k := by
  rw [Finset.sum_subset (Finset.range_subset_range.mpr (Nat.le_add_left N m)),
    Finset.sum_range_add,
    Finset.sum_eq_zero fun i hi ↦ ite_eq_left (Finset.mem_range.mp hi), zero_add]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  · intro r _ hr
    rw [Finset.mem_range] at hr
    split_ifs
    · rfl
    · exact hF _ (by omega)

/-- The sum over the rows telescopes. -/
private theorem telescope {φ : H} (hφ : φ ∈ lowerSector K μ (a + 1) l) (ζ : ℕ → K) :
    ∑ k ∈ Finset.range (μ.colLen 0), (if Link μ (a + 1) l k then 0 else
        rowReading K μ (a + 1) l φ (k + 1) * lastValue μ (a + 1) l ζ (k + 1)) =
      ∑ i ∈ Finset.range (μ.colLen 0), if Site μ (a + 1) l i then
        rowReading K μ (a + 1) l φ i * lastValue μ (a + 1) l ζ i else 0 := by
  let t (i : ℕ) := rowReading K μ (a + 1) l φ i * lastValue μ (a + 1) l ζ i
  have hz {i : ℕ} (h : ¬ Eligible μ (a + 1) l i) : t i = 0 := by
    change rowReading K μ (a + 1) l φ i * _ = 0
    rw [rowReading_of_not_eligible _ _ _ _ _ h, zero_mul]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
    ((Finset.sum_range_sub t _).trans ?_)
  · change (if _ then 0 else t (i + 1)) - (if _ then t i else 0) = _
    by_cases hl : Link μ (a + 1) l i
    · rw [ite_eq_left hl, ite_eq_right fun hs : Site μ (a + 1) l i ↦ hs.2 hl, sub_zero, eq_comm,
        sub_eq_zero]
      change _ * _ = _ * _
      rw [lastValue_succ, ite_eq_right fun hs : Site μ (a + 1) l i ↦ hs.2 hl,
        lowerSector_reading_eq_next K μ (a + 1) l ⟨φ, hφ⟩ i hl]
    · rw [ite_eq_right hl]
      split_ifs with hs
      · rfl
      · rw [hz fun he ↦ hs ⟨he, hl⟩]
  · rw [hz fun he ↦ lt_irrefl _ he.lt_height]
    change 0 - _ * lastValue μ (a + 1) l ζ 0 = 0
    simp [lastValue]

end Rows

/-- The trace form of tangent vectors `φ` and `ψ` of degrees `(-a-1,l)` and `(a,-l-1)`
in terms of their readings `ξ` and `ζ` at the sites. If the sites are numbered from top
to bottom, then the form is the sum of `ξ_m (ζ_m - ζ_{m-1})` with `ζ_0 = 0`. -/
theorem monomialTraceForm_eq_readings (K : Type*) [Field K] (μ : YoungDiagram) (a l : ℕ) (φ ψ)
    (hφ : φ ∈ lowerSector K μ (a + 1) l)
    (hψ : ψ ∈ homogeneousSector K μ a (-((l + 1 : ℕ) : ℤ))) :
    let ζ (i : ℕ) :=
      rowReading K μ.transpose (l + 1) a (transposeTangent K μ ψ) (μ.rowLen i - (a + 1))
    monomialTraceForm K μ φ ψ = ∑ i ∈ Finset.range (μ.colLen 0),
      if Site μ (a + 1) l i then rowReading K μ (a + 1) l φ i * (ζ i -
        ∑ k ∈ (Finset.range i).filter fun k ↦ Site μ (a + 1) l k ∧
          ∀ k' < i, Site μ (a + 1) l k' → k' ≤ k, ζ k) else 0 := by
  intro ζ
  have hφ' := lowerSector_eq_homogeneousSector K μ (a + 1) l ▸ hφ
  have hζ (i : ℕ) (h : Site μ (a + 1) l i) : ζ i = _ := transposed_reading ψ h
  have hend {i : ℕ} (hi : i ∈ Finset.range (μ.colLen 0)) :
      (i, μ.rowLen i - 1) + (0, 1) = (i, μ.rowLen i) :=
    Prod.ext rfl (Nat.sub_add_cancel ((rowLen_pos_iff_lt_height μ i).mpr (Finset.mem_range.mp hi)))
  let F (k : ℕ) := if Link μ (a + 1) l k then 0 else
    rowReading K μ (a + 1) l φ (k + 1) * lastValue μ (a + 1) l ζ (k + 1)
  have h₁ : ∑ s : StandardCell μ, ∑ t : StandardCell μ,
      arrowCoefficient φ (s.1 + (0, 1)) t * arrowCoefficient ψ (t.1 + (1, 0)) s =
      ∑ i ∈ Finset.range (μ.colLen 0),
        if Site μ (a + 1) l i then rowReading K μ (a + 1) l φ i * ζ i else 0 := by
    refine (sum_rowEnds _ sum_of_standard).trans (Finset.sum_congr rfl fun i hi ↦ ?_)
    rw [hend hi, lower_term hφ' ψ]
    split_ifs with h
    · rw [hζ i h]
    · rfl
  have h₂ : ∑ s : StandardCell μ, ∑ t : StandardCell μ,
      arrowCoefficient ψ (s.1 + (0, 1)) t * arrowCoefficient φ (t.1 + (1, 0)) s =
      ∑ k ∈ Finset.range (μ.colLen 0), F k := by
    refine (sum_rowEnds _ sum_of_standard).trans
      ((Finset.sum_congr rfl fun r hr ↦ ?_).trans (sum_shift F _ (l + 1) fun k hk ↦ ?_))
    · rw [hend hr]
      exact upper_term φ hψ hζ r (Finset.mem_range.mp hr)
    · have hk' : μ.rowLen (k + 1 + l) = 0 := rowLen_eq_zero_of_height μ (by omega)
      have hn : ¬ Eligible μ (a + 1) l (k + 1) := fun he ↦ by have := he.2; omega
      change (if _ then 0 else rowReading K μ (a + 1) l φ (k + 1) * _) = 0
      rw [rowReading_of_not_eligible _ _ _ _ _ hn, zero_mul, ite_self]
  rw [monomialTraceForm_eq_sum, h₁, h₂, telescope hφ ζ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · rw [mul_sub]; rfl
  · exact sub_zero 0

/-- The formula for the trace form in terms of the readings, with a sign that does not depend
on the diagram, the degrees and the tangent vectors. -/
theorem exists_monomialTraceForm_eq_readings (K : Type*) [Field K] : ∃ ε : K, ε * ε = 1 ∧
    ∀ (μ : YoungDiagram) (a l : ℕ) (φ ψ), φ ∈ lowerSector K μ (a + 1) l →
      ψ ∈ homogeneousSector K μ a (-((l + 1 : ℕ) : ℤ)) →
      let ζ (i : ℕ) :=
        rowReading K μ.transpose (l + 1) a (transposeTangent K μ ψ) (μ.rowLen i - (a + 1))
      monomialTraceForm K μ φ ψ = ε * ∑ i ∈ Finset.range (μ.colLen 0),
        if Site μ (a + 1) l i then rowReading K μ (a + 1) l φ i * (ζ i -
          ∑ k ∈ (Finset.range i).filter fun k ↦ Site μ (a + 1) l k ∧
            ∀ k' < i, Site μ (a + 1) l k' → k' ≤ k, ζ k) else 0 :=
  ⟨1, one_mul 1, fun μ a l φ ψ hφ hψ ↦
    (monomialTraceForm_eq_readings K μ a l φ ψ hφ hψ).trans (one_mul _).symm⟩

section Cells

variable {T : DiagramTriple} {a l : ℕ}

private theorem site_cell (s : hookCells T a l) : Site (T.diagram s.1.1) (a + 1) l s.1.2.1 ∧
    s.1.2.2 = (T.diagram s.1.1).rowLen s.1.2.1 - (a + 1) := by
  obtain ⟨⟨r, i, j⟩, hs⟩ := s
  obtain ⟨hm, hh⟩ := mem_hookCells.mp hs
  have h : arm (T.diagram r) (i, j) + (j + 1) = (T.diagram r).rowLen i := arm_add_column hm
  have ha : arm (T.diagram r) (i, j) = a := congrArg Prod.fst hh
  have hj : j = (T.diagram r).rowLen i - (a + 1) := by omega
  subst hj
  exact ⟨(site_iff_hook_cell _ (Nat.succ_pos a)).mpr ⟨hm, hh⟩, rfl⟩

private def siteCell {r : Role} {i : ℕ} (h : Site (T.diagram r) (a + 1) l i) : hookCells T a l :=
  ⟨(r, (i, (T.diagram r).rowLen i - (a + 1))),
    mem_hookCells.mpr ((site_iff_hook_cell _ (Nat.succ_pos a)).mp h)⟩

private theorem cell_ext {s t : hookCells T a l} (hr : s.1.1 = t.1.1) (hi : s.1.2.1 = t.1.2.1) :
    s = t :=
  Subtype.ext (Prod.ext hr (Prod.ext hi (by rw [(site_cell s).2, (site_cell t).2, hr, hi])))

private theorem content_lt {s t : hookCells T a l} (hr : s.1.1 = t.1.1) :
    content s.1 < content t.1 ↔ t.1.2.1 < s.1.2.1 := by
  have hs := (site_cell s).1.1.1
  have ht := (site_cell t).1.1.1
  have hs' := (site_cell s).2
  have ht' := (site_cell t).2
  rw [hr] at hs hs'
  simp only [content]
  constructor <;> intro h
  · by_contra h'
    have := (T.diagram t.1.1).rowLen_anti _ _ (not_lt.mp h')
    omega
  · have := (T.diagram t.1.1).rowLen_anti _ _ h.le
    omega

/-- The sum over the cells of a hook is the sum over the sites of the three diagrams. -/
private theorem sum_hookCells {M : Type*} [AddCommMonoid M] (f : Role → ℕ → M) :
    ∑ s : hookCells T a l, f s.1.1 s.1.2.1 = ∑ r, ∑ i ∈ Finset.range ((T.diagram r).colLen 0),
      if Site (T.diagram r) (a + 1) l i then f r i else 0 := by
  simp only [← Finset.sum_filter]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun s _ ↦ ⟨s.1.1, s.1.2.1⟩) (fun s _ ↦ ?_) (fun s _ t _ h ↦ ?_)
    (fun x hx ↦ ?_) fun _ _ ↦ rfl
  · have h := (site_cell s).1
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.1.lt_height, h⟩⟩
  · rw [Sigma.mk.injEq] at h
    exact cell_ext h.1 (eq_of_heq h.2)
  · exact ⟨siteCell (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2, Finset.mem_univ _, rfl⟩

/-- The cell `t` is the next cell above `s` in the same diagram. -/
private def IsAbove (t s : hookCells T a l) : Prop :=
  t.1.1 = s.1.1 ∧ t.1.2.1 < s.1.2.1 ∧ ∀ u : hookCells T a l, u.1.1 = s.1.1 →
    u.1.2.1 < s.1.2.1 → u.1.2.1 ≤ t.1.2.1

private instance (t s : hookCells T a l) : Decidable (IsAbove t s) := by
  unfold IsAbove; infer_instance

private theorem lastValue_eq {K : Type*} [Field K] (ζ : Role → ℕ → K) (s : hookCells T a l) :
    lastValue (T.diagram s.1.1) (a + 1) l (ζ s.1.1) s.1.2.1 =
      ∑ t : hookCells T a l, if IsAbove t s then ζ t.1.1 t.1.2.1 else 0 := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun t _ ↦ t.1.2.1) (fun t ht ↦ ?_) (fun t ht t' ht' h ↦ ?_)
    (fun k hk ↦ ?_) fun t ht ↦ ?_
  · obtain ⟨hr, hlt, hmax⟩ := (Finset.mem_filter.mp ht).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hr ▸ (site_cell t).1, fun k hk hs ↦ ?_⟩
    exact hmax (siteCell hs) rfl hk
  · exact cell_ext ((Finset.mem_filter.mp ht).2.1.trans (Finset.mem_filter.mp ht').2.1.symm) h
  · obtain ⟨hk, hs, hmax⟩ := Finset.mem_filter.mp hk
    refine ⟨siteCell hs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Finset.mem_range.mp hk,
      fun u hu hlt ↦ hmax _ hlt (hu ▸ (site_cell u).1)⟩, rfl⟩
  · rw [(Finset.mem_filter.mp ht).2.1]

private abbrev Next (s j : hookCells T a l) : Prop :=
  IsNext (fun s : hookCells T a l ↦ s.1.1) (fun s ↦ content s.1) s j

private abbrev First (j : hookCells T a l) : Prop :=
  IsFirst (fun s : hookCells T a l ↦ s.1.1) (fun s ↦ content s.1) j

private abbrev Pred (j s : hookCells T a l) : Prop := IsPredecessor (cellPosition T) j s

private theorem precedes_output {s t : hookCells T a l} (hs : s.1.1 = .output) :
    Precedes (cellPosition T t) (cellPosition T s) ↔ t.1.1 = .output ∧ s.1.2.1 < t.1.2.1 := by
  obtain ⟨⟨r, i, j⟩, _⟩ := s
  obtain ⟨⟨r', i', j'⟩, _⟩ := t
  obtain rfl : r = .output := hs
  cases r' <;> simp [Precedes, cellPosition]

private theorem precedes_input {s t : hookCells T a l} (hs : s.1.1 ≠ .output) :
    Precedes (cellPosition T t) (cellPosition T s) ↔
      t.1.1 = .output ∨ t.1.1 = s.1.1 ∧ t.1.2.1 < s.1.2.1 := by
  obtain ⟨⟨r, i, j⟩, _⟩ := s
  obtain ⟨⟨r', i', j'⟩, _⟩ := t
  cases r <;> cases r' <;> simp_all [Precedes, cellPosition]

private theorem isPredecessor_output {s j : hookCells T a l} (hs : s.1.1 = .output) :
    Pred j s ↔ Next s j := by
  simp only [IsPredecessor, IsNext, precedes_output hs, and_assoc]
  refine and_congr_right fun hj ↦ ?_
  rw [content_lt (hj.trans hs.symm)]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  rw [and_imp]
  refine forall_congr' fun hk ↦ ?_
  rw [content_lt (hk.trans hs.symm), precedes_output hk, ← not_lt, content_lt (hj.trans hk.symm)]
  simp [hj]

private theorem isPredecessor_above {s t j : hookCells T a l} (hs : s.1.1 ≠ .output)
    (ht : IsAbove t s) : Pred j s ↔ j = t := by
  have ht' : t.1.1 ≠ .output := ht.1 ▸ hs
  rw [Pred, IsPredecessor, precedes_input hs]
  constructor
  · rintro ⟨hj, hmax⟩
    have h := hmax t ((precedes_input hs).mpr (.inr ⟨ht.1, ht.2.1⟩))
    rw [precedes_input ht', not_or, not_and, not_lt] at h
    obtain ⟨hr, hlt⟩ := hj.resolve_left h.1
    exact cell_ext (hr.trans ht.1.symm) (le_antisymm (ht.2.2 j hr hlt) (h.2 (hr.trans ht.1.symm)))
  · rintro rfl
    refine ⟨.inr ⟨ht.1, ht.2.1⟩, fun k hk h ↦ ?_⟩
    rcases (precedes_input hs).mp hk with hk | hk
    · exact ht' ((precedes_output hk).mp h).1
    · rw [precedes_input (hk.1 ▸ hs)] at h
      exact absurd (h.resolve_left ht').2 (not_lt.mpr (ht.2.2 k hk.1 hk.2))

private theorem exists_isAbove {s t : hookCells T a l} (hr : t.1.1 = s.1.1)
    (hlt : t.1.2.1 < s.1.2.1) : ∃ u, IsAbove u s := by
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun u : hookCells T a l ↦
    u.1.1 = s.1.1 ∧ u.1.2.1 < s.1.2.1) (fun u ↦ u.1.2.1) ⟨t, by simp [hr, hlt]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hmax
  exact ⟨u, hu.1, hu.2, fun v h h' ↦ hmax v ⟨h, h'⟩⟩

private theorem isPredecessor_first {s j : hookCells T a l} (hs : s.1.1 ≠ .output)
    (ht : ¬ ∃ t, IsAbove t s) : Pred j s ↔ First j := by
  have h (k : hookCells T a l) : Precedes (cellPosition T k) (cellPosition T s) ↔
      k.1.1 = .output := by
    rw [precedes_input hs, or_iff_left]
    exact fun h ↦ ht (exists_isAbove h.1 h.2)
  simp only [IsPredecessor, IsFirst, h]
  refine and_congr_right fun hj ↦ forall_congr' fun k ↦ forall_congr' fun hk ↦ ?_
  rw [precedes_output hk, ← not_lt, content_lt (hj.trans hk.symm)]
  simp [hj]

private theorem isNext_above {s t j : hookCells T a l} (hs : s.1.1 = .output)
    (ht : IsAbove t s) : Next t j ↔ j = s := by
  have ht' : t.1.1 = .output := ht.1.trans hs
  constructor
  · rintro ⟨hj, hlt, hmax⟩
    have h := hmax s hs ((content_lt ht.1.symm).mpr ht.2.1)
    rw [← not_lt, content_lt (hj.trans hs.symm), not_lt] at h
    refine cell_ext (hj.trans hs.symm) (h.antisymm (not_lt.mp fun h' ↦ ?_))
    have := ht.2.2 j (hj.trans hs.symm) h'
    have := (content_lt (hj.trans ht'.symm)).mp hlt
    omega
  · rintro rfl
    refine ⟨hs, (content_lt ht.1.symm).mpr ht.2.1, fun k hk hlt ↦ ?_⟩
    rw [← not_lt, content_lt (hs.trans hk.symm)]
    intro h
    have := ht.2.2 k (hk.trans hs.symm) h
    have := (content_lt (hk.trans ht'.symm)).mp hlt
    omega

private theorem isFirst_iff {s j : hookCells T a l} (hs : s.1.1 = .output)
    (ht : ¬ ∃ t, IsAbove t s) : First j ↔ j = s := by
  have h (k : hookCells T a l) (hk : k.1.1 = .output) : s.1.2.1 ≤ k.1.2.1 :=
    not_lt.mp fun h ↦ ht (exists_isAbove (hk.trans hs.symm) h)
  constructor
  · rintro ⟨hj, hmax⟩
    have h' := hmax s hs
    rw [← not_lt, content_lt (hj.trans hs.symm), not_lt] at h'
    exact cell_ext (hj.trans hs.symm) (h'.antisymm (h j hj))
  · rintro rfl
    refine ⟨hs, fun k hk ↦ ?_⟩
    rw [← not_lt, content_lt (hs.trans hk.symm), not_lt]
    exact h k hk

variable {K : Type*} [Field K]

private theorem hookShift_mulVec (w : hookCells T a l → K) (s : hookCells T a l) :
    ((hookShift T a l).map (Int.cast : ℤ → K) *ᵥ w) s =
      (if s.1.1 = .output then ∑ j, (if Next s j then w j else 0) else w s) -
        ∑ j, if First j then w j else 0 := by
  simp only [Matrix.mulVec, dotProduct, map_apply, hookShift, shift, of_apply, Int.cast_sub,
    sub_mul, Finset.sum_sub_distrib]
  congr 1
  · split_ifs <;> simp
  · simp

/-- The map `J` turns the differences along each diagram into the differences in the
definition of the form `E`, up to the sign of the diagram. -/
private theorem signed_difference (w : hookCells T a l → K) (s : hookCells T a l) :
    let ζ := (hookShift T a l).map (Int.cast : ℤ → K) *ᵥ w
    roleTraceSign K s.1.1 * (ζ s - ∑ t, if IsAbove t s then ζ t else 0) =
      w s - ∑ j, if Pred j s then w j else 0 := by
  have hu {p : hookCells T a l → Prop} [DecidablePred p] {t} (h : ∀ j, p j ↔ j = t)
      (v : hookCells T a l → K) : (∑ j, if p j then v j else 0) = v t := by simp [h]
  have hab {t t'} (h : IsAbove t s) : IsAbove t' s ↔ t' = t :=
    ⟨fun h' ↦ cell_ext (h'.1.trans h.1.symm)
      (le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)), fun h' ↦ h' ▸ h⟩
  intro ζ
  by_cases hs : s.1.1 = .output
  · have hsign : roleTraceSign K s.1.1 = -1 := by rw [hs]; rfl
    simp only [isPredecessor_output hs]
    by_cases ht : ∃ t, IsAbove t s
    · obtain ⟨t, ht⟩ := ht
      rw [hsign, hu fun j ↦ hab ht]
      simp only [ζ, hookShift_mulVec, ite_eq_left hs, ite_eq_left (ht.1.trans hs)]
      rw [hu fun j ↦ isNext_above hs ht]
      ring
    · rw [hsign, Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun h ↦ ht ⟨t, h⟩]
      simp only [ζ, hookShift_mulVec, ite_eq_left hs]
      rw [hu fun j ↦ isFirst_iff hs ht]
      ring
  · have hsign : roleTraceSign K s.1.1 = 1 := by
      generalize s.1.1 = r at hs
      cases r <;> first | rfl | exact absurd rfl hs
    by_cases ht : ∃ t, IsAbove t s
    · obtain ⟨t, ht⟩ := ht
      rw [hsign, hu fun j ↦ hab ht, hu fun j ↦ isPredecessor_above hs ht]
      simp only [ζ, hookShift_mulVec, ite_eq_right hs, ite_eq_right (ht.1 ▸ hs)]
      ring
    · rw [hsign, Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun h ↦ ht ⟨t, h⟩]
      simp only [ζ, hookShift_mulVec, ite_eq_right hs, isPredecessor_first hs ht]
      ring

private theorem rowForm_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (pos : ι → Position)
    (v w : ι → K) : rowForm pos K v w =
      ∑ i, v i * (w i - ∑ j, if IsPredecessor pos j i then w j else 0) := by
  simp [rowForm, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, sub_mul]

end Cells

/-- For a triple of diagrams, the symplectic form of vectors `φ` and `ψ` of degrees
`(-a-1,l)` and `(a,-l-1)` is `E(ξ, J⁻¹ζ)`, where `ξ` and `ζ` are the readings of `φ` and
of the transpose of `ψ`. -/
theorem familyTraceForm_eq_rowForm {K : Type*} [Field K] {T : DiagramTriple} {a l : ℕ}
    {φ ψ : DiagramTangentFamily K T.diagram}
    (hφ : φ ∈ tangentFamilySector K T.diagram (-((a + 1 : ℕ) : ℤ)) l)
    (hψ : ψ ∈ tangentFamilySector K T.diagram a (-((l + 1 : ℕ) : ℤ)))
    {w : hookCells T a l → K} (hw : (hookShift T a l).map (Int.cast : ℤ → K) *ᵥ w =
      cellReading K T.transpose l a (transposeFamily K T ψ) ∘ transposeEquiv T a l) :
    familyTraceForm K T.diagram (roleTraceSign K) φ ψ =
      rowForm (cellPosition T) K (cellReading K T a l φ) w := by
  let ζ (r : Role) (i : ℕ) := rowReading K (T.diagram r).transpose (l + 1) a
    (transposeTangent K (T.diagram r) (ψ r)) ((T.diagram r).rowLen i - (a + 1))
  have hζ (s : hookCells T a l) :
      ((hookShift T a l).map (Int.cast : ℤ → K) *ᵥ w) s = ζ s.1.1 s.1.2.1 := by
    have h := (site_cell s).2
    rw [hw]
    change rowReading K (T.transpose.diagram s.1.1) (l + 1) a (transposeFamily K T ψ s.1.1)
      s.1.2.2 = _
    rw [h]
    generalize s.1.1 = r
    cases r <;> rfl
  let f (r : Role) (i : ℕ) := roleTraceSign K r * (rowReading K (T.diagram r) (a + 1) l (φ r) i *
    (ζ r i - lastValue (T.diagram r) (a + 1) l (ζ r) i))
  have h (r : Role) : roleTraceSign K r * monomialTraceForm K (T.diagram r) (φ r) (ψ r) =
      ∑ i ∈ Finset.range ((T.diagram r).colLen 0),
        if Site (T.diagram r) (a + 1) l i then f r i else 0 := by
    have hφ' := (mem_tangentFamilySector K T.diagram _ _ φ).mp hφ r
    rw [← lowerSector_eq_homogeneousSector] at hφ'
    rw [monomialTraceForm_eq_readings K _ a l _ _ hφ'
      ((mem_tangentFamilySector K T.diagram _ _ ψ).mp hψ r), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_ite, mul_zero]
    rfl
  rw [familyTraceForm_apply, Finset.sum_congr rfl fun r _ ↦ h r, ← sum_hookCells, rowForm_eq_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hd := signed_difference w s
  simp only [hζ, ← lastValue_eq] at hd
  rw [← hd, mul_left_comm]
  rfl

/-- The formula for triples, with a sign that does not depend on the triple, the hook and the
tangent vectors. -/
theorem exists_familyTraceForm_eq_rowForm (K : Type*) [Field K] : ∃ ε : K, ε * ε = 1 ∧
    ∀ (T : DiagramTriple) (a l : ℕ) (φ ψ : DiagramTangentFamily K T.diagram)
      (w : hookCells T a l → K),
      φ ∈ tangentFamilySector K T.diagram (-((a + 1 : ℕ) : ℤ)) l →
      ψ ∈ tangentFamilySector K T.diagram a (-((l + 1 : ℕ) : ℤ)) →
      (hookShift T a l).map (Int.cast : ℤ → K) *ᵥ w =
        cellReading K T.transpose l a (transposeFamily K T ψ) ∘ transposeEquiv T a l →
      familyTraceForm K T.diagram (roleTraceSign K) φ ψ =
        ε * rowForm (cellPosition T (a := a) (l := l)) K (cellReading K T a l φ) w :=
  ⟨1, one_mul 1, fun _ _ _ _ _ _ hφ hψ hw ↦
    (familyTraceForm_eq_rowForm hφ hψ hw).trans (one_mul _).symm⟩

end QtSelection.ContentRule
