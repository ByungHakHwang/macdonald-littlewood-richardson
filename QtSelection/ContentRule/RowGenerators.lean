import QtSelection.ContentRule.GraphTangents
import QtSelection.ContentRule.LiftedRows
import QtSelection.ContentRule.TracePairing

/-!
# Generators of the points that lift two tangent vectors

Let the Littlewood–Richardson coefficient of a triple of diagrams be one. We consider a vector `z`
of the row space of index `j` at the leg `L` and a vector `w` that is orthogonal to the row space of
index `k` for the form `[z, w] = ∑ σ (z i - z (i + 1)) w i`.

The vector `z` gives a tangent vector `φ` of the union graph of degree `(-j, L)`, whose value at the
monomial `x ^ η_i y ^ i` after the row `i` of the diagram `η` is `z i x ^ (η_i - j) y ^ (i + L)`.
Similarly, `w` gives a homomorphism `ψ` of degree `(k - 1, -L - 1)` for each diagram, since the
vectors supported on the arbitrary coordinates of the row space show that `w i = w (i - 1)` if
`η_i - η_{i + L} ≥ k`. The signed trace form of a tangent vector of degree `(-k, L)` with the
readings `z'` and of `ψ` is `[z', w]`. The tangent space is its own orthogonal, so `ψ` is a tangent
vector of the union graph.

A point over `ℂ[e₁, e₂] / (e₁ ^ 2, e₂ ^ 2)` that lifts `φ` and `ψ` consists of three ideals. We show
that each of them contains, for every row, an element with the terms at `1`, `e₁` and `e₂` given by
the monomial after the row, `z` and `w`. The two congruences of first order combine to such an
element because the standard monomials are independent modulo the ideal. A power of `y` lies in the
ideal, so the terms at `e₁ e₂` can be chosen with bounded powers of `y`, and they can be chosen to
be zero for all but finitely many rows.
-/

noncomputable section

namespace QtSelection.ContentRule

open MvPolynomial Geometry Geometry.MonomialTangent Geometry.Replication

section Cells

variable {K : Type*} [Field K] {μ : YoungDiagram}

local notation "H" => diagramIdeal K μ →ₗ[Plane K] Plane K ⧸ diagramIdeal K μ

private theorem cell_mem {s : ℕ × ℕ} (h : s ∉ μ) :
    monomial (cellExponent s) (1 : K) ∈ diagramIdeal K μ :=
  monomial_mem_planeMonomialIdeal (by simpa using h)

private theorem notMem_add {s : ℕ × ℕ} (hs : s ∉ μ) (e : ℕ × ℕ) : s + e ∉ μ :=
  fun h ↦ hs (μ.up_left_mem (Nat.le_add_right _ _) (Nat.le_add_right _ _) h)

private theorem rowEnd_notMem (i : ℕ) : (i, μ.rowLen i) ∉ μ :=
  fun h ↦ lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp h)

private theorem cellExponent_add (s e : ℕ × ℕ) :
    cellExponent (s + e) = cellExponent e + cellExponent s := by
  ext i
  fin_cases i <;> simp [Finsupp.add_apply, add_comm]

private theorem image_add (φ : H) {s : ℕ × ℕ} (hs : s ∉ μ) (e : ℕ × ℕ) :
    φ ⟨monomial (cellExponent (s + e)) 1, cell_mem (notMem_add hs e)⟩ =
      monomial (cellExponent e) (1 : K) • φ ⟨monomial (cellExponent s) 1, cell_mem hs⟩ := by
  rw [← map_smul]
  refine congrArg φ (Subtype.ext ?_)
  exact (congrArg (monomial · (1 : K)) (cellExponent_add s e)).trans
    ((monomial_mul_monomial ..).trans (by rw [one_mul])).symm

private theorem rowGenerator_eq (i : GeneratorRow μ) : Geometry.MonomialTangent.rowGenerator K μ i =
    ⟨monomial (cellExponent (i, μ.rowLen i)) 1, cell_mem (rowEnd_notMem i)⟩ :=
  Subtype.ext (rowPolynomial_eq_monomial K (diagramRowLengths μ) i)

/-- The class of the monomial of a cell with a coefficient. -/
private def cellClass (μ : YoungDiagram) (s : ℕ × ℕ) (c : K) : Plane K ⧸ diagramIdeal K μ :=
  Ideal.Quotient.mk _ (monomial (cellExponent s) c)

private theorem cellClass_eq_zero {s : ℕ × ℕ} (hs : s ∉ μ) (c : K) : cellClass μ s c = 0 :=
  quotient_monomial_eq_zero_of_notMem K μ _ _ (by simpa using hs)

private theorem cellClass_zero (s : ℕ × ℕ) : cellClass μ s (0 : K) = 0 := by simp [cellClass]

private theorem smul_cellClass (s e : ℕ × ℕ) (c : K) :
    monomial (cellExponent e) (1 : K) • cellClass μ s c = cellClass μ (s + e) c := by
  rw [cellClass, smul_quotient_monomial, one_mul, cellClass, cellExponent_add]

/-- Every monomial of the ideal is a multiple of the generator of a row. -/
private theorem exists_eq_add {s : ℕ × ℕ} (hs : s ∉ μ) :
    ∃ e : ℕ × ℕ, s = (min s.1 (μ.colLen 0), μ.rowLen (min s.1 (μ.colLen 0))) + e := by
  have h : μ.rowLen (min s.1 (μ.colLen 0)) ≤ s.2 := by
    rcases le_total s.1 (μ.colLen 0) with h | h
    · rw [min_eq_left h]
      exact not_lt.mp fun h' ↦ hs (YoungDiagram.mem_iff_lt_rowLen.mpr h')
    · rw [min_eq_right h, rowLen_eq_zero_of_height μ le_rfl]
      exact Nat.zero_le _
  exact ⟨(s.1 - min s.1 (μ.colLen 0), s.2 - μ.rowLen (min s.1 (μ.colLen 0))),
    Prod.ext (Nat.add_sub_cancel' (Nat.min_le_left _ _)).symm (Nat.add_sub_cancel' h).symm⟩

/-- Values at the monomials of the ideal define a homomorphism if they are compatible with the
multiplication by monomials. -/
private theorem exists_hom {v : ℕ × ℕ → Plane K ⧸ diagramIdeal K μ}
    (h : ∀ s ∉ μ, ∀ e, v (s + e) = monomial (cellExponent e) (1 : K) • v s) :
    ∃ ψ : H, ∀ s (hs : s ∉ μ), ψ ⟨monomial (cellExponent s) 1, cell_mem hs⟩ = v s := by
  let values (i : GeneratorRow μ) := v (i, μ.rowLen i)
  have hc : CompatibleRows K μ values := fun i ↦ by
    have hr := μ.rowLen_anti (i.castSucc : ℕ) (i.succ : ℕ) (Nat.le_succ _)
    have h₁ := h _ (rowEnd_notMem (i.castSucc : ℕ)) (1, 0)
    have h₂ := h _ (rowEnd_notMem (i.succ : ℕ)) (0, μ.rowLen i.castSucc - μ.rowLen i.succ)
    have h₃ : ((i.castSucc : ℕ), μ.rowLen i.castSucc) + (1, 0) = ((i.succ : ℕ), μ.rowLen i.succ) +
        (0, μ.rowLen i.castSucc - μ.rowLen i.succ) :=
      Prod.ext rfl (by simp only [Prod.mk_add_mk]; omega)
    rw [h₃, h₂] at h₁
    have hx (d : ℕ) : (X 0 ^ d : Plane K) = monomial (cellExponent (0, d)) 1 := by
      simp [cellExponent, X_pow_eq_monomial]
    have hy : (X 1 : Plane K) = monomial (cellExponent (1, 0)) 1 := by simp [cellExponent, X]
    rw [hx, hy]
    exact h₁.symm
  refine ⟨extendRows K μ values hc, fun s hs ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_eq_add hs
  let i : GeneratorRow μ := ⟨min s.1 (μ.colLen 0), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have h₁ := image_add (extendRows K μ values hc) (rowEnd_notMem (i : ℕ)) e
  rw [← rowGenerator_eq, extendRows_rowGenerator, ← h _ (rowEnd_notMem _)] at h₁
  simp only [i, ← he] at h₁
  exact h₁

/-- The homomorphism `φ` maps the monomial of a cell `s` to `c s` times the monomial of `t s`. -/
private def IsShift (φ : H) (t : ℕ × ℕ → ℕ × ℕ) (c : ℕ × ℕ → K) : Prop :=
  ∀ s (hs : s ∉ μ), φ ⟨monomial (cellExponent s) 1, cell_mem hs⟩ = cellClass μ (t s) (c s)

/-- The values of a homomorphism of degree `(-j, l)`. -/
private theorem isShift_lower {j l : ℕ} {φ : H} (hφ : φ ∈ lowerSector K μ j l) :
    IsShift φ (fun s ↦ (s.1 + l, s.2 - j)) fun s ↦ rowReading K μ j l φ s.1 := by
  intro s hs
  obtain ⟨e, he⟩ := exists_eq_add hs
  let i : GeneratorRow μ := ⟨min s.1 (μ.colLen 0), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have h₁ := image_add φ (rowEnd_notMem (i : ℕ)) e
  rw [← rowGenerator_eq, lowerSector_image_eq_monomial K μ j l hφ] at h₁
  simp only [i, ← he] at h₁
  refine h₁.trans ((smul_cellClass _ _ _).trans ?_)
  by_cases h : Eligible μ j l (min s.1 (μ.colLen 0))
  · have h₂ := h.lt_height
    have h₃ : min s.1 (μ.colLen 0) = s.1 := by omega
    rw [h₃] at h he ⊢
    have := h.1
    have h₄ := congrArg Prod.fst he
    have h₅ := congrArg Prod.snd he
    simp only [Prod.fst_add, Prod.snd_add] at h₄ h₅
    congr 1
    ext <;> simp only [lowerTarget, Prod.fst_add, Prod.snd_add] <;> omega
  · rw [rowReading_of_not_eligible K μ j l φ h, cellClass_zero]
    dsimp only
    rw [rowReading_of_not_eligible K μ j l φ fun h' ↦ h (by rwa [min_eq_left h'.lt_height.le]),
      cellClass_zero]

/-- A homomorphism of degree `(a, -l-1)` with given values. -/
private theorem exists_upper {a l : ℕ} {w : ℤ → K} (hw : ∀ i < 0, w i = 0)
    (h : ∀ i : ℕ, μ.rowLen (i + l) + (a + 1) ≤ μ.rowLen i → w i = w (i - 1)) :
    ∃ ψ : H, IsShift ψ (fun s ↦ (s.1 - (l + 1), s.2 + a)) fun s ↦ w (s.1 - (l + 1)) := by
  refine exists_hom (v := fun s ↦ cellClass μ (s.1 - (l + 1), s.2 + a) (w (s.1 - (l + 1))))
    fun s hs ⟨m, n⟩ ↦ ?_
  induction m with
  | zero =>
    rw [smul_cellClass]
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, add_zero, Nat.add_right_comm _ a n]
  | succ m ih =>
    have h₁ : s + (m + 1, n) = s + (m, n) + (1, 0) := rfl
    have h₂ : monomial (cellExponent (m + 1, n)) (1 : K) =
        monomial (cellExponent (1, 0)) 1 * monomial (cellExponent (m, n)) 1 := by
      rw [monomial_mul_monomial, one_mul, ← cellExponent_add]
      rfl
    rw [h₂, mul_smul, ← ih, h₁, smul_cellClass]
    have hs' := notMem_add hs (m, n)
    generalize s + (m, n) = s at hs'
    obtain ⟨i, c⟩ := s
    simp only [Prod.mk_add_mk, add_zero]
    rcases lt_or_ge i l with hi | hi
    · rw [hw _ (by omega), hw _ (by omega), cellClass_zero, cellClass_zero]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
      have h₃ : ((m + l + 1 : ℕ) : ℤ) - (l + 1) = m := by omega
      have h₄ : ((m + l : ℕ) : ℤ) - (l + 1) = m - 1 := by omega
      have h₅ : m + l + 1 - (l + 1) = m := by omega
      rw [h₃, h₄, h₅]
      have hc : μ.rowLen (m + l) ≤ c :=
        not_lt.mp fun h' ↦ hs' (YoungDiagram.mem_iff_lt_rowLen.mpr h')
      by_cases hm : (m, c + a) ∈ μ
      · have := YoungDiagram.mem_iff_lt_rowLen.mp hm
        rw [h m (by omega)]
        cases m with
        | zero => rw [hw _ (by omega), cellClass_zero, cellClass_zero]
        | succ m => congr 3; omega
      · rw [cellClass_eq_zero hm]
        cases m with
        | zero => rw [hw _ (by omega), cellClass_zero]
        | succ m =>
          rw [show m + 1 + l - (l + 1) + 1 = m + 1 by omega, cellClass_eq_zero hm]

end Cells

section Form

variable {K : Type*} [Field K] {μ : YoungDiagram} {a l : ℕ}

local notation "H" => diagramIdeal K μ →ₗ[Plane K] Plane K ⧸ diagramIdeal K μ

private theorem arrowCoefficient_eq {φ : H} {t : ℕ × ℕ → ℕ × ℕ} {c : ℕ × ℕ → K}
    (h : IsShift φ t c) (s t' : ℕ × ℕ) :
    arrowCoefficient φ s t' = if s ∉ μ ∧ t' ∈ μ ∧ t s = t' then c s else 0 := by
  unfold arrowCoefficient
  by_cases hs : s ∉ μ ∧ t' ∈ μ
  · rw [dite_eq_left hs]
    refine (congrArg (quotientCoefficients K μ · ⟨t', hs.2⟩) (h s hs.1)).trans ?_
    rw [cellClass, quotientCoefficients_monomial]
    simp only [cellExponent_injective.eq_iff, hs, not_false_eq_true, true_and]
  · rw [dite_eq_right hs, ite_eq_right fun h ↦ hs ⟨h.1, h.2.1⟩]

private theorem sum_arrow {φ : H} {t : ℕ × ℕ → ℕ × ℕ} {c : ℕ × ℕ → K} (h : IsShift φ t c)
    (s : ℕ × ℕ) (g : ℕ × ℕ → K) :
    ∑ t' : StandardCell μ, arrowCoefficient φ s t' * g t' =
      if s ∉ μ ∧ t s ∈ μ then c s * g (t s) else 0 := by
  simp only [arrowCoefficient_eq h]
  split_ifs with hs
  · rw [Finset.sum_eq_single_of_mem ⟨t s, hs.2⟩ (Finset.mem_univ _) fun t' _ ht ↦ ?_,
      ite_eq_left ⟨hs.1, hs.2, rfl⟩]
    rw [ite_eq_right fun h' ↦ ht (Subtype.ext h'.2.2.symm), zero_mul]
  · refine Finset.sum_eq_zero fun t' _ ↦ ?_
    rw [ite_eq_right fun h' : s ∉ μ ∧ t'.1 ∈ μ ∧ t s = t'.1 ↦ hs ⟨h'.1, h'.2.2 ▸ t'.2⟩, zero_mul]

/-- Only the last cells of the rows contribute to the trace of a product. -/
private theorem sum_sum_arrow {φ : H} {t : ℕ × ℕ → ℕ × ℕ} {c : ℕ × ℕ → K} (h : IsShift φ t c)
    (g : ℕ × ℕ → ℕ × ℕ → K) :
    ∑ s : StandardCell μ, ∑ t' : StandardCell μ, arrowCoefficient φ (s.1 + (0, 1)) t' * g t' s =
      ∑ i ∈ Finset.range (μ.colLen 0), if t (i, μ.rowLen i) ∈ μ then
        c (i, μ.rowLen i) * g (t (i, μ.rowLen i)) (i, μ.rowLen i - 1) else 0 := by
  have hpos (i : ℕ) (hi : i ∈ Finset.range (μ.colLen 0)) : 0 < μ.rowLen i :=
    (rowLen_pos_iff_lt_height μ i).mpr (Finset.mem_range.mp hi)
  rw [Finset.sum_congr rfl fun (s : StandardCell μ) _ ↦ sum_arrow h (s.1 + (0, 1)) (g · s),
    ← Finset.sum_subtype μ.cells (fun _ ↦ YoungDiagram.mem_cells _) fun s : ℕ × ℕ ↦
    if s + (0, 1) ∉ μ ∧ t (s + (0, 1)) ∈ μ then c (s + (0, 1)) * g (t (s + (0, 1))) s else 0]
  refine (Finset.sum_of_injOn (fun i ↦ (i, μ.rowLen i - 1)) (fun i _ j _ h ↦ congrArg Prod.fst h)
    (fun i hi ↦ ?_) (fun s hs hs' ↦ ite_eq_right fun h ↦ hs' ?_) fun i hi ↦ ?_).symm
  · exact YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.sub_lt (hpos i hi) Nat.one_pos)
  · obtain ⟨i, j⟩ := s
    have hj := YoungDiagram.mem_iff_lt_rowLen.mp hs
    have hj' : μ.rowLen i ≤ j + 1 := not_lt.mp fun h' ↦ h.1 (YoungDiagram.mem_iff_lt_rowLen.mpr h')
    refine ⟨i, Finset.mem_coe.mpr (Finset.mem_range.mpr
      ((rowLen_pos_iff_lt_height μ i).mp (by omega))), Prod.ext rfl ?_⟩
    dsimp only at hj ⊢
    omega
  · have hi' : (i, μ.rowLen i - 1) + (0, 1) = (i, μ.rowLen i) :=
      Prod.ext rfl (Nat.sub_add_cancel (hpos i hi))
    simp only [hi', rowEnd_notMem, not_false_eq_true, true_and]

/-- A sum over the rows `r = i + m` as a sum over the rows `i`. -/
private theorem sum_shift (F : ℕ → K) (N m : ℕ) (hF : ∀ i, N ≤ i + m → F i = 0) :
    ∑ r ∈ Finset.range N, (if r < m then 0 else F (r - m)) = ∑ i ∈ Finset.range N, F i := by
  rw [Finset.sum_subset (Finset.range_subset_range.mpr (Nat.le_add_left N m)),
    Finset.sum_range_add,
    Finset.sum_eq_zero fun i hi ↦ ite_eq_left (Finset.mem_range.mp hi), zero_add]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  · intro r _ hr
    rw [Finset.mem_range] at hr
    split_ifs
    · rfl
    · exact hF _ (by omega)

/-- The trace form of a homomorphism of degree `(-a-1, l)` with the readings `z` and one of degree
`(a, -l-1)` with the values `w` is the sum of `(z i - z (i + 1)) w i`. -/
private theorem monomialTraceForm_eq_sum_range {φ ψ : H} {w : ℤ → K}
    (hφ : φ ∈ lowerSector K μ (a + 1) l) (hw : ∀ i < 0, w i = 0)
    (hψ : IsShift ψ (fun s ↦ (s.1 - (l + 1), s.2 + a)) fun s ↦ w (s.1 - (l + 1)))
    {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    monomialTraceForm K μ φ ψ = ∑ i ∈ Finset.range N,
      (rowReading K μ (a + 1) l φ i - rowReading K μ (a + 1) l φ (i + 1)) * w i := by
  set z := rowReading K μ (a + 1) l φ with hz
  have hz₀ {i : ℕ} (h : ¬ Eligible μ (a + 1) l i) : z i = 0 :=
    rowReading_of_not_eligible K μ (a + 1) l φ h
  have hmem {i c : ℕ} : (i, c) ∈ μ ↔ c < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen
  let F (i : ℕ) : K := if Link μ (a + 1) l i then 0 else z (i + 1) * w i
  have h₁ : ∑ s : StandardCell μ, ∑ t : StandardCell μ,
      arrowCoefficient φ (s.1 + (0, 1)) t * arrowCoefficient ψ (t.1 + (1, 0)) s =
      ∑ i ∈ Finset.range (μ.colLen 0), if Link μ (a + 1) l i then 0 else z i * w i := by
    refine (sum_sum_arrow (isShift_lower hφ)
      fun t s ↦ arrowCoefficient ψ (t + (1, 0)) s).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    by_cases he : Eligible μ (a + 1) l i
    · have h₁ := he.1
      rw [ite_eq_left (hmem.mpr he.2), arrowCoefficient_eq hψ]
      simp only [Prod.mk_add_mk, add_zero, hmem]
      split_ifs with h hl hl
      · exact absurd hl.2 h.1
      · rw [show ((i + l + 1 : ℕ) : ℤ) - (l + 1) = i by omega]
      · rw [mul_zero]
      · refine absurd ⟨fun h' ↦ hl ⟨h₁, h'⟩, by omega, Prod.ext ?_ ?_⟩ h <;> dsimp only <;> omega
    · simp [← hz, hz₀ he]
  have h₂ : ∑ s : StandardCell μ, ∑ t : StandardCell μ,
      arrowCoefficient ψ (s.1 + (0, 1)) t * arrowCoefficient φ (t.1 + (1, 0)) s =
      ∑ i ∈ Finset.range (μ.colLen 0), F i := by
    refine (sum_sum_arrow hψ fun t s ↦ arrowCoefficient φ (t + (1, 0)) s).trans
      ((Finset.sum_congr rfl fun r hr ↦ ?_).trans (sum_shift F _ (l + 1) fun i hi ↦ ?_))
    · split_ifs with h h' h'
      · rw [hw _ (by omega), zero_mul]
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp h')
        have hr₀ := (rowLen_pos_iff_lt_height μ _).mpr (Finset.mem_range.mp hr)
        rw [Nat.add_sub_cancel] at h ⊢
        have h₁ := hmem.mp h
        have hl : ¬ Link μ (a + 1) l i := fun hl ↦ by
          have h₂ := hl.2
          rw [add_assoc] at h₂
          omega
        have h₂ : i + 1 + l = i + (l + 1) := by omega
        simp only [F]
        rw [ite_eq_right hl, arrowCoefficient_eq (isShift_lower hφ), mul_comm]
        simp only [Prod.mk_add_mk, add_zero, hmem]
        split_ifs with h₃
        · congr 2
          omega
        · rw [hz₀, zero_mul, zero_mul]
          intro he
          have h₄ := he.1
          have h₅ := he.2
          rw [h₂] at h₅
          refine h₃ ⟨by omega, by omega, Prod.ext h₂ ?_⟩
          dsimp only
          omega
      · rfl
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp h')
        rw [Nat.add_sub_cancel] at h ⊢
        rw [hmem, not_lt] at h
        simp only [F]
        split_ifs with hl
        · rfl
        · rw [hz₀, zero_mul]
          intro he
          have h₁ := he.1.trans (μ.rowLen_anti i (i + 1) (Nat.le_succ i))
          exact hl ⟨h₁, by rw [add_assoc]; omega⟩
    · have hn : ¬ Eligible μ (a + 1) l (i + 1) := fun he ↦ by
        have h₁ := he.2
        rw [rowLen_eq_zero_of_height μ (i := i + 1 + l) (by omega)] at h₁
        omega
      simp only [F, hz₀ hn, zero_mul, ite_self]
  rw [monomialTraceForm_eq_sum, h₁, h₂, ← Finset.sum_sub_distrib,
    ← Finset.sum_subset (Finset.range_subset_range.mpr hN) fun i _ hi ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [F]
    split_ifs with hl
    · rw [hz, lowerSector_reading_eq_next K μ (a + 1) l ⟨φ, hφ⟩ i hl]
      simp
    · ring
  · rw [Finset.mem_range, not_lt] at hi
    rw [hz₀ fun h ↦ h.lt_height.not_ge hi,
      hz₀ fun h ↦ h.lt_height.not_ge (hi.trans (Nat.le_succ i)), sub_zero, zero_mul]

end Form

section Lifts

private theorem monomial_cellExponent {R : Type*} [CommRing R] (s : ℕ × ℕ) (a : R) :
    monomial (cellExponent s) a = C a * (X 0 ^ s.2 * X 1 ^ s.1) := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial, one_mul,
    mul_one]
  rfl

/-- The algebra `S` is `ℂ[e₁, e₂] / (e₁ ^ 2, e₂ ^ 2)` with the parameters `e₁` and `e₂`. -/
private structure IsBiDual {S : Type} [CommRing S] [Algebra ℂ S] (e₁ e₂ : S) : Prop where
  first_mul_self : e₁ * e₁ = 0
  second_mul_self : e₂ * e₂ = 0
  exists_eq : ∀ s : S, ∃ a b c d : ℂ, s = algebraMap ℂ S a + e₁ * algebraMap ℂ S b +
    e₂ * algebraMap ℂ S c + e₁ * e₂ * algebraMap ℂ S d
  eq_zero : ∀ c : ℂ, e₁ * e₂ * algebraMap ℂ S c = 0 → c = 0

private theorem isBiDual : IsBiDual BiDual.first BiDual.second where
  first_mul_self := (TrivSqZeroExt.inl_mul_inl _ _ _).trans (by simp)
  second_mul_self := DualNumber.eps_mul_eps
  exists_eq s := by
    refine ⟨s.fst.fst, s.fst.snd, s.snd.fst, s.snd.snd, ?_⟩
    ext <;> simp [BiDual.first, BiDual.second, TrivSqZeroExt.algebraMap_eq_inl']
  eq_zero c h := by
    have := congrArg (fun s : BiDual ↦ s.snd.snd) h
    simpa [BiDual.first, BiDual.second, TrivSqZeroExt.algebraMap_eq_inl'] using this

variable {S : Type} [CommRing S] [Algebra ℂ S]

local notation "base" => MvPolynomial.map (σ := Fin 2) (algebraMap ℂ S)

private theorem IsBiDual.C_mul_self {e₁ e₂ : S} (he : IsBiDual e₁ e₂) :
    (C e₁ * C e₁ : MvPolynomial (Fin 2) S) = 0 ∧ (C e₂ * C e₂ : MvPolynomial (Fin 2) S) = 0 := by
  rw [← C_mul, ← C_mul, he.first_mul_self, he.second_mul_self, C_0]
  exact ⟨rfl, rfl⟩

/-- The coefficients of a polynomial at `1`, `e₁`, `e₂` and `e₁ e₂`. -/
private theorem exists_eq_base {e₁ e₂ : S} (he : IsBiDual e₁ e₂) (p : MvPolynomial (Fin 2) S) :
    ∃ a b c d, p = base a + C e₁ * base b + C e₂ * base c + C e₁ * C e₂ * base d := by
  induction p using MvPolynomial.induction_on with
  | C s =>
    obtain ⟨a, b, c, d, rfl⟩ := he.exists_eq s
    exact ⟨C a, C b, C c, C d, by simp only [map_C, map_add, map_mul]⟩
  | add p q hp hq =>
    obtain ⟨a, b, c, d, rfl⟩ := hp
    obtain ⟨a', b', c', d', rfl⟩ := hq
    exact ⟨a + a', b + b', c + c', d + d', by simp only [map_add]; ring⟩
  | mul_X p i hp =>
    obtain ⟨a, b, c, d, rfl⟩ := hp
    exact ⟨a * X i, b * X i, c * X i, d * X i, by simp only [map_mul, map_X]; ring⟩

variable {μ : YoungDiagram} {J : Ideal (MvPolynomial (Fin 2) S)}

/-- Every element of the monomial ideal lifts to an element of `J`. -/
private def HasLifts (μ : YoungDiagram) (J : Ideal (MvPolynomial (Fin 2) S)) (e₁ e₂ : S) : Prop :=
  ∀ g ∈ diagramIdeal ℂ μ, ∃ u v, base g + C e₁ * u + C e₂ * v ∈ J

section Combine

variable {e₁ e₂ : S} (he : IsBiDual e₁ e₂) (hJ : HasLifts μ J e₁ e₂)
include he hJ

/-- If the standard monomials are independent, then the multiples of `e₁ e₂` in the ideal are given
by the monomial ideal. -/
private theorem mem_of_mul_mem (hI : LinearIndependent S fun c : μ.cells ↦
      Ideal.Quotient.mk J (X 0 ^ c.1.2 * X 1 ^ c.1.1 : MvPolynomial (Fin 2) S))
    {p : MvPolynomial (Fin 2) ℂ} (hp : C e₁ * C e₂ * base p ∈ J) : p ∈ diagramIdeal ℂ μ := by
  obtain ⟨h₁, h₂⟩ := he.C_mul_self
  let q : MvPolynomial (Fin 2) ℂ :=
    ∑ c : μ.cells, monomial (cellExponent c) (p.coeff (cellExponent c))
  have hq (c : μ.cells) : q.coeff (cellExponent c) = p.coeff (cellExponent c) := by
    simp only [q, coeff_sum, coeff_monomial, cellExponent_injective.eq_iff, Subtype.coe_inj]
    simp
  have hpq : p - q ∈ diagramIdeal ℂ μ := (mem_diagramIdeal_iff ℂ μ _).mpr fun d hd ↦ by
    have := hq ⟨(d 1, d 0), hd⟩
    rw [cellExponent_roundTrip] at this
    rw [coeff_sub, this, sub_self]
  obtain ⟨u, v, h⟩ := hJ _ hpq
  have h₃ : C e₁ * C e₂ * base q ∈ J := by
    convert J.sub_mem hp (J.mul_mem_left (C e₁ * C e₂) h) using 1
    rw [map_sub]
    linear_combination C e₂ * u * h₁ + C e₁ * v * h₂
  have h₄ : ∑ c : μ.cells, (e₁ * e₂ * algebraMap ℂ S (p.coeff (cellExponent c))) •
      Ideal.Quotient.mk J (X 0 ^ c.1.2 * X 1 ^ c.1.1 : MvPolynomial (Fin 2) S) = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem.mpr h₃]
    simp only [q, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_monomial, monomial_cellExponent, ← mul_assoc, ← C_mul, ← C_mul, ← smul_eq_C_mul]
    rfl
  have h₅ := Fintype.linearIndependent_iff.mp hI _ h₄
  refine (mem_diagramIdeal_iff ℂ μ _).mpr fun d hd ↦ ?_
  have h₆ := he.eq_zero _ (h₅ ⟨(d 1, d 0), hd⟩)
  rwa [cellExponent_roundTrip] at h₆

/-- Two congruences of first order combine to one element of the ideal. -/
private theorem exists_combined (hI : LinearIndependent S fun c : μ.cells ↦
      Ideal.Quotient.mk J (X 0 ^ c.1.2 * X 1 ^ c.1.1 : MvPolynomial (Fin 2) S))
    {g q q' : MvPolynomial (Fin 2) ℂ} {u u' : MvPolynomial (Fin 2) S}
    (h : base g - C e₁ * base q + C e₂ * u ∈ J) (h' : base g - C e₂ * base q' + C e₁ * u' ∈ J) :
    ∃ P, base g - C e₁ * base q - C e₂ * base q' + C e₁ * C e₂ * base P ∈ J := by
  obtain ⟨h₁, h₂⟩ := he.C_mul_self
  obtain ⟨a, b, c, d, rfl⟩ := exists_eq_base he u'
  have h₃ : C e₁ * C e₂ * base (q + a) ∈ J := by
    convert J.mul_mem_left (C e₂) (J.sub_mem h' h) using 1
    rw [map_add]
    linear_combination (base q' + u - C e₁ * base c - C e₁ * C e₁ * base d) * h₂ -
      C e₂ * base b * h₁
  obtain ⟨s, t, h₄⟩ := hJ _ (mem_of_mul_mem he hJ hI h₃)
  obtain ⟨a', b', c', d', rfl⟩ := exists_eq_base he t
  refine ⟨c - a', ?_⟩
  convert J.sub_mem h' (J.mul_mem_left (C e₁) h₄) using 1
  rw [map_add, map_sub]
  linear_combination (s + C e₂ * base b' + C e₂ * C e₂ * base d' - base b - C e₂ * base d) * h₁ +
    C e₁ * base c' * h₂

/-- A power of `y` lies in the ideal. -/
private theorem X_one_pow_mem : (X 1 ^ (μ.colLen 0 * 3) : MvPolynomial (Fin 2) S) ∈ J := by
  obtain ⟨h₁, h₂⟩ := he.C_mul_self
  have h : (X 1 ^ μ.colLen 0 : MvPolynomial (Fin 2) ℂ) ∈ diagramIdeal ℂ μ := by
    rw [X_pow_eq_monomial]
    refine monomial_mem_planeMonomialIdeal fun h ↦ ?_
    simpa using YoungDiagram.mem_iff_lt_colLen.mp h
  obtain ⟨u, v, h⟩ := hJ _ h
  rw [map_pow, map_X] at h
  rw [pow_mul]
  generalize (X 1 ^ μ.colLen 0 : MvPolynomial (Fin 2) S) = y at h
  convert J.mul_mem_left (y ^ 2 - y * (C e₁ * u + C e₂ * v) + (C e₁ * u + C e₂ * v) ^ 2) h using 1
  linear_combination -(C e₁ * u ^ 3 + 3 * C e₂ * u ^ 2 * v) * h₁ -
    (C e₂ * v ^ 3 + 3 * C e₁ * u * v ^ 2) * h₂

end Combine

/-- The terms with high powers of `y` can be removed. -/
private theorem exists_truncated {m : ℕ} (hm : (X 1 ^ m : MvPolynomial (Fin 2) S) ∈ J)
    (P : MvPolynomial (Fin 2) ℂ) :
    ∃ P' : MvPolynomial (Fin 2) ℂ, (∀ c ∈ P'.support, c 1 < m) ∧ base P' - base P ∈ J := by
  induction P using MvPolynomial.induction_on' with
  | monomial c a =>
    by_cases hc : c 1 < m
    · exact ⟨monomial c a, fun d hd ↦ by
        rwa [Finset.mem_singleton.mp (support_monomial_subset hd)], by simp⟩
    · refine ⟨0, by simp, ?_⟩
      rw [map_zero, zero_sub, J.neg_mem_iff]
      have h : monomial c a = monomial (c - Finsupp.single 1 m) a * X 1 ^ m := by
        rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one,
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (not_lt.mp hc))]
      rw [h, map_mul, map_pow, map_X]
      exact J.mul_mem_left _ hm
  | add P Q hP hQ =>
    obtain ⟨P', h₁, h₂⟩ := hP
    obtain ⟨Q', h₃, h₄⟩ := hQ
    refine ⟨P' + Q', fun c hc ↦ ?_, ?_⟩
    · exact (Finset.mem_union.mp (support_add hc)).elim (h₁ c) (h₃ c)
    · convert J.add_mem h₂ h₄ using 1
      simp only [map_add]
      ring

private theorem exists_mem_of_mem_sup {R : Type*} [CommRing R] {J : Ideal R} {a x : R}
    (h : x ∈ J ⊔ Ideal.span {a}) : ∃ u, x + a * u ∈ J := by
  obtain ⟨y, hy, _, ht, rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp ht
  exact ⟨-u, by convert hy using 1; ring⟩

/-- Congruences of first order for the generators of the rows give elements of the ideal. -/
private theorem exists_generators {e₁ e₂ : S} (he : IsBiDual e₁ e₂)
    (hI : LinearIndependent S fun c : μ.cells ↦
      Ideal.Quotient.mk J (X 0 ^ c.1.2 * X 1 ^ c.1.1 : MvPolynomial (Fin 2) S))
    (hJ : ∀ g ∈ diagramIdeal ℂ μ, ∃ q, base g - C e₁ * base q ∈ J ⊔ Ideal.span {C e₂})
    {N L j k : ℕ} {z w : ℤ → ℂ} (hz : ∀ i, (N : ℤ) ≤ i → z i = 0)
    (hw : ∀ i, (N : ℤ) ≤ i → w i = 0)
    (h₁ : ∀ i : ℕ, base (X 0 ^ μ.rowLen i * X 1 ^ i) - C e₁ *
      base (C (z i) * (X 0 ^ (μ.rowLen i - j) * X 1 ^ (i + L))) ∈ J ⊔ Ideal.span {C e₂})
    (h₂ : ∀ i : ℕ, base (X 0 ^ μ.rowLen i * X 1 ^ i) - C e₂ *
      base (C (w (i - L - 1)) * (X 0 ^ (μ.rowLen i + k - 1) * X 1 ^ (i - L - 1))) ∈
        J ⊔ Ideal.span {C e₁}) :
    ∃ H : ℕ → MvPolynomial (Fin 2) ℂ, (∀ i : ℕ, X 0 ^ μ.rowLen i * X 1 ^ i -
      C (e₁ * algebraMap ℂ S (z i)) * (X 0 ^ (μ.rowLen i - j) * X 1 ^ (i + L)) -
      C (e₂ * algebraMap ℂ S (w (i - L - 1))) * (X 0 ^ (μ.rowLen i + k - 1) * X 1 ^ (i - L - 1)) +
      C (e₁ * e₂) * base (H i) ∈ J) ∧
      ∃ m, (∀ i, m ≤ i → H i = 0) ∧ ∀ i, ∀ c ∈ (H i).support, c 1 < m := by
  have hJ' : HasLifts μ J e₁ e₂ := fun g hg ↦ by
    obtain ⟨q, hq⟩ := hJ g hg
    obtain ⟨u, hu⟩ := exists_mem_of_mem_sup hq
    exact ⟨-base q, u, by convert hu using 1; ring⟩
  let m := max (μ.colLen 0 * 3) (N + L + 1)
  have hm : (X 1 ^ m : MvPolynomial (Fin 2) S) ∈ J :=
    J.pow_mem_of_pow_mem (X_one_pow_mem he hJ') (le_max_left _ _)
  have key (i : ℕ) : ∃ P : MvPolynomial (Fin 2) ℂ, (∀ c ∈ P.support, c 1 < m) ∧ (m ≤ i → P = 0) ∧
      X 0 ^ μ.rowLen i * X 1 ^ i -
        C (e₁ * algebraMap ℂ S (z i)) * (X 0 ^ (μ.rowLen i - j) * X 1 ^ (i + L)) -
        C (e₂ * algebraMap ℂ S (w (i - L - 1))) *
          (X 0 ^ (μ.rowLen i + k - 1) * X 1 ^ (i - L - 1)) + C (e₁ * e₂) * base P ∈ J := by
    by_cases hi : m ≤ i
    · refine ⟨0, by simp, fun _ ↦ rfl, ?_⟩
      have h₃ : N + L + 1 ≤ i := (le_max_right _ _).trans hi
      rw [hz i (by omega), hw _ (by omega)]
      simpa using J.mul_mem_left _ (J.pow_mem_of_pow_mem hm hi)
    · obtain ⟨u, hu⟩ := exists_mem_of_mem_sup (h₁ i)
      obtain ⟨u', hu'⟩ := exists_mem_of_mem_sup (h₂ i)
      obtain ⟨P, hP⟩ := exists_combined he hJ' hI hu hu'
      obtain ⟨P', h₃, h₄⟩ := exists_truncated hm P
      refine ⟨P', h₃, fun h ↦ absurd h hi, ?_⟩
      convert J.add_mem hP (J.mul_mem_left (C e₁ * C e₂) h₄) using 1
      simp only [map_mul, map_pow, map_X, map_C]
      ring
  choose H h₃ h₄ h₅ using key
  exact ⟨H, h₅, m, h₄, h₃⟩

end Lifts

section Family

variable {T : DiagramTriple} {N L j : ℕ} {z w : Role × Fin N → ℂ}

private theorem extendRow_eq_zero (z : Role × Fin N → ℂ) (r : Role) {i : ℤ}
    (hi : i < 0 ∨ (N : ℤ) ≤ i) : extendRow z r i = 0 :=
  dite_eq_right (by omega)

private theorem extendRow_eq_reading (hN : ∀ r, (T.diagram r).colLen 0 ≤ N)
    {φ : DiagramTangentFamily ℂ T.diagram} {r : Role} {i : ℕ}
    (hz : ∀ h : i < N, z (r, ⟨i, h⟩) = rowReading ℂ (T.diagram r) j L (φ r) i) :
    extendRow z r i = rowReading ℂ (T.diagram r) j L (φ r) i := by
  unfold extendRow
  split_ifs with h
  · exact hz h.2
  · exact (rowReading_of_not_eligible _ _ _ _ _ fun he ↦
      h ⟨Int.natCast_nonneg i, he.lt_height.trans_le (hN r)⟩).symm

private theorem rowBracket_eq (z w : Role × Fin N → ℂ) :
    rowBracket z w = ∑ r, (roleSign r : ℂ) * ∑ i ∈ Finset.range N,
      (extendRow z r i - extendRow z r (i + 1)) * extendRow w r i := by
  rw [rowBracket, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : extendRow w r (i : ℕ) = w (r, i) := by simp [extendRow]
  rw [this, mul_assoc]
  rfl

/-- The vectors supported on an arbitrary coordinate give an equation for the annihilator. -/
private theorem extendRow_eq_pred (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    {V : Submodule ℂ (DiagramTangentFamily ℂ T.diagram)}
    (hw : ∀ z' ∈ rowSpace ℂ T V N L k, rowBracket z' w = 0) (r : Role) (i : ℕ)
    (hi : (T.diagram r).rowLen (i + L) + k ≤ (T.diagram r).rowLen i) :
    extendRow w r i = extendRow w r (i - 1) := by
  have hiN : i < N := ((rowLen_pos_iff_lt_height _ i).mp (by omega)).trans_le (hN r)
  let z' : Role × Fin N → ℂ := Pi.single (r, ⟨i, hiN⟩) 1
  have hz' : z' ∈ rowSpace ℂ T V N L k := by
    refine ⟨0, zero_mem _, fun p hp ↦ ?_⟩
    have hp' : p ≠ (r, ⟨i, hiN⟩) := by
      rintro rfl
      dsimp only at hp
      omega
    refine (Pi.single_eq_of_ne hp' _).trans ?_
    simpa using (rowReading_smul ℂ (T.diagram p.1) k L 0 0 p.2).symm
  have hv (r' : Role) (i' : ℤ) : extendRow z' r' i' = if r' = r ∧ i' = i then 1 else 0 := by
    unfold extendRow
    split_ifs with h₁ h₂ h₂
    · obtain ⟨rfl, rfl⟩ := h₂
      exact Pi.single_eq_same _ _
    · refine Pi.single_eq_of_ne (fun h ↦ h₂ ?_) _
      have h₃ := congrArg Fin.val (Prod.ext_iff.mp h).2
      dsimp only at h₃
      exact ⟨(Prod.ext_iff.mp h).1, by omega⟩
    · exact absurd ⟨by omega, by omega⟩ h₁
    · rfl
  have h := hw z' hz'
  rw [rowBracket_eq, Finset.sum_eq_single_of_mem r (Finset.mem_univ _) fun r' _ hr' ↦ by
    simp [hv, hr']] at h
  have hs : (roleSign r : ℂ) ≠ 0 := by cases r <;> simp [roleSign]
  replace h := (mul_eq_zero.mp h).resolve_left hs
  simp only [hv, true_and, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Nat.cast_inj, Finset.sum_ite_eq', Finset.mem_range, hiN, ite_true] at h
  rw [sub_eq_zero] at h
  rw [h]
  cases i with
  | zero =>
    rw [extendRow_eq_zero w r (by omega)]
    exact Finset.sum_eq_zero fun i' _ ↦ ite_eq_right (by omega)
  | succ i =>
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega)) fun i' _ hi' ↦
      ite_eq_right (by omega)]
    simp

/-- A vector which is orthogonal to a row space gives a tangent vector of complementary degree. -/
private theorem exists_upper_family (hOne : LR.coefficient T.left T.right T.output = 1)
    (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) {a : ℕ}
    (hw : ∀ z' ∈ rowSpace ℂ T (graphTangentSpace T) N L (a + 1), rowBracket z' w = 0) :
    ∃ ψ ∈ graphTangentSpace T, ∀ r, IsShift (ψ r) (fun s ↦ (s.1 - (L + 1), s.2 + a))
      fun s ↦ extendRow w r (s.1 - (L + 1)) := by
  have hneg (r : Role) (i : ℤ) (hi : i < 0) := extendRow_eq_zero w r (.inl hi)
  choose ψ hψ using fun r ↦ exists_upper (hneg r)
    (extendRow_eq_pred hN (Nat.le_add_left 1 a) hw r)
  refine ⟨ψ, (mem_graphTangentSpace_upper_iff hOne (a := a) (l := L)
    ((mem_tangentFamilySector ..).mpr fun r i c hc ↦ ?_)).mpr fun φ hφ ↦ ?_, hψ⟩
  · rw [rowGenerator_eq, hψ r _ (rowEnd_notMem _), cellClass, quotientCoefficients_monomial]
    split_ifs with h
    · have h₁ := cellExponent_injective h
      have h₂ := congrArg Prod.fst h₁
      have h₃ := congrArg Prod.snd h₁
      dsimp only at h₂ h₃
      refine hneg r _ (not_le.mp fun h₄ ↦ hc ⟨?_, ?_⟩) <;> dsimp only at h₄ <;> omega
    · rfl
  · let z' : Role × Fin N → ℂ := fun p ↦ rowReading ℂ (T.diagram p.1) (a + 1) L (φ p.1) p.2
    have hz' (r : Role) (i : ℕ) :
        extendRow z' r i = rowReading ℂ (T.diagram r) (a + 1) L (φ r) i :=
      extendRow_eq_reading hN fun _ ↦ rfl
    rw [← hw z' ⟨φ, hφ, fun _ _ ↦ rfl⟩, rowBracket_eq, familyTraceForm_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hφ' := (mem_tangentFamilySector ..).mp hφ.2 r
    rw [← lowerSector_eq_homogeneousSector] at hφ'
    rw [monomialTraceForm_eq_sum_range hφ' (hneg r) (hψ r) (hN r)]
    congr 1
    · cases r <;> simp [roleTraceSign, roleSign]
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [← hz', ← hz']; rfl

end Family

/-- Let `z` be a vector of the row space of index `j`, and let `w` be orthogonal to the row space
of index `k`. Then `z` and `w` give tangent vectors of the union graph, and a point that lifts both
of them contains deformations of the monomials after the rows with the first-order terms given by
`z` and `w`. -/
theorem exists_isRowLift {N : ℕ} {T : DiagramTriple} {L j k : ℕ} {z w : Role × Fin N → ℂ}
    (hOne : LR.coefficient T.left T.right T.output = 1)
    (hLift : ∀ {φ ψ : DiagramTangentFamily ℂ T.diagram}, φ ∈ graphTangentSpace T →
      ψ ∈ graphTangentSpace T → ∃ I, IsGraphPoint BiDual T I ∧
        ∀ r (g : diagramIdeal ℂ (T.diagram r)) (q : MvPolynomial (Fin 2) ℂ),
          (Ideal.Quotient.mk _ q = φ r g → MvPolynomial.map (algebraMap ℂ BiDual) g -
            C BiDual.first * MvPolynomial.map (algebraMap ℂ BiDual) q ∈
              I r ⊔ Ideal.span {C BiDual.second}) ∧
          (Ideal.Quotient.mk _ q = ψ r g → MvPolynomial.map (algebraMap ℂ BiDual) g -
            C BiDual.second * MvPolynomial.map (algebraMap ℂ BiDual) q ∈
              I r ⊔ Ideal.span {C BiDual.first}))
    (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) (hk : 1 ≤ k) (_hjk : k = j ∨ k = j + 1)
    (hz : z ∈ rowSpace ℂ T (graphTangentSpace T) N L j)
    (hw : ∀ z' ∈ rowSpace ℂ T (graphTangentSpace T) N L k, rowBracket z' w = 0) :
    ∃ (I : Role → Ideal (MvPolynomial (Fin 2) BiDual)) (H : Role → ℕ → MvPolynomial (Fin 2) ℂ),
      IsGraphPoint BiDual T I ∧
      ∀ r, IsRowLift (T.diagram r) N L j k (extendRow z r) (extendRow w r) (I r) (H r) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨φ, ⟨hφ, hφ'⟩, hz⟩ := hz
  obtain ⟨ψ, hψ, hψw⟩ := exists_upper_family hOne hN hw
  obtain ⟨I, hI, hLift⟩ := hLift hφ hψ
  have hφr (r : Role) : φ r ∈ lowerSector ℂ (T.diagram r) j L := by
    rw [lowerSector_eq_homogeneousSector]
    exact (mem_tangentFamilySector ..).mp hφ' r
  have hread (r : Role) (i : ℕ)
      (hi : (T.diagram r).rowLen i - (T.diagram r).rowLen (i + L) < j) :
      extendRow z r i = rowReading ℂ (T.diagram r) j L (φ r) i :=
    extendRow_eq_reading hN fun h ↦ hz (r, ⟨i, h⟩) hi
  have hcell (μ : YoungDiagram) (s : ℕ × ℕ) (c : ℂ) :
      Ideal.Quotient.mk (diagramIdeal ℂ μ) (C c * (X 0 ^ s.2 * X 1 ^ s.1)) = cellClass μ s c := by
    rw [cellClass, monomial_cellExponent]
  have hrow (i : ℕ) (d : ℕ) : (X 0 ^ d * X 1 ^ i : MvPolynomial (Fin 2) ℂ) =
      monomial (cellExponent (i, d)) 1 := by rw [monomial_cellExponent, C_1, one_mul]
  have key (r : Role) := exists_generators (μ := T.diagram r) (J := I r) isBiDual
    (hI.independent r) (fun g hg ↦ by
      obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (φ r ⟨g, hg⟩)
      exact ⟨q, (hLift r ⟨g, hg⟩ q).1 hq⟩) (N := N) (L := L) (j := j) (k := a + 1)
    (z := extendRow z r) (w := extendRow w r) (fun i hi ↦ extendRow_eq_zero z r (.inr hi))
    (fun i hi ↦ extendRow_eq_zero w r (.inr hi)) (fun i ↦ by
      rw [hrow i]
      refine (hLift r ⟨_, cell_mem (rowEnd_notMem i)⟩ _).1 ?_
      rw [isShift_lower (hφr r) _ (rowEnd_notMem i), hcell _ (i + L, _)]
      by_cases hi : (T.diagram r).rowLen i - (T.diagram r).rowLen (i + L) < j
      · rw [hread r i hi]
      · have : (i + L, (T.diagram r).rowLen i - j) ∉ T.diagram r := fun h ↦ by
          have h₁ := YoungDiagram.mem_iff_lt_rowLen.mp h
          have h₂ := (T.diagram r).rowLen_anti i (i + L) (Nat.le_add_right i L)
          omega
        rw [cellClass_eq_zero this, cellClass_eq_zero this]) fun i ↦ by
      rw [hrow i]
      refine (hLift r ⟨_, cell_mem (rowEnd_notMem i)⟩ _).2 ?_
      rw [hψw r _ (rowEnd_notMem i), sub_sub, Nat.sub_sub, hcell _ (i - (L + 1), _)]
      rfl
  choose H hH hm using key
  refine ⟨I, H, hI, fun r ↦ ⟨hH r, fun i hi ↦ extendRow_eq_zero z r hi,
    fun i hi ↦ extendRow_eq_zero w r hi, fun i hi ↦ ?_, fun i hi ↦ ?_,
    extendRow_eq_pred hN hk hw r, hm r⟩⟩
  · rw [hread r i (by have := (T.diagram r).rowLen_anti i (i + L) (Nat.le_add_right i L); omega)]
    exact rowReading_of_not_eligible _ _ _ _ _ fun h ↦ hi.not_ge h.1
  · have h₁ := (T.diagram r).rowLen_anti i (i + L + 1) (by omega)
    have h₂ := (T.diagram r).rowLen_anti i (i + 1) (Nat.le_succ _)
    have h₃ : i + 1 + L = i + L + 1 := by omega
    have h₄ := (T.diagram r).rowLen_anti (i + L) (i + L + 1) (Nat.le_succ _)
    rw [hread r i (by omega), ← Nat.cast_succ, hread r (i + 1) (by rw [h₃]; omega)]
    by_cases h : j ≤ (T.diagram r).rowLen i
    · exact lowerSector_reading_eq_next ℂ _ j L ⟨φ r, hφr r⟩ i ⟨h, by omega⟩
    · rw [rowReading_of_not_eligible _ _ _ _ _ fun h' ↦ h h'.1,
        rowReading_of_not_eligible _ _ _ _ _ fun h' ↦ h (h'.1.trans h₂)]

end QtSelection.ContentRule
