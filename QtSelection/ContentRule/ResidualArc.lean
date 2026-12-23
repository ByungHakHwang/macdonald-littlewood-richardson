import QtSelection.ContentRule.RectangleAlgebra
import QtSelection.Geometry.MonomialTangent.Grading
import QtSelection.LR.Horn.IndexSets.Schur
import QtSelection.Macdonald.Duality.LRConjugation

/-!
# The residual arc in the rectangles

The complements of the diagrams of a triple in rectangles with rows of length `d` have the
same Littlewood–Richardson coefficient as the triple. Given an arc in the union graph
through the monomial point of the triple, whose tangent vector has degree `(-j, l)`, we
construct an arc through the monomial point of the complementary triple. Its ideals are the
residual ideals in deformations of the rectangles. The readings of the two tangent vectors
at opposite rows have a constant sum.
-/

noncomputable section

namespace QtSelection.ContentRule

open MvPolynomial Geometry Geometry.MonomialTangent Geometry.Replication

local notation "O" => PowerSeries ℂ

section ComplementTriple

variable {d a b n : ℕ} {η : YoungDiagram}

/-- Each diagram of the complementary triple is the complement in its rectangle. -/
theorem diagram_complementTriple (d a b : ℕ) (T : DiagramTriple) (r : Role) :
    (complementTriple d a b T).diagram r =
      LR.Horn.rectangularComplement (rectangleHeight a b r) d (T.diagram r) := by
  cases r <;> rfl

private theorem rowLen_complement (η : YoungDiagram) {i : ℕ} (hi : i < n) :
    (LR.Horn.rectangularComplement n d η).rowLen i = d - η.rowLen (n - 1 - i) := by
  rw [LR.Horn.rowLen_rectangularComplement d η ⟨i, hi⟩, Fin.val_rev]
  congr 2
  dsimp
  omega

/-- The lengths of the rows of the complements inside the rectangles. -/
theorem rowLen_complementTriple (T : DiagramTriple) (r : Role) {i : ℕ}
    (hi : i < rectangleHeight a b r) : ((complementTriple d a b T).diagram r).rowLen i =
      d - (T.diagram r).rowLen (rectangleHeight a b r - 1 - i) := by
  rw [diagram_complementTriple, rowLen_complement _ hi]

theorem rowLen_complementTriple_eq_zero (T : DiagramTriple) (r : Role) {i : ℕ}
    (hi : rectangleHeight a b r ≤ i) : ((complementTriple d a b T).diagram r).rowLen i = 0 := by
  rw [diagram_complementTriple, LR.Horn.rowLen_rectangularComplement_eq_zero _ hi]

/-- The lengths of the columns of the complements inside the rectangles. -/
theorem colLen_complementTriple (T : DiagramTriple) (r : Role) {i : ℕ} (hi : i < d) :
    ((complementTriple d a b T).diagram r).colLen i =
      rectangleHeight a b r - (T.diagram r).colLen (d - 1 - i) := by
  rw [diagram_complementTriple, ← YoungDiagram.rowLen_transpose,
    LR.Horn.transpose_rectangularComplement, rowLen_complement _ hi, YoungDiagram.rowLen_transpose]

theorem colLen_complementTriple_eq_zero (T : DiagramTriple) (r : Role) {i : ℕ} (hi : d ≤ i) :
    ((complementTriple d a b T).diagram r).colLen i = 0 := by
  rw [diagram_complementTriple, ← YoungDiagram.rowLen_transpose,
    LR.Horn.transpose_rectangularComplement, LR.Horn.rowLen_rectangularComplement_eq_zero _ hi]

/-- The columns of the complements are at most as long as those of the rectangles. -/
theorem colLen_complementTriple_le (T : DiagramTriple) (r : Role) (i : ℕ) :
    ((complementTriple d a b T).diagram r).colLen i ≤ rectangleHeight a b r := by
  rcases lt_or_ge i d with h | h
  · exact (colLen_complementTriple T r h).trans_le (Nat.sub_le _ _)
  · exact (colLen_complementTriple_eq_zero T r h).trans_le (Nat.zero_le _)

/-- The rows of the complements have length at most `d`. -/
theorem rowLen_complementTriple_le (T : DiagramTriple) (r : Role) (i : ℕ) :
    ((complementTriple d a b T).diagram r).rowLen i ≤ d := by
  rcases lt_or_ge i (rectangleHeight a b r) with h | h
  · exact (rowLen_complementTriple T r h).trans_le (Nat.sub_le _ _)
  · exact (rowLen_complementTriple_eq_zero T r h).trans_le (Nat.zero_le _)

private theorem ext_rowLen {μ ν : YoungDiagram} (h : ∀ i, μ.rowLen i = ν.rowLen i) : μ = ν := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, h]

private theorem complement_complement (hn : η.colLen 0 ≤ n) (hd : η.rowLen 0 ≤ d) :
    LR.Horn.rectangularComplement n d (LR.Horn.rectangularComplement n d η) = η := by
  refine ext_rowLen fun i ↦ ?_
  rcases lt_or_ge i n with hi | hi
  · have h := η.rowLen_anti 0 i (Nat.zero_le _)
    rw [rowLen_complement _ hi, rowLen_complement _ (by omega),
      show n - 1 - (n - 1 - i) = i by omega]
    omega
  · rw [LR.Horn.rowLen_rectangularComplement_eq_zero _ hi]
    by_contra h
    have := (rowLen_pos_iff_lt_height η i).mp (Nat.pos_of_ne_zero (Ne.symm h))
    omega

/-- Complementation is an involution. -/
theorem complementTriple_complementTriple {T : DiagramTriple}
    (hn : ∀ r, (T.diagram r).colLen 0 ≤ rectangleHeight a b r)
    (hd : ∀ r, (T.diagram r).rowLen 0 ≤ d) :
    complementTriple d a b (complementTriple d a b T) = T := by
  obtain ⟨lam, mu, nu⟩ := T
  exact (DiagramTriple.mk.injEq ..).mpr ⟨complement_complement (hn .left) (hd .left),
    complement_complement (hn .right) (hd .right), complement_complement (hn .output) (hd .output)⟩

/-- Complementation preserves the Littlewood–Richardson coefficient. -/
theorem coefficient_complementTriple {T : DiagramTriple}
    (hn : ∀ r, (T.diagram r).colLen 0 ≤ rectangleHeight a b r)
    (hd : ∀ r, (T.diagram r).rowLen 0 ≤ d) :
    LR.coefficient (complementTriple d a b T).left (complementTriple d a b T).right
      (complementTriple d a b T).output = LR.coefficient T.left T.right T.output := by
  rw [← LR.coefficient_transpose, ← LR.coefficient_transpose T.left]
  simp only [complementTriple, LR.Horn.transpose_rectangularComplement]
  apply LR.Horn.coefficient_rectangularComplement <;>
    simp only [YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose]
  exacts [hd .left, hd .right, hd .output, hn .left, hn .right, hn .output]

/-- The cells of the complement are opposite to the cells outside the diagram. -/
private theorem mem_complement_iff {μ : YoungDiagram}
    (hμ : ∀ i < n, μ.rowLen i = d - η.rowLen (n - 1 - i)) (hμ' : ∀ i, n ≤ i → μ.rowLen i = 0)
    (c : ℕ × ℕ) : c ∈ μ.cells ↔
      c ∈ rectangleCells n d ∧ (n - 1 - c.1, d - 1 - c.2) ∉ η.cells := by
  obtain ⟨i, k⟩ := c
  rw [mem_rectangleCells, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
  rcases lt_or_ge i n with hi | hi
  · rw [hμ i hi]
    dsimp only
    omega
  · rw [hμ' i hi]
    dsimp only
    omega

private theorem card_complement_add {μ : YoungDiagram}
    (hμ : ∀ i < n, μ.rowLen i = d - η.rowLen (n - 1 - i)) (hμ' : ∀ i, n ≤ i → μ.rowLen i = 0)
    (hn : η.colLen 0 ≤ n) (hd : η.rowLen 0 ≤ d) : μ.card + η.card = n * d := by
  have hsub : η.cells ⊆ rectangleCells n d := by
    rintro ⟨i, k⟩ hc
    rw [YoungDiagram.mem_cells] at hc
    have h₁ := η.rowLen_anti 0 i (Nat.zero_le _)
    have h₂ := η.colLen_anti 0 k (Nat.zero_le _)
    have h₃ := YoungDiagram.mem_iff_lt_rowLen.mp hc
    have h₄ := YoungDiagram.mem_iff_lt_colLen.mp hc
    rw [mem_rectangleCells]
    dsimp only
    omega
  have hcard : μ.cells.card = (rectangleCells n d \ η.cells).card := by
    let opp (c : ℕ × ℕ) : ℕ × ℕ := (n - 1 - c.1, d - 1 - c.2)
    have hopp {c} (hc : c ∈ rectangleCells n d) :
        opp c ∈ rectangleCells n d ∧ opp (opp c) = c := by
      rw [mem_rectangleCells] at hc ⊢
      refine ⟨⟨?_, ?_⟩, Prod.ext ?_ ?_⟩ <;> dsimp only [opp] <;> omega
    refine Finset.card_nbij' opp opp (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun c hc ↦ ?_) fun c hc ↦ ?_
    · obtain ⟨h₁, h₂⟩ := (mem_complement_iff hμ hμ' c).mp hc
      exact Finset.mem_sdiff.mpr ⟨(hopp h₁).1, h₂⟩
    · obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hc
      refine (mem_complement_iff hμ hμ' _).mpr ⟨(hopp h₁).1, ?_⟩
      change opp (opp c) ∉ _
      rwa [(hopp h₁).2]
    · exact (hopp ((mem_complement_iff hμ hμ' c).mp hc).1).2
    · exact (hopp (Finset.mem_sdiff.mp hc).1).2
  change μ.cells.card + η.cells.card = _
  rw [hcard, Finset.card_sdiff_add_card_eq_card hsub, rectangleCells, Finset.card_product,
    Finset.card_range, Finset.card_range]

end ComplementTriple

section Rows

/-- A complex number as a constant polynomial. -/
private def scalar : ℂ →+* ArcPlane := C.comp PowerSeries.C

/-- The generator of a monomial ideal in one row, deformed to the first order in degree
`(-j, l)` with the coefficients `w`. -/
private def deformedRow (μ : YoungDiagram) (j l : ℕ) (w : ℕ → ℂ) (i : ℕ) : ArcPlane :=
  arcMonomial (i, μ.rowLen i) - arcParameter * (scalar (w i) * arcMonomial (i + l, μ.rowLen i - j))

private theorem arcLift_monomial (e : Exponent) (a : ℂ) :
    arcLift (monomial e a) = scalar a * arcMonomial (e 1, e 0) := by
  rw [arcLift, map_monomial, arcMonomial_eq, cellExponent_roundTrip, scalar, RingHom.comp_apply,
    C_mul_monomial, mul_one]

private theorem arcMonomial_split (i i' c c' : ℕ) :
    arcMonomial (i + i', c + c') = arcMonomial (i', c') * arcMonomial (i, c) := by
  rw [arcMonomial_mul, Prod.mk_add_mk, add_comm i, add_comm c]

variable {I : Ideal ArcPlane} {μ : YoungDiagram} {j l : ℕ} {w : ℕ → ℂ}

private theorem le_rowLen_of_reading_ne_zero (hw : w ∈ readingSubmodule ℂ μ j l) (i : ℕ)
    (hi : w i ≠ 0) : j ≤ μ.rowLen i := by
  by_contra hj
  exact hi (hw.1 i fun he ↦ hj he.1)

private theorem arcParameter_mul_mem {p : ArcPlane}
    (hp : p ∈ I ⊔ Ideal.span {arcParameter ^ 1}) :
    arcParameter * p ∈ I ⊔ Ideal.span {arcParameter ^ 2} := by
  obtain ⟨q, hq⟩ := mem_sup_arcParameter.mp hp
  refine mem_sup_arcParameter.mpr ⟨q, ?_⟩
  convert I.mul_mem_left arcParameter hq using 1
  rw [X_pow_smul_eq, X_pow_smul_eq]
  ring

private theorem sup_two_le_sup_one : I ⊔ Ideal.span {arcParameter ^ 2} ≤
    I ⊔ Ideal.span {arcParameter ^ 1} :=
  sup_le_sup_left (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ one_le_two)) _

/-- The deformed equation at a cell outside the diagram. -/
private theorem deformed_mem (hw : ∀ i, w i ≠ 0 → j ≤ μ.rowLen i)
    (h : ∀ i, deformedRow μ j l w i ∈ I) {i c : ℕ}
    (hc : μ.rowLen i ≤ c) :
    arcMonomial (i, c) - arcParameter * (scalar (w i) * arcMonomial (i + l, c - j)) ∈ I := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hc
  have h₁ := arcMonomial_split i 0 (μ.rowLen i) m
  have h₂ : scalar (w i) * arcMonomial (i + l, μ.rowLen i + m - j) =
      arcMonomial (0, m) * (scalar (w i) * arcMonomial (i + l, μ.rowLen i - j)) := by
    by_cases h0 : w i = 0
    · rw [h0, map_zero, zero_mul, zero_mul, mul_zero]
    · have h₃ := arcMonomial_split (i + l) 0 (μ.rowLen i - j) m
      rw [add_zero, ← Nat.sub_add_comm (hw i h0)] at h₃
      rw [h₃]
      ring
  rw [add_zero] at h₁
  have h₄ : arcMonomial (i, μ.rowLen i + m) - arcParameter * (scalar (w i) *
      arcMonomial (i + l, μ.rowLen i + m - j)) = arcMonomial (0, m) * deformedRow μ j l w i := by
    rw [h₁, h₂, deformedRow]
    ring
  exact h₄ ▸ I.mul_mem_left _ (h i)

/-- A monomial outside the diagram lies in the ideal modulo `t`. -/
private theorem outside_mem (hw : ∀ i, w i ≠ 0 → j ≤ μ.rowLen i)
    (h : ∀ i, deformedRow μ j l w i ∈ I ⊔ Ideal.span {arcParameter ^ 2}) {c : ℕ × ℕ}
    (hc : c ∉ μ.cells) : arcMonomial c ∈ I ⊔ Ideal.span {arcParameter ^ 1} := by
  rw [YoungDiagram.mem_cells, ← Prod.mk.eta (p := c), YoungDiagram.mem_iff_lt_rowLen, not_lt] at hc
  have h₁ := sup_two_le_sup_one (deformed_mem hw h hc)
  rw [← sub_add_cancel (arcMonomial c) (arcParameter * (scalar (w c.1) *
    arcMonomial (c.1 + l, c.2 - j)))]
  exact add_mem h₁ (Ideal.mem_sup_right (Ideal.mul_mem_right _ _
    (Ideal.mem_span_singleton.mpr (by rw [pow_one]))))

/-- The monomials in the diagram span the quotient modulo `t`. -/
private theorem exists_sub_arcSum_mem (hw : ∀ i, w i ≠ 0 → j ≤ μ.rowLen i)
    (h : ∀ i, deformedRow μ j l w i ∈ I ⊔ Ideal.span {arcParameter ^ 2}) (q : ArcPlane) :
    ∃ v, q - arcSum μ.cells v ∈ I ⊔ Ideal.span {arcParameter ^ 1} := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial e a =>
    have he : monomial e a = a • arcMonomial (e 1, e 0) := by
      rw [arcMonomial_eq, cellExponent_roundTrip, smul_monomial, smul_eq_mul, mul_one]
    rw [he]
    by_cases hc : (e 1, e 0) ∈ μ.cells
    · refine ⟨a • Pi.single ⟨_, hc⟩ 1, ?_⟩
      rw [map_smul, arcSum_single, sub_self]
      exact zero_mem _
    · refine ⟨0, ?_⟩
      rw [map_zero (arcSum μ.cells), sub_zero, smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ (outside_mem hw h hc)
  | add p q hp hq =>
    obtain ⟨v, hv⟩ := hp
    obtain ⟨v', hv'⟩ := hq
    exact ⟨v + v', by rw [map_add, add_sub_add_comm]; exact add_mem hv hv'⟩

/-- Modulo `t ^ 2`, the ideal is generated by the deformed rows. -/
private theorem le_span_deformedRow (hI : HasMonomialBasis I μ.cells)
    (hw : ∀ i, w i ≠ 0 → j ≤ μ.rowLen i)
    (h : ∀ i, deformedRow μ j l w i ∈ I ⊔ Ideal.span {arcParameter ^ 2}) :
    I ≤ Ideal.span (Set.range (deformedRow μ j l w)) ⊔ Ideal.span {arcParameter ^ 2} := by
  intro q hq
  set E := Ideal.span (Set.range (deformedRow μ j l w))
  have hE (i) : deformedRow μ j l w i ∈ E ⊔ Ideal.span {arcParameter ^ 2} :=
    Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
  have hEI : E ⊔ Ideal.span {arcParameter ^ 2} ≤ I ⊔ Ideal.span {arcParameter ^ 2} :=
    sup_le (Ideal.span_le.mpr (Set.range_subset_iff.mpr h)) le_sup_right
  obtain ⟨v, hv⟩ := exists_sub_arcSum_mem hw hE q
  obtain ⟨r, hr⟩ := mem_sup_arcParameter.mp hv
  obtain ⟨v', hv'⟩ := exists_sub_arcSum_mem hw hE r
  have key : q - arcSum _ (v + (PowerSeries.X : O) • v') ∈
      E ⊔ Ideal.span {arcParameter ^ 2} := by
    convert add_mem (Ideal.mem_sup_left hr) (arcParameter_mul_mem hv') using 1
    rw [map_add, map_smul, pow_one, X_smul_eq, X_smul_eq]
    ring
  set v₁ := v + (PowerSeries.X : O) • v'
  obtain ⟨N, hN, hker, hsum⟩ := hI.exists_normalForm
  have h₁ : arcSum _ v₁ ∈ I ⊔ Ideal.span {arcParameter ^ 2} := by
    rw [← sub_sub_cancel q (arcSum _ v₁)]
    exact sub_mem (Ideal.mem_sup_left hq) (hEI key)
  rw [HasMonomialBasis.mem_sup_iff hN hker, hsum] at h₁
  choose v₂ hv₂ using h₁
  have h₂ : v₁ = (PowerSeries.X ^ 2 : O) • v₂ := funext hv₂
  rw [← sub_add_cancel q (arcSum _ v₁)]
  refine add_mem key (Ideal.mem_sup_right (mem_span_arcParameter.mpr ⟨arcSum _ v₂, ?_⟩))
  rw [← map_smul, h₂]

variable
  {φ : diagramIdeal ℂ μ →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ diagramIdeal ℂ μ}

private theorem arcLift_rowGenerator (i : GeneratorRow μ) :
    arcLift (rowGenerator ℂ μ i).1 = arcMonomial (i, μ.rowLen i) := by
  change arcLift (rowPolynomial ℂ (diagramRowLengths μ) i) = _
  rw [rowPolynomial_eq_monomial, arcLift_monomial, map_one, one_mul, cellExponent_zero,
    cellExponent_one]
  rfl

/-- The ideal contains the deformed rows of its tangent vector modulo `t ^ 2`. -/
private theorem deformedRow_mem (hφ : φ ∈ lowerSector ℂ μ j l)
    (h : ∀ (g : diagramIdeal ℂ μ) (q : MvPolynomial (Fin 2) ℂ), Ideal.Quotient.mk _ q = φ g →
      arcLift g - arcParameter * arcLift q ∈ I ⊔ Ideal.span {arcParameter ^ 2}) (i : ℕ) :
    deformedRow μ j l (rowReading ℂ μ j l φ) i ∈ I ⊔ Ideal.span {arcParameter ^ 2} := by
  have hrow (i : GeneratorRow μ) :
      deformedRow μ j l (rowReading ℂ μ j l φ) i ∈ I ⊔ Ideal.span {arcParameter ^ 2} := by
    have h₁ := h _ _ (lowerSector_image_eq_monomial ℂ μ j l hφ i).symm
    rwa [arcLift_rowGenerator, arcLift_monomial, cellExponent_zero, cellExponent_one] at h₁
  by_cases hi : i < μ.colLen 0 + 1
  · exact hrow ⟨i, hi⟩
  · have hzero {k : ℕ} (hk : μ.colLen 0 ≤ k) : μ.rowLen k = 0 :=
      Nat.eq_zero_of_not_pos fun h ↦ absurd ((rowLen_pos_iff_lt_height μ k).mp h) hk.not_gt
    have hw {k : ℕ} (hk : μ.colLen 0 ≤ k) :
        deformedRow μ j l (rowReading ℂ μ j l φ) k = arcMonomial (k, 0) := by
      rw [deformedRow, hzero hk, rowReading_of_not_eligible, map_zero, zero_mul, mul_zero,
        sub_zero]
      exact fun he ↦ hk.not_gt he.lt_height
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show μ.colLen 0 ≤ i by omega)
    have h₁ := hrow ⟨μ.colLen 0, Nat.lt_succ_self _⟩
    rw [hw le_rfl] at h₁
    rw [hw (Nat.le_add_right _ _)]
    exact arcMonomial_split (μ.colLen 0) m 0 0 ▸ Ideal.mul_mem_left _ _ h₁

/-- An ideal that contains the deformed rows of a tangent vector modulo `t ^ 2` is a
deformation in the direction of this vector. -/
private theorem first_of_deformedRow (hφ : φ ∈ lowerSector ℂ μ j l)
    (h : ∀ i, deformedRow μ j l (rowReading ℂ μ j l φ) i ∈ I ⊔ Ideal.span {arcParameter ^ 2})
    (g : diagramIdeal ℂ μ) (q : MvPolynomial (Fin 2) ℂ) (hq : Ideal.Quotient.mk _ q = φ g) :
    arcLift g - arcParameter * arcLift q ∈ I ⊔ Ideal.span {arcParameter ^ 2} := by
  have hw := le_rowLen_of_reading_ne_zero (readLowerHom ℂ μ j l ⟨φ, hφ⟩).2
  have hdiag : ∀ r ∈ diagramIdeal ℂ μ, arcLift r ∈ I ⊔ Ideal.span {arcParameter ^ 1} := by
    suffices diagramIdeal ℂ μ ≤ (I ⊔ Ideal.span {arcParameter ^ 1}).comap arcLift from
      fun r hr ↦ this hr
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨e, he, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, arcLift_monomial]
    exact Ideal.mul_mem_left _ _ (outside_mem hw h he)
  obtain ⟨f, rfl⟩ := idealRowCombination_surjective ℂ μ g
  let m (i : GeneratorRow μ) : MvPolynomial (Fin 2) ℂ :=
    monomial (cellExponent (lowerTarget μ j l i)) (rowReading ℂ μ j l φ i)
  have hr : q - ∑ i, f i * m i ∈ diagramIdeal ℂ μ := by
    rw [← Ideal.Quotient.eq, hq, idealRowCombination, Fintype.linearCombination_apply, map_sum,
      map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, lowerSector_image_eq_monomial ℂ μ j l hφ i, map_mul]
    rfl
  have h₁ : arcLift (idealRowCombination ℂ μ f).1 = ∑ i, arcLift (f i) *
      arcMonomial (i, μ.rowLen i) := by
    simp only [idealRowCombination, Fintype.linearCombination_apply,
      AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, smul_eq_mul, map_sum, map_mul,
      arcLift_rowGenerator]
  have h₂ (i) : arcLift (m i) = scalar (rowReading ℂ μ j l φ i) *
      arcMonomial (i + l, μ.rowLen i - j) := by
    simp only [m, arcLift_monomial, cellExponent_zero, cellExponent_one, lowerTarget]
  have h₃ : arcLift (idealRowCombination ℂ μ f).1 - arcParameter * arcLift q =
      ∑ i, arcLift (f i) * deformedRow μ j l (rowReading ℂ μ j l φ) i -
        arcParameter * arcLift (q - ∑ i, f i * m i) := by
    have h₄ : ∑ i, arcLift (f i) * deformedRow μ j l (rowReading ℂ μ j l φ) i =
        ∑ i, arcLift (f i) * arcMonomial (i, μ.rowLen i) -
          arcParameter * ∑ i, arcLift (f i) * arcLift (m i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [h₂, deformedRow]
      ring
    rw [h₄, h₁, map_sub, map_sum]
    simp only [map_mul]
    ring
  rw [h₃]
  exact sub_mem (sum_mem fun i _ ↦ Ideal.mul_mem_left _ _ (h i)) (arcParameter_mul_mem (hdiag _ hr))

end Rows

section Complement

variable {η μ : YoungDiagram} {n d j l : ℕ} {u : ℂ} {w : ℕ → ℂ}

/-- The readings of the residual arc in degree `(-j, l)`. -/
private def complementReading (μ : YoungDiagram) (n j l : ℕ) (u : ℂ) (w : ℕ → ℂ) (i : ℕ) : ℂ :=
  if Eligible μ j l i then u - w (n - l - 1 - i) else 0

/-- The readings at two rows agree if the monomial of the upper row is standard at the lower
row. -/
private theorem reading_eq_of_le (hw : w ∈ readingSubmodule ℂ η j l) {k i : ℕ} (hki : k ≤ i)
    (h : η.rowLen k < η.rowLen (i + l) + j) : w k = w i := by
  induction i, hki using Nat.le_induction with
  | base => rfl
  | succ i hki ih =>
    have h₁ := η.rowLen_anti (i + l) (i + 1 + l) (by omega)
    have h₂ := η.rowLen_anti k i hki
    rw [ih (by omega)]
    by_cases hj : j ≤ η.rowLen i
    · exact hw.2 i ⟨hj, by rw [Nat.add_right_comm]; omega⟩
    · have h₃ := η.rowLen_anti i (i + 1) (by omega)
      rw [hw.1 i fun h ↦ hj h.1, hw.1 (i + 1) fun h ↦ hj (h.1.trans h₃)]

/-- The readings at opposite rows have the sum `u`. -/
private theorem complementReading_eq (hη : η.rowLen 0 ≤ d)
    (hμ : ∀ i < n, μ.rowLen i = d - η.rowLen (n - 1 - i))
    (hu : ∀ i, d < η.rowLen (i + l) + j → w i = u) {i : ℕ} (hi : i + l < n)
    (h : η.rowLen i < η.rowLen (i + l) + j) :
    complementReading μ n j l u w (n - l - 1 - i) = u - w i := by
  have h₁ := hμ (n - l - 1 - i) (by omega)
  have h₂ := hμ (n - l - 1 - i + l) (by omega)
  rw [show n - 1 - (n - l - 1 - i) = i + l by omega] at h₁
  rw [show n - 1 - (n - l - 1 - i + l) = i by omega] at h₂
  have h₃ := η.rowLen_anti 0 (i + l) (Nat.zero_le _)
  rw [complementReading, show n - l - 1 - (n - l - 1 - i) = i by omega]
  split_ifs with he
  · rfl
  · rw [hu i, sub_self]
    by_contra hd
    exact he ⟨by omega, by omega⟩

private theorem complementReading_mem (hη : η.rowLen 0 ≤ d)
    (hμ : ∀ i < n, μ.rowLen i = d - η.rowLen (n - 1 - i)) (hμ' : ∀ i, n ≤ i → μ.rowLen i = 0)
    (hw : w ∈ readingSubmodule ℂ η j l) (hu : ∀ i, d < η.rowLen (i + l) + j → w i = u) :
    complementReading μ n j l u w ∈ readingSubmodule ℂ μ j l := by
  refine ⟨fun i hi ↦ ite_eq_right hi, fun i hi ↦ ?_⟩
  have hi' : i + l + 1 < n := by
    by_contra h
    have := hμ' (i + l + 1) (by omega)
    have := hi.2
    omega
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + (i + l + 1) := ⟨n - 1 - (i + l + 1), by omega⟩
  have h₁ := hμ i (by omega)
  have h₂ := hμ (i + l + 1) (by omega)
  have h₃ := hi.1
  have h₄ := hi.2
  rw [show k + 1 + (i + l + 1) - 1 - i = k + 1 + l by omega] at h₁
  rw [show k + 1 + (i + l + 1) - 1 - (i + l + 1) = k by omega] at h₂
  have h₅ := η.rowLen_anti k (k + 1) (by omega)
  have h₆ := η.rowLen_anti (k + l) (k + 1 + l) (by omega)
  have e₁ := complementReading_eq hη hμ hu (i := k + 1) (by omega) (by omega)
  have e₂ := complementReading_eq hη hμ hu (i := k) (by omega) (by omega)
  rw [show k + 1 + (i + l + 1) - l - 1 - (k + 1) = i by omega] at e₁
  rw [show k + 1 + (i + l + 1) - l - 1 - k = i + 1 by omega] at e₂
  rw [e₁, e₂, reading_eq_of_le hw (show k ≤ k + 1 by omega) (by omega)]

/-- The products of the deformed rows of a diagram and of its complement vanish modulo
`x ^ d - t * u * x ^ (d - j) * y ^ l`, `y ^ n` and `t ^ 2`. -/
private theorem deformedRow_mul_mem (hη : η.rowLen 0 ≤ d) (hjd : j ≤ d)
    (hμ : ∀ i < n, μ.rowLen i = d - η.rowLen (n - 1 - i))
    (hw : w ∈ readingSubmodule ℂ η j l) (hu : ∀ i, d < η.rowLen (i + l) + j → w i = u)
    {K : Ideal ArcPlane} (ht : arcParameter ^ 2 ∈ K) (hY : X 1 ^ n ∈ K)
    (hX : X 0 ^ d - arcParameter * (scalar u * arcMonomial (l, d - j)) ∈ K) (i k : ℕ) :
    deformedRow μ j l (complementReading μ n j l u w) i * deformedRow η j l w k ∈ K := by
  have hY' {p : ℕ} (c : ℕ) (hp : n ≤ p) : arcMonomial (p, c) ∈ K :=
    Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (pow_dvd_pow _ hp) hY)
  have hX' (p c : ℕ) : arcMonomial (p, d + c) -
      arcParameter * (scalar u * arcMonomial (p + l, d + c - j)) ∈ K := by
    have h₁ := arcMonomial_split 0 p d c
    have h₂ := arcMonomial_split l p (d - j) c
    rw [zero_add] at h₁
    rw [add_comm l, ← Nat.sub_add_comm hjd] at h₂
    rw [h₁, h₂]
    convert K.mul_mem_left (arcMonomial (p, c)) hX using 1
    simp only [arcMonomial, pow_zero, mul_one]
    ring
  have hX'' (p c : ℕ) (hc : d ≤ c) : arcParameter * arcMonomial (p, c) ∈ K := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hc
    convert add_mem (K.mul_mem_left arcParameter (hX' p m))
      (K.mul_mem_right (scalar u * arcMonomial (p + l, d + m - j)) ht) using 1
    ring
  set v := complementReading μ n j l u w with hv
  have hv0 (h : v i ≠ 0) : j ≤ μ.rowLen i := by
    by_contra hj
    exact h (ite_eq_right fun he ↦ hj he.1)
  have e₁ : scalar (v i) * arcMonomial (i + l, μ.rowLen i - j) * arcMonomial (k, η.rowLen k) =
      scalar (v i) * arcMonomial (i + k + l, μ.rowLen i + η.rowLen k - j) := by
    by_cases h : v i = 0
    · rw [h, map_zero, zero_mul, zero_mul, zero_mul]
    · rw [mul_assoc, arcMonomial_mul, Prod.mk_add_mk, Nat.add_right_comm,
        ← Nat.sub_add_comm (hv0 h)]
  have e₂ : arcMonomial (i, μ.rowLen i) * (scalar (w k) * arcMonomial (k + l, η.rowLen k - j)) =
      scalar (w k) * arcMonomial (i + k + l, μ.rowLen i + η.rowLen k - j) := by
    by_cases h : w k = 0
    · rw [h, map_zero, zero_mul, zero_mul, mul_zero]
    · rw [mul_left_comm, arcMonomial_mul, Prod.mk_add_mk, ← add_assoc,
        ← Nat.add_sub_assoc (le_rowLen_of_reading_ne_zero hw k h)]
  have key : deformedRow μ j l v i * deformedRow η j l w k =
      arcMonomial (i + k, μ.rowLen i + η.rowLen k) - arcParameter * ((scalar (v i) +
        scalar (w k)) * arcMonomial (i + k + l, μ.rowLen i + η.rowLen k - j)) +
      arcParameter ^ 2 * (scalar (v i) * arcMonomial (i + l, μ.rowLen i - j) *
        (scalar (w k) * arcMonomial (k + l, η.rowLen k - j))) := by
    have e₃ : arcMonomial (i, μ.rowLen i) * arcMonomial (k, η.rowLen k) =
      arcMonomial (i + k, μ.rowLen i + η.rowLen k) := arcMonomial_mul ..
    simp only [deformedRow]
    linear_combination e₃ - arcParameter * e₁ - arcParameter * e₂
  rw [key]
  refine add_mem ?_ (K.mul_mem_right _ ht)
  by_cases hik : n ≤ i + k
  · exact sub_mem (hY' _ hik) (K.mul_mem_left _ (K.mul_mem_left _ (hY' _ (by omega))))
  have h₁ := hμ i (by omega)
  have h₂ := η.rowLen_anti k (n - 1 - i) (by omega)
  have h₃ := η.rowLen_anti 0 (n - 1 - i) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, μ.rowLen i + η.rowLen k = d + m := Nat.exists_eq_add_of_le (by omega)
  rw [hm]
  suffices arcParameter * ((scalar u - scalar (v i) - scalar (w k)) *
      arcMonomial (i + k + l, d + m - j)) ∈ K by
    convert add_mem (hX' (i + k) m) this using 1
    ring
  by_cases hikl : n ≤ i + k + l
  · exact K.mul_mem_left _ (K.mul_mem_left _ (hY' _ hikl))
  by_cases hmj : d ≤ d + m - j
  · rw [mul_left_comm]
    exact K.mul_mem_left _ (hX'' _ _ hmj)
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 + i + l := ⟨n - 1 - i - l, by omega⟩
  rw [show q + 1 + i + l - 1 - i = q + l by omega] at h₁ h₂ h₃
  have h₄ := η.rowLen_anti k q (by omega)
  have h₅ := complementReading_eq hη hμ hu (i := q) (by omega) (by omega)
  rw [show q + 1 + i + l - l - 1 - q = i by omega, ← hv] at h₅
  rw [h₅, reading_eq_of_le hw (show k ≤ q by omega) (by omega), map_sub, sub_sub_cancel, sub_self,
    zero_mul, mul_zero]
  exact zero_mem _

end Complement

section Horizontal

variable {I : Ideal ArcPlane} {η : YoungDiagram} {d j l : ℕ} {u : ℂ} {w : ℕ → ℂ}

/-- The deformation of `x ^ d` in degree `(-j, l)` with the coefficient `u`. -/
private def deformedPower (d j l : ℕ) (u : ℂ) : ArcPlane :=
  X 0 ^ d - arcParameter * (scalar u * arcMonomial (l, d - j))

/-- The ideal of the output contains the deformation of `x ^ d` modulo `t ^ 2`. -/
private theorem deformedPower_mem (hd : η.rowLen 0 ≤ d) (hw : w ∈ readingSubmodule ℂ η j l)
    (h : ∀ i, deformedRow η j l w i ∈ I ⊔ Ideal.span {arcParameter ^ 2})
    (hu : d < η.rowLen l + j → w 0 = u) :
    deformedPower d j l u ∈ I ⊔ Ideal.span {arcParameter ^ 2} := by
  have hw0 := le_rowLen_of_reading_ne_zero hw
  have h₁ := deformed_mem hw0 h hd
  have h₂ : arcMonomial (0, d) = X 0 ^ d := by rw [arcMonomial, pow_zero, mul_one]
  rw [zero_add, h₂] at h₁
  by_cases hl : d < η.rowLen l + j
  · rwa [hu hl] at h₁
  · have h₃ : arcMonomial (l, d - j) ∈ I ⊔ Ideal.span {arcParameter ^ 1} := by
      refine outside_mem hw0 h ?_
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
      omega
    convert add_mem h₁ (arcParameter_mul_mem (Ideal.mul_mem_left _ (scalar (w 0) - scalar u) h₃))
      using 1
    rw [deformedPower]
    ring

/-- The deformation of `x ^ d` determines the readings at the long rows. -/
private theorem reading_eq_of_deformedPower_mem (hI : HasMonomialBasis I η.cells)
    (hd : η.rowLen 0 ≤ d) (hjd : j ≤ d) (hw : w ∈ readingSubmodule ℂ η j l)
    (h : ∀ i, deformedRow η j l w i ∈ I ⊔ Ideal.span {arcParameter ^ 2})
    (hu : deformedPower d j l u ∈ I ⊔ Ideal.span {arcParameter ^ 2}) {i : ℕ}
    (hi : d < η.rowLen (i + l) + j) : w i = u := by
  have hw0 := le_rowLen_of_reading_ne_zero hw
  have h₁ := deformed_mem hw0 h ((η.rowLen_anti 0 i (Nat.zero_le _)).trans hd)
  have hc : (i + l, d - j) ∈ η.cells := by
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    omega
  have h₂ : (PowerSeries.X : O) • PowerSeries.C (u - w i) • arcMonomial (i + l, d - j) ∈
      I ⊔ Ideal.span {arcParameter ^ 2} := by
    have h₃ := arcMonomial_split l i (d - j) 0
    have h₄ : arcMonomial (i, d) = arcMonomial (i, 0) * X 0 ^ d := by
      simp only [arcMonomial, pow_zero, one_mul]
      ring
    rw [add_comm l, add_zero] at h₃
    convert sub_mem h₁ (Ideal.mul_mem_left _ (arcMonomial (i, 0)) hu) using 1
    rw [h₄, h₃, deformedPower, X_smul_eq, smul_eq_C_mul, map_sub, map_sub]
    simp only [scalar, RingHom.comp_apply]
    ring
  obtain ⟨N, hN, hker, hsum⟩ := hI.exists_normalForm
  have h₃ := (HasMonomialBasis.mem_sup_iff hN hker).mp h₂ ⟨_, hc⟩
  rw [map_smul, map_smul, ← arcSum_single ⟨_, hc⟩, hsum, Pi.smul_apply, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, sq,
    mul_dvd_mul_iff_left PowerSeries.X_ne_zero, PowerSeries.X_dvd_iff,
    PowerSeries.constantCoeff_C, sub_eq_zero] at h₃
  exact h₃.symm

end Horizontal

section Main

/-- The residual ideal of one diagram in a rectangle, its tangent vector and the readings. -/
private theorem exists_residual_diagram {I J : Ideal ArcPlane} {η μ : YoungDiagram}
    {n d j l : ℕ} {u : ℂ} {φ : diagramIdeal ℂ η →ₗ[MvPolynomial (Fin 2) ℂ]
      MvPolynomial (Fin 2) ℂ ⧸ diagramIdeal ℂ η}
    (hI : HasMonomialBasis I η.cells) (hJ : HasMonomialBasis J (rectangleCells n d)) (hJI : J ≤ I)
    (hφ : φ ∈ lowerSector ℂ η j l)
    (h : ∀ (g : diagramIdeal ℂ η) (q : MvPolynomial (Fin 2) ℂ), Ideal.Quotient.mk _ q = φ g →
      arcLift g - arcParameter * arcLift q ∈ I ⊔ Ideal.span {arcParameter ^ 2})
    (hη : η.rowLen 0 ≤ d) (hj : 1 ≤ j) (hjd : j ≤ d) (hl : l < n)
    (hμ : ∀ i < n, μ.rowLen i = d - η.rowLen (n - 1 - i)) (hμ' : ∀ i, n ≤ i → μ.rowLen i = 0)
    (hX : deformedPower d j l u ∈ J ⊔ Ideal.span {arcParameter ^ 2})
    (hY : X 1 ^ n ∈ J ⊔ Ideal.span {arcParameter ^ 2}) :
    HasMonomialBasis (J.colon I) μ.cells ∧ ∃ ψ ∈ lowerSector ℂ μ j l,
      (∀ (g : diagramIdeal ℂ μ) (q : MvPolynomial (Fin 2) ℂ), Ideal.Quotient.mk _ q = ψ g →
        arcLift g - arcParameter * arcLift q ∈
          J.colon I ⊔ Ideal.span {arcParameter ^ 2}) ∧
      ∀ i, i + l < n → η.rowLen i - η.rowLen (i + l) < j →
        rowReading ℂ η j l φ i + rowReading ℂ μ j l ψ (n - l - 1 - i) = u := by
  have hrow := deformedRow_mem hφ h
  have hw := (readLowerHom ℂ η j l ⟨φ, hφ⟩).2
  change rowReading ℂ η j l φ ∈ readingSubmodule ℂ η j l at hw
  set w := rowReading ℂ η j l φ
  have hw0 := le_rowLen_of_reading_ne_zero hw
  have hu (i) (hi : d < η.rowLen (i + l) + j) : w i = u :=
    reading_eq_of_deformedPower_mem hI hη hjd hw hrow (sup_le_sup_right hJI _ hX) hi
  have hX₁ : X 0 ^ d ∈ J ⊔ Ideal.span {arcParameter ^ 1} := by
    have h₁ : X 0 ^ d = deformedPower d j l u +
      arcParameter ^ 1 * (scalar u * arcMonomial (l, d - j)) := by rw [deformedPower]; ring
    rw [h₁]
    exact add_mem (sup_two_le_sup_one hX)
      (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
  obtain ⟨hstd, hlift⟩ := hJ.residual hI hJI (Nat.zero_lt_of_lt hl) (by omega) hX₁
    (sup_two_le_sup_one hY) (fun c hc ↦ outside_mem hw0 hrow hc) (mem_complement_iff hμ hμ')
  set v := complementReading μ n j l u w
  have hrow' (i) : deformedRow μ j l v i ∈ J.colon I ⊔ Ideal.span {arcParameter ^ 2} := by
    refine hlift 2 _ fun q hq ↦ ?_
    set K := J ⊔ Ideal.span {arcParameter ^ 2}
    have ht : arcParameter ^ 2 ∈ K := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    suffices hK : Ideal.span (Set.range (deformedRow η j l w)) ⊔
        Ideal.span {arcParameter ^ 2} ≤ K.colon {deformedRow μ j l v i} by
      have h₁ := Submodule.mem_colon_singleton.mp (hK (le_span_deformedRow hI hw0 hrow hq))
      rwa [smul_eq_mul, mul_comm] at h₁
    refine sup_le (Ideal.span_le.mpr ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
      exact deformedRow_mul_mem hη hjd hμ hw hu ht hY hX i k
    · exact Submodule.mem_colon_singleton.mpr (K.mul_mem_right _ ht)
  let ψ := (lowerSectorEquivReadings ℂ μ j l).symm ⟨v, complementReading_mem hη hμ hμ' hw hu⟩
  have hψ : rowReading ℂ μ j l ψ.1 = v :=
    congrArg Subtype.val ((lowerSectorEquivReadings ℂ μ j l).apply_symm_apply _)
  refine ⟨hstd, ψ.1, ψ.2, first_of_deformedRow ψ.2 fun i ↦ hψ ▸ hrow' i, fun i hi hij ↦ ?_⟩
  have h₁ : v (n - l - 1 - i) = u - w i := complementReading_eq hη hμ hu hi (by omega)
  rw [hψ, h₁, add_sub_cancel]

variable {T : DiagramTriple} {φ : DiagramTangentFamily ℂ T.diagram}

/-- An arc in the union graph with a tangent vector `φ` of degree `(-j, l)` gives an arc for the
complementary triple with a tangent vector `ψ` of the same degree. The readings of `φ` and `ψ` at
opposite rows have the sum `u`, for the rows `i` with `η_i - η_{i+l} < j` of each diagram `η`. -/
theorem IsUnionArc.exists_residual {I : Role → Ideal ArcPlane} (h : IsUnionArc T φ I)
    {d a b l j : ℕ} (ha : T.left.colLen 0 ≤ a) (hb : T.right.colLen 0 ≤ b)
    (hab : T.output.colLen 0 ≤ a + b) (hd : ∀ r, (T.diagram r).rowLen 0 ≤ d)
    (hla : l < a) (hlb : l < b) (hj : 1 ≤ j) (hjd : j ≤ d)
    (hφ : φ ∈ tangentFamilySector ℂ T.diagram (-(j : ℤ)) l) (u : ℂ)
    (hu : d - T.output.rowLen l < j → u = rowReading ℂ T.output j l (φ .output) 0) :
    ∃ (ψ : DiagramTangentFamily ℂ (complementTriple d a b T).diagram)
      (J : Role → Ideal ArcPlane), IsUnionArc (complementTriple d a b T) ψ J ∧
      ψ ∈ tangentFamilySector ℂ (complementTriple d a b T).diagram (-(j : ℤ)) l ∧
      (d - (complementTriple d a b T).output.rowLen l < j →
        u = rowReading ℂ (complementTriple d a b T).output j l (ψ .output) 0) ∧
      ∀ r i, i + l < rectangleHeight a b r →
        (T.diagram r).rowLen i - (T.diagram r).rowLen (i + l) < j →
        rowReading ℂ (T.diagram r) j l (φ r) i +
          rowReading ℂ ((complementTriple d a b T).diagram r) j l (ψ r)
            (rectangleHeight a b r - l - 1 - i) = u := by
  have hn : ∀ r, (T.diagram r).colLen 0 ≤ rectangleHeight a b r := by
    rintro (_ | _ | _) <;> assumption
  have hl : ∀ r, l < rectangleHeight a b r := by
    rintro (_ | _ | _) <;> dsimp only [rectangleHeight] <;> omega
  have hstd (r) : HasMonomialBasis (I r) (T.diagram r).cells := ⟨h.independent r, h.span r⟩
  have hsec (r) : φ r ∈ lowerSector ℂ (T.diagram r) j l := by
    rw [lowerSector_eq_homogeneousSector]
    exact (mem_tangentFamilySector ℂ _ _ _ φ).mp hφ r
  have hrow (r) := deformedRow_mem (hsec r) (h.first r)
  have hF : deformedPower d j l u ∈ I .output ⊔ Ideal.span {arcParameter ^ 2} :=
    deformedPower_mem (hd .output) (readLowerHom ℂ _ j l ⟨φ .output, hsec .output⟩).2
      (hrow .output) fun hl ↦ (hu (by dsimp only [DiagramTriple.diagram] at hl; omega)).symm
  have hY (r) : X 1 ^ rectangleHeight a b r ∈ I r ⊔ Ideal.span {arcParameter ^ 2} := by
    have h₀ : (T.diagram r).rowLen (rectangleHeight a b r) = 0 := by
      by_contra h₀
      exact ((rowLen_pos_iff_lt_height _ _).mp (Nat.pos_of_ne_zero h₀)).not_ge (hn r)
    have h₁ := hrow r (rectangleHeight a b r)
    rwa [deformedRow, h₀, rowReading_of_not_eligible _ _ _ _ _ fun he ↦ by have := he.1; omega,
      map_zero, zero_mul, mul_zero, sub_zero, arcMonomial, pow_zero, one_mul] at h₁
  obtain ⟨q, hq⟩ := mem_sup_arcParameter.mp hF
  obtain ⟨J, hJ, hcop, hmul, hle⟩ := exists_rectangleIdeals (m := rectangleHeight a b) (d := d)
    hstd h.coprime h.mul_le h.le_inf rfl hq
    ⟨scalar u * arcMonomial (l, d - j) + (PowerSeries.X : O) • q, by
      rw [deformedPower, X_pow_smul_eq, X_smul_eq, X_smul_eq]; ring⟩ fun r _ ↦ hY r
  have hμ (r) (i) (hi : i < rectangleHeight a b r) := rowLen_complementTriple (d := d) T r hi
  have hμ' (r) (i) (hi : rectangleHeight a b r ≤ i) :=
    rowLen_complementTriple_eq_zero (d := d) T r hi
  choose hres ψ hψ hfirst hread using fun r ↦ exists_residual_diagram (hstd r) (hJ r).1
    (hJ r).2.1 (hsec r) (h.first r) (hd r) hj hjd (hl r) (hμ r) (hμ' r)
    (mem_sup_arcParameter.mpr ⟨q, (hJ r).2.2.1⟩) (hJ r).2.2.2
  refine ⟨ψ, fun r ↦ (J r).colon (I r), ⟨?_, fun r ↦ (hres r).independent,
    fun r ↦ (hres r).span, hfirst, hcop, hmul, hle⟩, ?_, fun hl' ↦ ?_, hread⟩
  · have hc (r) := card_complement_add (hμ r) (hμ' r) (hn r) (hd r)
    have h₁ := hc .left
    have h₂ := hc .right
    have h₃ := hc .output
    have h₄ := h.card
    dsimp only [DiagramTriple.diagram, rectangleHeight] at h₁ h₂ h₃
    rw [add_mul] at h₃
    omega
  · refine (mem_tangentFamilySector ℂ _ _ _ _).mpr fun r ↦ ?_
    rw [← lowerSector_eq_homogeneousSector]
    exact hψ r
  · have hl₀ := hl .output
    set i := rectangleHeight a b .output - 1 - l with hi
    have h₁ : (complementTriple d a b T).output.rowLen l = d - T.output.rowLen i :=
      hμ .output l hl₀
    have h₂ : T.output.rowLen i ≤ d := (T.output.rowLen_anti 0 i (Nat.zero_le _)).trans (hd .output)
    have h₃ := hread .output i (by omega) (by
      change T.output.rowLen i - _ < j
      omega)
    rw [show rectangleHeight a b .output - l - 1 - i = 0 by omega,
      rowReading_of_not_eligible _ _ _ _ _ fun he ↦ by
        have : j ≤ T.output.rowLen i := he.1
        omega, zero_add] at h₃
    exact h₃.symm

end Main

end QtSelection.ContentRule
