import QtSelection.Geometry.MonomialTangent.Basis
import QtSelection.Geometry.MonomialTangent.Syzygies

/-!
# A presentation of the diagram ideal by rows

Include one zero-length row below the diagram. Its generator is a pure
power of the vertical variable. These row generators generate the ideal,
and their adjacent relations determine maps from it to its quotient.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialTangent

open MvPolynomial

variable (k : Type*) [CommRing k] (μ : YoungDiagram)

local notation "A" => MvPolynomial (Fin 2) k
local notation "I" => diagramIdeal k μ
local notation "Q" => A ⧸ I
local notation "x" => (X (0 : Fin 2) : A)
local notation "y" => (X (1 : Fin 2) : A)

/-- The row indices used to generate an ideal, including the first zero-length row. -/
abbrev GeneratorRow (μ : YoungDiagram) := Fin (μ.colLen 0 + 1)

/-- The lengths of the generator rows. -/
def diagramRowLengths (μ : YoungDiagram) : GeneratorRow μ → ℕ :=
  fun i => μ.rowLen i

theorem diagramRowLengths_antitone : Antitone (diagramRowLengths μ) :=
  fun i j hij => μ.rowLen_anti i j hij

theorem rowPolynomial_eq_monomial {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    rowPolynomial k a i = monomial (cellExponent (i, a i)) (1 : k) := by
  rw [rowPolynomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  rfl

theorem rowPolynomial_mem (i : GeneratorRow μ) :
    rowPolynomial k (diagramRowLengths μ) i ∈ I := by
  rw [rowPolynomial_eq_monomial]
  apply monomial_mem_planeMonomialIdeal
  simpa only [Set.mem_ofPred_eq, cellExponent_one, cellExponent_zero, diagramRowLengths] using
    (show (↑i, μ.rowLen i) ∉ μ from
      fun h => (Nat.lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp h))

/-- The generator of the specified row as an element of the ideal. -/
def rowGenerator (i : GeneratorRow μ) : I :=
  ⟨rowPolynomial k (diagramRowLengths μ) i, rowPolynomial_mem k μ i⟩

theorem exists_rowExponent_le (e : Exponent) (he : (e 1, e 0) ∉ μ) :
    ∃ r : GeneratorRow μ, cellExponent (r, diagramRowLengths μ r) ≤ e := by
  let r : GeneratorRow μ :=
    ⟨min (e 1) (μ.colLen 0), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hrow : μ.rowLen r ≤ e 0 := by
    by_cases h : e 1 ≤ μ.colLen 0
    · change μ.rowLen (min (e 1) (μ.colLen 0)) ≤ e 0
      rw [min_eq_left h]
      exact Nat.le_of_not_gt fun hlt => he (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
    · change μ.rowLen (min (e 1) (μ.colLen 0)) ≤ e 0
      rw [min_eq_right (by omega), rowLen_eq_zero_of_height μ le_rfl]
      exact Nat.zero_le _
  have hv : (r : ℕ) ≤ e 1 := Nat.min_le_left _ _
  refine ⟨r, ?_⟩
  intro i
  fin_cases i
  · change cellExponent (r, diagramRowLengths μ r) (0 : Fin 2) ≤ e 0
    simpa only [cellExponent_zero, diagramRowLengths] using hrow
  · change cellExponent (r, diagramRowLengths μ r) (1 : Fin 2) ≤ e 1
    simpa only [cellExponent_one] using hv

theorem diagramIdeal_eq_span_rows [IsDomain k] :
    (I : Submodule A A) = Submodule.span A (Set.range (rowPolynomial k (diagramRowLengths μ))) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨e, he, rfl⟩
    change (e 1, e 0) ∉ μ at he
    obtain ⟨r, hle⟩ := exists_rowExponent_le μ e he
    obtain ⟨c, hc⟩ := (MvPolynomial.monomial_one_dvd_monomial_one (R := k)).mpr hle
    change monomial e 1 ∈ Submodule.span A (Set.range (rowPolynomial k (diagramRowLengths μ)))
    rw [hc, ← rowPolynomial_eq_monomial]
    exact (Ideal.span (Set.range (rowPolynomial k (diagramRowLengths μ)))).mul_mem_right c
      (Submodule.subset_span (Set.mem_range_self r))
  · apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    exact rowPolynomial_mem k μ r

/-- The linear combination of the row generators, with codomain the diagram ideal. -/
def idealRowCombination : (GeneratorRow μ → A) →ₗ[A] I :=
  Fintype.linearCombination A (rowGenerator k μ)

@[simp] theorem coe_idealRowCombination (f : GeneratorRow μ → A) :
    (idealRowCombination k μ f : A) = rowCombination k (diagramRowLengths μ) f := by
  simp only [idealRowCombination, Fintype.linearCombination_apply, rowCombination_apply,
    AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, rowGenerator, smul_eq_mul]

theorem idealRowCombination_surjective [IsDomain k] :
    Function.Surjective (idealRowCombination k μ) := by
  intro p
  have hspan : (p : A) ∈ LinearMap.range (rowCombination k (diagramRowLengths μ)) := by
    rw [rowCombination, Fintype.range_linearCombination, ← diagramIdeal_eq_span_rows k μ]
    exact p.prop
  obtain ⟨f, hf⟩ := hspan
  exact ⟨f, Subtype.ext ((coe_idealRowCombination k μ f).trans hf)⟩

theorem ker_idealRowCombination [IsDomain k] :
    LinearMap.ker (idealRowCombination k μ) =
      Submodule.span A (Set.range (adjacentVector k (diagramRowLengths μ))) := by
  rw [← rowCombination_ker_eq_span_adjacent k _ (diagramRowLengths_antitone μ)]
  ext f
  simp only [LinearMap.mem_ker, ← coe_idealRowCombination]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- Row values compatible with the adjacent relations. -/
def CompatibleRows (values : GeneratorRow μ → Q) : Prop :=
  ∀ i : Fin (μ.colLen 0),
    y • values i.castSucc =
      x ^ (μ.rowLen i.castSucc - μ.rowLen i.succ) • values i.succ

theorem rowValues_compatible (φ : I →ₗ[A] Q) :
    CompatibleRows k μ (fun i => φ (rowGenerator k μ i)) := by
  intro i
  simp only [← map_smul]
  congr 1
  apply Subtype.ext
  exact adjacent_relation k (diagramRowLengths_antitone μ) i

private theorem ker_le_values [IsDomain k] (values : GeneratorRow μ → Q)
    (h : CompatibleRows k μ values) :
    LinearMap.ker (idealRowCombination k μ) ≤
      LinearMap.ker (Fintype.linearCombination A values) := by
  rw [ker_idealRowCombination]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change Fintype.linearCombination A values (adjacentVector k (diagramRowLengths μ) i) = 0
  rw [adjacentVector, map_sub, Fintype.linearCombination_apply_single,
    Fintype.linearCombination_apply_single, h i]
  simp [diagramRowLengths]

/-- Extend compatible generator values to a linear map from the ideal. -/
noncomputable def extendRows [IsDomain k] (values : GeneratorRow μ → Q)
    (h : CompatibleRows k μ values) : I →ₗ[A] Q :=
  (idealRowCombination k μ).liftOfSurjective (idealRowCombination_surjective k μ)
    ⟨Fintype.linearCombination A values, ker_le_values k μ values h⟩

@[simp] theorem extendRows_rowGenerator [IsDomain k] (values : GeneratorRow μ → Q)
    (h : CompatibleRows k μ values) (i : GeneratorRow μ) :
    extendRows k μ values h (rowGenerator k μ i) = values i := by
  have hi : idealRowCombination k μ (Pi.single i 1) = rowGenerator k μ i := by
    simp [idealRowCombination]
  rw [← hi, extendRows, LinearMap.equivOfSurjective_apply,
    Fintype.linearCombination_apply_single, one_smul]

/-- Maps from the ideal are determined by their row generator values. -/
theorem hom_ext_rows [IsDomain k] {φ ψ : I →ₗ[A] Q}
    (h : ∀ i, φ (rowGenerator k μ i) = ψ (rowGenerator k μ i)) : φ = ψ := by
  ext p
  obtain ⟨f, rfl⟩ := idealRowCombination_surjective k μ p
  simp only [idealRowCombination, Fintype.linearCombination_apply, map_sum, map_smul, h]

end QtSelection.Geometry.MonomialTangent
