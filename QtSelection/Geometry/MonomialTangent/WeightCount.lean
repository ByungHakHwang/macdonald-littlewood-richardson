import QtSelection.Geometry.MonomialTangent.DegreeProjection
import QtSelection.Geometry.MonomialTangent.Transpose
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Counting the weights of a monomial tangent space

Each standard cell supplies one lower and one upper weight. Summing the dimensions
of the homogeneous sectors gives twice the number of cells.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialTangent

open MvPolynomial

variable (K : Type*) [Field K] (μ : YoungDiagram)

local notation "A" => MvPolynomial (Fin 2) K
local notation "I" => diagramIdeal K μ
local notation "Q" => A ⧸ I
local notation "H" => I →ₗ[A] Q

/-- The lower bidegree of a hook of arm `a` and leg `l`. -/
def lowerWeight (a l : ℕ) : ℤ × ℤ := (-((a + 1 : ℕ) : ℤ), (l : ℤ))

/-- The upper bidegree of a hook of arm `a` and leg `l`. -/
def upperWeight (a l : ℕ) : ℤ × ℤ := ((a : ℤ), -((l + 1 : ℕ) : ℤ))

/-- Lower bidegree of a cell. -/
def cellLowerWeight (c : ℕ × ℕ) : ℤ × ℤ :=
  lowerWeight (arm μ c) (leg μ c)

/-- Upper bidegree of a cell. -/
def cellUpperWeight (c : ℕ × ℕ) : ℤ × ℤ :=
  upperWeight (arm μ c) (leg μ c)

private theorem lower_weight_fiber (a l : ℕ) :
    (μ.cells.filter (fun c => cellLowerWeight μ c = lowerWeight a l)).card =
      hookMultiplicity μ a l := by
  congr 1
  ext c
  simp [cellLowerWeight, lowerWeight, hook, Prod.mk.injEq]

private theorem upper_weight_fiber (a l : ℕ) :
    (μ.cells.filter (fun c => cellUpperWeight μ c = upperWeight a l)).card =
      hookMultiplicity μ a l := by
  congr 1
  ext c
  simp [cellUpperWeight, upperWeight, hook, Prod.mk.injEq]

private theorem lower_fiber_zero_of_nonneg_left {d : ℤ × ℤ} (h : 0 ≤ d.1) :
    (μ.cells.filter (fun c => cellLowerWeight μ c = d)).card = 0 := by
  rw [Finset.card_filter_eq_zero_iff]
  intro c _ hc
  have hp : -((arm μ c + 1 : ℕ) : ℤ) = d.1 := congrArg Prod.fst hc
  omega

private theorem lower_fiber_zero_of_neg_right {d : ℤ × ℤ} (h : d.2 < 0) :
    (μ.cells.filter (fun c => cellLowerWeight μ c = d)).card = 0 := by
  rw [Finset.card_filter_eq_zero_iff]
  intro c _ hc
  have hp : (leg μ c : ℤ) = d.2 := congrArg Prod.snd hc
  omega

private theorem upper_fiber_zero_of_neg_left {d : ℤ × ℤ} (h : d.1 < 0) :
    (μ.cells.filter (fun c => cellUpperWeight μ c = d)).card = 0 := by
  rw [Finset.card_filter_eq_zero_iff]
  intro c _ hc
  have hp : (arm μ c : ℤ) = d.1 := congrArg Prod.fst hc
  omega

private theorem upper_fiber_zero_of_nonneg_right {d : ℤ × ℤ} (h : 0 ≤ d.2) :
    (μ.cells.filter (fun c => cellUpperWeight μ c = d)).card = 0 := by
  rw [Finset.card_filter_eq_zero_iff]
  intro c _ hc
  have hp : -((leg μ c + 1 : ℕ) : ℤ) = d.2 := congrArg Prod.snd hc
  omega

/-- The dimension at a bidegree counts all cells of the matching lower or upper weight. -/
theorem finrank_homogeneousSector_weight_card (d : ℤ × ℤ) :
    Module.finrank K (homogeneousSector K μ d.1 d.2) =
      (μ.cells.filter (fun c => cellLowerWeight μ c = d)).card +
      (μ.cells.filter (fun c => cellUpperWeight μ c = d)).card := by
  by_cases hu : d.1 < 0 <;> by_cases hv : d.2 < 0
  · rw [homogeneousSector_eq_bot_of_neg K μ hu hv, finrank_bot,
      lower_fiber_zero_of_neg_right μ hv, upper_fiber_zero_of_neg_left μ hu]
  · let a := (-d.1).toNat - 1
    let l := d.2.toNat
    have h : d = lowerWeight a l := by
      apply Prod.ext
      · change d.1 = -((a + 1 : ℕ) : ℤ)
        dsimp [a]
        omega
      · change d.2 = (l : ℤ)
        dsimp [l]
        omega
    rw [h, lower_weight_fiber,
      upper_fiber_zero_of_neg_left μ (d := lowerWeight a l) (by
        change -((a + 1 : ℕ) : ℤ) < 0
        omega), add_zero]
    exact (finrank_homogeneousSector_lower K μ (a + 1) l (Nat.zero_lt_succ a)).trans
      (by rw [Nat.add_sub_cancel])
  · let a := d.1.toNat
    let l := (-d.2).toNat - 1
    have h : d = upperWeight a l := by
      apply Prod.ext
      · change d.1 = (a : ℤ)
        dsimp [a]
        omega
      · change d.2 = -((l + 1 : ℕ) : ℤ)
        dsimp [l]
        omega
    rw [h, lower_fiber_zero_of_nonneg_left μ (d := upperWeight a l) (Int.natCast_nonneg a),
      upper_weight_fiber, zero_add]
    exact finrank_homogeneousSector_upper K μ a l
  · rw [homogeneousSector_eq_bot_of_nonneg K μ (le_of_not_gt hu) (le_of_not_gt hv), finrank_bot,
      lower_fiber_zero_of_nonneg_left μ (le_of_not_gt hu),
      upper_fiber_zero_of_nonneg_right μ (le_of_not_gt hv)]

/-- Degrees outside the finite collection of possible row coordinates have zero sector. -/
theorem homogeneousSector_eq_bot_of_notMem_coordinateDegrees (d : ℤ × ℤ)
    (hd : d ∉ coordinateDegrees μ) : homogeneousSector K μ d.1 d.2 = ⊥ := by
  apply le_antisymm _ bot_le
  intro φ hφ
  rw [Submodule.mem_bot]
  apply hom_ext_rows K μ
  intro i
  apply (quotientCoefficients K μ).injective
  funext c
  simp only [LinearMap.zero_apply, map_zero, Pi.zero_apply]
  apply (mem_homogeneousSector K μ d.1 d.2 φ).mp hφ i c
  intro h
  have hc : rowCellDegree μ i c ∈ coordinateDegrees μ := (rowCellDegreeIndex μ i c).property
  rw [(degreeTarget_iff_rowCellDegree μ d.1 d.2 i c).mp h] at hc
  exact hd hc

theorem cellLowerWeight_mem_coordinateDegrees {c : ℕ × ℕ} (hc : c ∈ μ.cells) :
    cellLowerWeight μ c ∈ coordinateDegrees μ := by
  by_contra h
  have hrank := finrank_homogeneousSector_weight_card ℚ μ (cellLowerWeight μ c)
  rw [homogeneousSector_eq_bot_of_notMem_coordinateDegrees ℚ μ _ h, finrank_bot] at hrank
  have hp : 0 < (μ.cells.filter (fun b => cellLowerWeight μ b = cellLowerWeight μ c)).card :=
    Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
  omega

theorem cellUpperWeight_mem_coordinateDegrees {c : ℕ × ℕ} (hc : c ∈ μ.cells) :
    cellUpperWeight μ c ∈ coordinateDegrees μ := by
  by_contra h
  have hrank := finrank_homogeneousSector_weight_card ℚ μ (cellUpperWeight μ c)
  rw [homogeneousSector_eq_bot_of_notMem_coordinateDegrees ℚ μ _ h, finrank_bot] at hrank
  have hp : 0 < (μ.cells.filter (fun b => cellUpperWeight μ b = cellUpperWeight μ c)).card :=
    Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
  omega

/-- The tangent Hom space is finite-dimensional because its row values determine it. -/
theorem finiteDimensional_monomialTangent : FiniteDimensional K H := by
  let _ : FiniteDimensional K Q := Module.Finite.of_basis (standardMonomialBasis K μ)
  let f : H →ₗ[K] (GeneratorRow μ → Q) :=
    LinearMap.pi fun i =>
      (LinearMap.applyₗ (R := A) (M₂ := Q) (rowGenerator K μ i)).restrictScalars K
  apply FiniteDimensional.of_injective f
  intro φ ψ h
  apply hom_ext_rows K μ
  intro i
  exact congrFun h i

/-- The monomial tangent space has twice the dimension of the diagram quotient. -/
theorem finrank_monomialTangent : Module.finrank K H = 2 * μ.cells.card := by
  let _ : FiniteDimensional K H := finiteDimensional_monomialTangent K μ
  let _ (d : coordinateDegrees μ) : Module.Free K (homogeneousSector K μ d.val.1 d.val.2) :=
    Module.Free.of_divisionRing K ↥(homogeneousSector K μ d.val.1 d.val.2)
  let _ (d : coordinateDegrees μ) : Module.Finite K (homogeneousSector K μ d.val.1 d.val.2) :=
    inferInstance
  have hl := Finset.card_eq_sum_card_fiberwise
    (f := cellLowerWeight μ) (t := coordinateDegrees μ)
    (fun _ hc => cellLowerWeight_mem_coordinateDegrees μ hc)
  have hu := Finset.card_eq_sum_card_fiberwise
    (f := cellUpperWeight μ) (t := coordinateDegrees μ)
    (fun _ hc => cellUpperWeight_mem_coordinateDegrees μ hc)
  rw [← (degreeSumEquiv K μ).finrank_eq, Module.finrank_pi_fintype]
  simp only [finrank_homogeneousSector_weight_card, Finset.sum_add_distrib]
  rw [Finset.sum_coe_sort (coordinateDegrees μ) (fun d =>
      (μ.cells.filter (fun c => cellLowerWeight μ c = d)).card),
    Finset.sum_coe_sort (coordinateDegrees μ) (fun d =>
      (μ.cells.filter (fun c => cellUpperWeight μ c = d)).card), ← hl, ← hu]
  omega

/-- The possible nonzero bidegrees are exactly the lower and upper weights of the cells. -/
theorem homogeneousSector_ne_bot_iff_cell_weight (d : ℤ × ℤ) :
    homogeneousSector K μ d.1 d.2 ≠ ⊥ ↔
      ∃ c ∈ μ.cells, cellLowerWeight μ c = d ∨ cellUpperWeight μ c = d := by
  let _ : FiniteDimensional K H := finiteDimensional_monomialTangent K μ
  have hpos : 0 < Module.finrank K (homogeneousSector K μ d.1 d.2) ↔
      homogeneousSector K μ d.1 d.2 ≠ ⊥ := Submodule.one_le_finrank_iff
  rw [← hpos, finrank_homogeneousSector_weight_card]
  simp only [Nat.add_pos_iff_pos_or_pos, Finset.card_pos, Finset.Nonempty]
  constructor
  · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
    · exact ⟨c, (Finset.mem_filter.mp hc).1, Or.inl (Finset.mem_filter.mp hc).2⟩
    · exact ⟨c, (Finset.mem_filter.mp hc).1, Or.inr (Finset.mem_filter.mp hc).2⟩
  · rintro ⟨c, hc, h | h⟩
    · exact Or.inl ⟨c, Finset.mem_filter.mpr ⟨hc, h⟩⟩
    · exact Or.inr ⟨c, Finset.mem_filter.mpr ⟨hc, h⟩⟩

end QtSelection.Geometry.MonomialTangent
