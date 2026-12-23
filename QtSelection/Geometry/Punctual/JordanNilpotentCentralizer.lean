import QtSelection.Geometry.Punctual.JordanCoordinateSplit
import QtSelection.Geometry.Punctual.NilpotentConeProduct

/-!
# The nilpotent part of a Jordan centralizer

The nilpotent equations involve only the equal-length multiplicity blocks.
All other centralizer and framing coordinates remain free.
-/

namespace QtSelection.Geometry.Punctual

open MvPolynomial

noncomputable section

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

/-- The multiplicity index of a size occurring in the Jordan form. -/
abbrev JordanMultiplicityAtSize (s : ι → ℕ) (k : JordanSize s) := JordanMultiplicity s k.val

/-- The finite-dimensional affine algebra of a commuting nilpotent matrix
with additional coordinates for a frame vector. -/
abbrev JordanFramedNilpotentRing (K : Type*) [Field K] (s : ι → ℕ) (τ : Type*) :=
  BlockNilpotentRing (blockOffDiagonalCoordinate
    (β := JordanMultiplicityAtSize s) K (JordanUngroupedCoordinate s ⊕ τ))

instance jordanFramedNilpotentRing_finiteType (K : Type*) [Field K] (s : ι → ℕ) :
    Algebra.FiniteType K (JordanFramedNilpotentRing K s τ) := by
  let β := JordanMultiplicityAtSize s
  let R := BlockOffDiagonalRing K (JordanUngroupedCoordinate s ⊕ τ) β
  let P := MvPolynomial (Σ k, β k) R
  let I : Ideal P := blockNilpotentIdeal (blockOffDiagonalCoordinate (β := β) K
    (JordanUngroupedCoordinate s ⊕ τ))
  let hP : Algebra.FiniteType K P := inferInstanceAs (Algebra.FiniteType K (MvPolynomial (Σ k, β k) R))
  exact Algebra.FiniteType.quotient K I

/-- The nilpotent centralizer with a frame has dimension at most the
centralizer dimension plus the number of frame coordinates minus the
number of Jordan blocks. -/
theorem ringKrullDim_jordanFramedNilpotent_le (K : Type*) [Field K] (s : ι → ℕ)
    (hs : ∀ i, 0 < s i) :
    ringKrullDim (JordanFramedNilpotentRing K s τ) ≤
      (Fintype.card (JordanCoordinate s) + Fintype.card τ - Fintype.card ι : ℕ) := by
  have h := ringKrullDim_blockNilpotent_with_free_le
    (β := JordanMultiplicityAtSize s) K (JordanUngroupedCoordinate s ⊕ τ)
  rw [Fintype.card_sum] at h
  have hBudget := jordanNilpotence_budget s hs
  suffices heq : Fintype.card (JordanUngroupedCoordinate s) + Fintype.card τ +
      (∑ k : JordanSize s, (Fintype.card (JordanMultiplicity s k.val) *
        Fintype.card (JordanMultiplicity s k.val) - Fintype.card (JordanMultiplicity s k.val))) =
      Fintype.card (JordanCoordinate s) + Fintype.card τ - Fintype.card ι by
    rwa [heq] at h
  omega

section Points

variable {K A : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
variable {s : ι → ℕ}

local notation "Types" => (JordanMultiplicityAtSize s)
local notation "FreeVars" => (JordanUngroupedCoordinate s ⊕ τ)
local notation "OffRing" => BlockOffDiagonalRing K FreeVars Types
local notation "AllRing" => MvPolynomial (Σ k : JordanSize s, Types k) OffRing

/-- The independent data before imposing the diagonal nilpotence equations. -/
def jordanFramedCoefficientValues (Y : jordanCentralizer A s) (v : τ → A) :
    FreeVars ⊕ (Σ k : JordanSize s, OffDiagonal (Types k)) → A
  | .inl (.inl c) => jordanCentralizerCoordinateEquiv A s Y c.val
  | .inl (.inr i) => v i
  | .inr ⟨k, a⟩ => jordanTopBlock Y.val k.val a.val.1 a.val.2

private def jordanFramedDiagValues (Y : jordanCentralizer A s) :
    (Σ k : JordanSize s, Types k) → A :=
  fun q ↦ jordanTopBlock Y.val q.1.val q.2 q.2

private def jordanFramedEval (Y : jordanCentralizer A s) (v : τ → A) : AllRing →+* A :=
  eval₂Hom (aeval (jordanFramedCoefficientValues Y v)).toRingHom (jordanFramedDiagValues Y)

omit [Fintype τ] [IsDomain A] in
private theorem jordanFramedEval_block (Y : jordanCentralizer A s) (v : τ → A) (k : JordanSize s) :
    (blockDiagonalVariables (blockOffDiagonalCoordinate (β := Types) K FreeVars) k).map
      (jordanFramedEval Y v) = jordanTopBlock Y.val k.val := by
  ext i j : 1
  by_cases h : i = j
  · subst j
    simp [jordanFramedEval, matrixWithDiagonalVariables, jordanFramedDiagValues]
  · simp [jordanFramedEval, matrixWithDiagonalVariables, jordanFramedCoefficientValues, h]

/-- Every commuting nilpotent matrix and frame vector over a domain yields
a point of the corresponding affine algebra. -/
def jordanFramedNilpotentPoint (Y : jordanCentralizer A s) (hY : IsNilpotent Y.val) (v : τ → A) :
    JordanFramedNilpotentRing K s τ →+* A :=
  Ideal.Quotient.lift (blockNilpotentIdeal (blockOffDiagonalCoordinate (β := Types) K FreeVars))
    (jordanFramedEval Y v) (by
      apply (blockNilpotentIdeal_le_ker_iff _ _ _).mpr
      intro k
      change IsNilpotent ((blockDiagonalVariables _ k).map (jordanFramedEval Y v))
      rw [jordanFramedEval_block]
      exact (isNilpotent_iff_jordanTopBlocks Y.val (mem_jordanCentralizer_iff.mp Y.property)).mp hY k.val)

omit [Fintype τ] in
@[simp]
theorem jordanFramedNilpotentPoint_eval (Y : jordanCentralizer A s) (hY : IsNilpotent Y.val)
    (v : τ → A) (p : AllRing) :
    jordanFramedNilpotentPoint (K := K) Y hY v (Ideal.Quotient.mk _ p) =
      eval₂Hom (aeval (jordanFramedCoefficientValues Y v)).toRingHom (jordanFramedDiagValues Y) p := rfl

omit [Fintype τ] in
/-- Each allowed first-column coordinate is the evaluation of a coordinate
in the affine algebra of the nilpotent centralizer. -/
theorem jordanCentralizerCoordinate_mem_range_framedPoint (hs : ∀ i, 0 < s i)
    (Y : jordanCentralizer A s) (hY : IsNilpotent Y.val) (v : τ → A) (c : JordanCoordinate s) :
    jordanCentralizerCoordinateEquiv A s Y c ∈
      Set.range (jordanFramedNilpotentPoint (K := K) Y hY v) := by
  let q : AllRing →+* JordanFramedNilpotentRing K s τ := Ideal.Quotient.mk _
  obtain ⟨z, rfl⟩ := (jordanCoordinateSumEquiv s hs).surjective c
  rcases z with o | ⟨k, i, j⟩
  · refine ⟨q (C (X (Sum.inl (Sum.inl o)))), ?_⟩
    simp [q, jordanFramedCoefficientValues, jordanCoordinateSumEquiv]
  · refine ⟨q (blockDiagonalVariables (blockOffDiagonalCoordinate K FreeVars) k i j), ?_⟩
    have h := congrArg (fun M : Matrix (Types k) (Types k) A ↦ M i j)
      (jordanFramedEval_block (K := K) Y v k)
    change jordanFramedEval Y v (blockDiagonalVariables (blockOffDiagonalCoordinate K FreeVars) k i j) =
      jordanTopBlock Y.val k.val i j at h
    rw [jordanTopBlock_eq_coordinate Y k.val (jordanSize_pos hs k) i j] at h
    exact h

omit [Fintype τ] in
/-- Every entry of the original commuting nilpotent matrix is a value of
the point of the nilpotent centralizer. -/
theorem jordanCentralizerEntry_mem_range_framedPoint (hs : ∀ i, 0 < s i)
    (Y : jordanCentralizer A s) (hY : IsNilpotent Y.val) (v : τ → A) (a b : JordanCell s) :
    Y.val a b ∈ Set.range (jordanFramedNilpotentPoint (K := K) Y hY v) := by
  have hY' : jordanMatrixOfCoordinates (jordanCentralizerCoordinateEquiv A s Y) = Y.val :=
    congrArg Subtype.val ((jordanCentralizerCoordinateEquiv A s).symm_apply_apply Y)
  rw [← hY']
  by_cases h : b.2.val ≤ a.2.val ∧ s a.1 + b.2.val ≤ s b.1 + a.2.val
  · let c : JordanCoordinate s := ⟨a.1, b.1, ⟨⟨a.2.val - b.2.val, by omega⟩, by
      change s a.1 ≤ s b.1 + (a.2.val - b.2.val)
      omega⟩⟩
    rw [show jordanMatrixOfCoordinates (jordanCentralizerCoordinateEquiv A s Y) a b =
      jordanCentralizerCoordinateEquiv A s Y c from dite_eq_left h]
    exact jordanCentralizerCoordinate_mem_range_framedPoint hs Y hY v c
  · rw [show jordanMatrixOfCoordinates (jordanCentralizerCoordinateEquiv A s Y) a b = 0
      from dite_eq_right h]
    exact ⟨0, map_zero _⟩

omit [Fintype τ] in
/-- Every entry of the frame vector is a value of the vector coordinate. -/
theorem jordanFrameVector_mem_range_framedPoint
    (Y : jordanCentralizer A s) (hY : IsNilpotent Y.val) (v : τ → A) (i : τ) :
    v i ∈ Set.range (jordanFramedNilpotentPoint (K := K) Y hY v) := by
  let q : AllRing →+* JordanFramedNilpotentRing K s τ := Ideal.Quotient.mk _
  refine ⟨q (C (X (Sum.inl (Sum.inr i)))), ?_⟩
  simp [q, jordanFramedCoefficientValues]

/-- Evaluation as an algebra homomorphism over the coefficient field. -/
def jordanFramedNilpotentAlgPoint (Y : jordanCentralizer A s) (hY : IsNilpotent Y.val) (v : τ → A) :
    JordanFramedNilpotentRing K s τ →ₐ[K] A where
  toRingHom := jordanFramedNilpotentPoint Y hY v
  commutes' k := by
    change jordanFramedNilpotentPoint Y hY v (Ideal.Quotient.mk _ (C (C k))) = algebraMap K A k
    simp

end Points

end

end QtSelection.Geometry.Punctual
