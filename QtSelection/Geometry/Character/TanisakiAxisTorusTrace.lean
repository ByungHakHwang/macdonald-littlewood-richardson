import QtSelection.Geometry.Column.TanisakiGrading
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.MonomialFiberGrading
import Mathlib.Algebra.DirectSum.LinearMap

/-!
# Torus trace on the horizontal-zero monomial fibre

Coordinate rescaling descends to the quotient by the horizontal variables.
The resulting graded trace has only pure vertical degree contributions.
-/

noncomputable section

open scoped DirectSum

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas MvPolynomial

universe u

variable (K : Type u) [Field K] (μ : YoungDiagram)

local notation "F" => monomialIsospectralFiberRing K μ
local notation "Q" => monomialFiberHorizontalZero K μ
local notation "I" => monomialFiberHorizontalIdeal K μ
local notation "q" => Ideal.Quotient.mkₐ K I
local notation "piece" => monomialFiberHorizontalZeroPiece K μ
local notation "ρ" => monomialFiberHorizontalZeroLabelRepresentation K μ

private theorem monomialFiberHorizontalIdeal_mapsTo_scale (a b : Kˣ) :
    Set.MapsTo (monomialIsospectralFiberScale K μ a b) I I := by
  change I ≤ (I).comap (monomialIsospectralFiberScale K μ a b).toRingHom
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change monomialIsospectralFiberScale K μ a b (monomialIsospectralFiberCoordinate K μ (i, false)) ∈ I
  rw [monomialIsospectralFiberScale_coordinate]
  exact ((I).restrictScalars K).smul_mem _ (Ideal.subset_span ⟨i, rfl⟩)

/-- The torus action descends to the horizontal-zero scheme. -/
def monomialFiberHorizontalZeroScale (a b : Kˣ) : Q →ₐ[K] Q :=
  Ideal.Quotient.liftₐ I ((q).comp (monomialIsospectralFiberScale K μ a b))
    (fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
      (monomialFiberHorizontalIdeal_mapsTo_scale K μ a b hx))

@[simp]
theorem monomialFiberHorizontalZeroScale_mk (a b : Kˣ) (x : F) :
    monomialFiberHorizontalZeroScale K μ a b (Ideal.Quotient.mk I x) =
      Ideal.Quotient.mk I (monomialIsospectralFiberScale K μ a b x) :=
  rfl

@[simp]
theorem monomialFiberHorizontalZeroRelabel_mk_of_pos (hPos : 0 < μ.card)
    (σ : Equiv.Perm (OrderedLabel.{u} μ.card)) (x : F) :
    monomialFiberHorizontalZeroRelabel K μ σ (Ideal.Quotient.mk I x) =
      Ideal.Quotient.mk I (monomialIsospectralFiberLabelRepresentation K μ hPos σ x) :=
  rfl

/-- Evaluate ordered coordinates on the monomial fibre with horizontal coordinates killed. -/
abbrev monomialFiberHorizontalZeroOrderedEval : OrderedCoordinateRing K μ.card →ₐ[K] Q :=
  (q).comp (monomialIsospectralFiberEval K μ)

local notation "ev" => monomialFiberHorizontalZeroOrderedEval K μ

theorem monomialFiberHorizontalZeroOrderedEval_surjective : Function.Surjective ev :=
  (Ideal.Quotient.mkₐ_surjective K I).comp (monomialIsospectralFiberEval_surjective K μ)

theorem monomialFiberHorizontalZeroScale_orderedEval (a b : Kˣ)
    (p : OrderedCoordinateRing K μ.card) :
    monomialFiberHorizontalZeroScale K μ a b (ev p) =
      ev (orderedScale (a : K) (b : K) μ.card p) := by
  change monomialFiberHorizontalZeroScale K μ a b
    (Ideal.Quotient.mk I (monomialIsospectralFiberEval K μ p)) = _
  rw [monomialFiberHorizontalZeroScale_mk, monomialIsospectralFiberScale_eval]
  rfl

attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem monomialFiberHorizontalZeroOrderedEval_ker_isBihomogeneous [Infinite K] :
    (RingHom.ker (ev).toRingHom).IsHomogeneous
      (weightedHomogeneousSubmodule K (orderedVariableBidegree (n := μ.card))) := by
  apply orderedIdeal_isBihomogeneous_of_scaleStable
  intro a b p hp
  apply RingHom.mem_ker.mpr
  change ev (orderedScale (a : K) (b : K) μ.card p) = 0
  have hp0 : ev p = 0 := RingHom.mem_ker.mp hp
  rw [← monomialFiberHorizontalZeroScale_orderedEval, hp0, map_zero]

/-- The grading on the horizontal-zero quotient is induced by ordered coordinates. -/
@[instance_reducible]
def monomialFiberHorizontalZeroGradedAlgebra [Infinite K] : GradedAlgebra (R := K) (A := Q) piece := by
  have ker := monomialFiberHorizontalZeroOrderedEval_ker_isBihomogeneous K μ
  have sur := monomialFiberHorizontalZeroOrderedEval_surjective K μ
  have grade := @orderedQuotientGradedAlgebra K Q _ _ _ μ.card ev sur
  exact grade ker

theorem monomialFiberHorizontalZeroPiece_isInternal [Infinite K] : DirectSum.IsInternal piece := by
  let _ : DirectSum.Decomposition piece := (monomialFiberHorizontalZeroGradedAlgebra K μ).toDecomposition
  exact DirectSum.Decomposition.isInternal piece

theorem monomialFiberHorizontalZeroPiece_finite_support [Infinite K] (hPos : 0 < μ.card) :
    Set.Finite {m | piece m ≠ ⊥} := by
  let _ := monomialFiberHorizontalZero_finite K μ hPos
  exact Submodule.finite_ne_bot_of_iSupIndep
    (monomialFiberHorizontalZeroPiece_isInternal K μ).submodule_iSupIndep

private def verticalBidegree : ℕ ↪ ℕ × ℕ :=
  ⟨fun d ↦ (0, d), fun _ _ h ↦ congrArg Prod.snd h⟩

/-- The finite set of degrees having a nonzero pure vertical piece. -/
def monomialFiberHorizontalZeroVerticalSupport [Infinite K] (hPos : 0 < μ.card) : Finset ℕ :=
  ((monomialFiberHorizontalZeroPiece_finite_support K μ hPos).preimage_embedding verticalBidegree).toFinset

@[simp]
theorem mem_monomialFiberHorizontalZeroVerticalSupport [Infinite K] (hPos : 0 < μ.card) (d : ℕ) :
    d ∈ monomialFiberHorizontalZeroVerticalSupport K μ hPos ↔ piece (0, d) ≠ ⊥ :=
  Set.Finite.mem_toFinset _

private theorem map_verticalSupport [Infinite K] (hPos : 0 < μ.card) :
    (monomialFiberHorizontalZeroVerticalSupport K μ hPos).map verticalBidegree =
      (monomialFiberHorizontalZeroPiece_finite_support K μ hPos).toFinset := by
  ext ⟨i, j⟩
  rw [Finset.mem_map, Set.Finite.mem_toFinset]
  change (∃ d ∈ monomialFiberHorizontalZeroVerticalSupport K μ hPos, (0, d) = (i, j)) ↔
    piece (i, j) ≠ ⊥
  constructor
  · rintro ⟨d, hd, h⟩
    rw [← h]
    exact (mem_monomialFiberHorizontalZeroVerticalSupport K μ hPos d).mp hd
  · intro h
    have hi : i = 0 := by
      by_contra hne
      exact h (monomialFiberHorizontalZeroPiece_eq_bot_of_horizontal_pos K μ i j (Nat.pos_of_ne_zero hne))
    subst i
    exact ⟨j, (mem_monomialFiberHorizontalZeroVerticalSupport K μ hPos j).mpr h, rfl⟩

theorem monomialFiberHorizontalZeroScale_on_piece (a b : Kˣ) (m : ℕ × ℕ) {x : Q}
    (hx : x ∈ piece m) :
    monomialFiberHorizontalZeroScale K μ a b x = ((a : K) ^ m.1 * (b : K) ^ m.2) • x := by
  obtain ⟨p, hp, rfl⟩ := hx
  change monomialFiberHorizontalZeroScale K μ a b (ev p) =
    ((a : K) ^ m.1 * (b : K) ^ m.2) • ev p
  rw [monomialFiberHorizontalZeroScale_orderedEval, orderedScale_apply_of_mem_homogeneous _ _ m hp, map_smul]

theorem monomialFiberHorizontalZeroLabelRepresentation_mem_piece (hPos : 0 < μ.card)
    (σ : Equiv.Perm (OrderedLabel.{u} μ.card)) (m : ℕ × ℕ) {x : Q} (hx : x ∈ piece m) :
    ρ σ x ∈ piece m := by
  obtain ⟨p, hp, rfl⟩ := hx
  change monomialFiberHorizontalZeroRelabel K μ σ
    (Ideal.Quotient.mk I (monomialIsospectralFiberEval K μ p)) ∈ piece m
  rw [monomialFiberHorizontalZeroRelabel_mk_of_pos K μ hPos,
    monomialIsospectralFiberLabelRepresentation_eval]
  exact ⟨_, orderedRelabel_mem_homogeneous σ m hp, rfl⟩

/-- The mixed torus and label trace is a finite sum of the pure vertical degree traces. -/
theorem trace_monomialFiberHorizontalZeroScale_mul_relabel [Infinite K] (hPos : 0 < μ.card)
    (a b : Kˣ) (σ : Equiv.Perm (OrderedLabel.{u} μ.card)) :
    LinearMap.trace K Q ((monomialFiberHorizontalZeroScale K μ a b).toLinearMap * ρ σ) =
      ∑ d ∈ monomialFiberHorizontalZeroVerticalSupport K μ hPos, (b : K) ^ d *
        LinearMap.trace K (piece (0, d)) (monomialFiberHorizontalZeroPieceRelabel K μ σ d) := by
  let _ := monomialFiberHorizontalZero_finite K μ hPos
  let _ : ∀ m, Module.Free K (piece m) := fun m ↦ Module.Free.of_divisionRing K (piece m)
  let _ : ∀ m, Module.Finite K (piece m) := fun _ ↦ inferInstance
  let f : Module.End K Q := (monomialFiberHorizontalZeroScale K μ a b).toLinearMap * ρ σ
  have hStable (m : ℕ × ℕ) : Set.MapsTo f (piece m) (piece m) := by
    intro x hx
    have hmem := monomialFiberHorizontalZeroLabelRepresentation_mem_piece K μ hPos σ m hx
    change monomialFiberHorizontalZeroScale K μ a b (ρ σ x) ∈ piece m
    rw [monomialFiberHorizontalZeroScale_on_piece K μ a b m hmem]
    exact (piece m).smul_mem _ hmem
  have hDegree (d : ℕ) :
      f.restrict (hStable (0, d)) = (b : K) ^ d • monomialFiberHorizontalZeroPieceRelabel K μ σ d := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change monomialFiberHorizontalZeroScale K μ a b (ρ σ (x : Q)) = (b : K) ^ d • ρ σ (x : Q)
    have hmem := monomialFiberHorizontalZeroLabelRepresentation_mem_piece K μ hPos σ (0, d) x.property
    simpa only [pow_zero, one_mul] using
      monomialFiberHorizontalZeroScale_on_piece K μ a b (0, d) hmem
  change LinearMap.trace K Q f = _
  rw [LinearMap.trace_eq_sum_trace_restrict' (monomialFiberHorizontalZeroPiece_isInternal K μ)
    (monomialFiberHorizontalZeroPiece_finite_support K μ hPos) hStable,
    ← map_verticalSupport K μ hPos, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro d _
  change LinearMap.trace K (piece (0, d)) (f.restrict (hStable (0, d))) = _
  rw [hDegree, map_smul, smul_eq_mul]

end QtSelection.Geometry.Column
