import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ParabolicCommutator

/-!
# Rank of the commutator equations for a cyclic pair with an invariant line
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.NestedCommutator

open Matrix SymplecticReduction

section Rings

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

local notation "Par" => linePreserving (R := R) (ι := ι)

/-- Independent trace tests, with the action on the line in the distinguished
coordinate. -/
def lineMomentTest (X Y : Par) (e : Option ι → ℕ × ℕ) : Par →ₗ[R] (Option ι → R) :=
  LinearMap.pi fun
    | none => lineScalar.toLinearMap
    | some i => Matrix.traceLinearMap (Option ι) R R ∘ₗ
        LinearMap.mulLeft R (word X Y (e (some i))).val ∘ₗ (Par).val.toLinearMap

@[simp] theorem lineMomentTest_none (X Y : Par) (e : Option ι → ℕ × ℕ) (C : Par) :
    lineMomentTest X Y e C none = lineScalar C := rfl

@[simp] theorem lineMomentTest_some (X Y : Par) (e : Option ι → ℕ × ℕ) (C : Par) (i : ι) :
    lineMomentTest X Y e C (some i) = ((word X Y (e (some i))).val * C.val).trace := rfl

/-- The rank-one correction for the trace coordinates after prescribing the
scalar coordinate on the distinguished line. -/
def lineMomentSectionRow (X Y : Par) (e : Option ι → ℕ × ℕ) :
    (Option ι → R) →ₗ[R] (Option ι → R) :=
  let p := LinearMap.proj (R := R) (φ := fun _ : Option ι ↦ R)
  LinearMap.pi fun
    | none => 0
    | some i => p (some i) - (p none).smulRight (lineMomentTest X Y e lineProjector (some i))

@[simp] theorem lineMomentSectionRow_none (X Y : Par) (e : Option ι → ℕ × ℕ)
    (b : Option ι → R) : lineMomentSectionRow X Y e b none = 0 := rfl

@[simp] theorem lineMomentSectionRow_some (X Y : Par) (e : Option ι → ℕ × ℕ)
    (b : Option ι → R) (i : ι) : lineMomentSectionRow X Y e b (some i) =
      b (some i) - b none * lineMomentTest X Y e lineProjector (some i) := rfl

/-- A linear section of the tests, given by a rank-one matrix and the
projector onto the distinguished line. -/
def lineMomentSection (X Y : Par) (v : Option ι → R) (e : Option ι → ℕ × ℕ) :
    (Option ι → R) →ₗ[R] Par :=
  LinearMap.codRestrict (Par).toSubmodule ((TraceBridge.traceTestSection v).comp
    (lineMomentSectionRow X Y e)) (fun b ↦ (mem_linePreserving_iff _).mpr fun i ↦ by
      change v (some i) * lineMomentSectionRow X Y e b none = 0
      rw [lineMomentSectionRow_none, mul_zero]) +
    ((LinearMap.proj (R := R) (φ := fun _ : Option ι ↦ R) none).smulRight lineProjector)

@[simp] theorem lineMomentSection_val (X Y : Par) (v : Option ι → R) (e : Option ι → ℕ × ℕ)
    (b : Option ι → R) : (lineMomentSection X Y v e b).val =
      vecMulVec v (lineMomentSectionRow X Y e b) + b none • (lineProjector (R := R) (ι := ι)).val := rfl

/-- The tests split when the non-distinguished cyclic words are the
indicated basis vectors. -/
theorem lineMomentTest_comp_lineMomentSection (X Y : Par) (v : Option ι → R) (e : Option ι → ℕ × ℕ)
    (hw : ∀ i : ι, (word X Y (e (some i))).val *ᵥ v = Pi.single (some i) 1) :
    (lineMomentTest X Y e).comp (lineMomentSection X Y v e) = LinearMap.id := by
  apply LinearMap.ext
  intro b
  let E : Par := lineProjector
  let r := lineMomentSectionRow X Y e b
  let D : Par := ⟨vecMulVec v r, (mem_linePreserving_iff _).mpr (fun i ↦ by
    change v (some i) * r none = 0
    rw [show r none = 0 from rfl, mul_zero])⟩
  change lineMomentTest X Y e (D + b none • E) = b
  funext i
  rw [map_add, map_smul]
  cases i with
  | none =>
    change lineScalar D + b none * lineScalar E = b none
    have hD : lineScalar D = 0 := mul_zero (v none)
    rw [hD, show lineScalar E = 1 from lineScalar_lineProjector, mul_one, zero_add]
  | some i =>
    have hD : lineMomentTest X Y e D (some i) = r (some i) := by
      rw [lineMomentTest_some]
      change ((word X Y (e (some i))).val * vecMulVec v r).trace = _
      rw [Matrix.mul_vecMulVec, hw, Matrix.trace_vecMulVec, single_dotProduct, one_mul]
    change lineMomentTest X Y e D (some i) + b none * lineMomentTest X Y e E (some i) = _
    rw [hD]
    exact sub_add_cancel _ _

end Rings

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

local notation "Par" => linePreserving (R := K) (ι := ι)

end QtSelection.Geometry.NestedCommutator
