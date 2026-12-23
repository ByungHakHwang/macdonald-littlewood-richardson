import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedPoint
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ParabolicGauge

/-!
# Dual-number points of the normalized adapted equations
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.NestedCommutator

open Matrix TrivSqZeroExt

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
variable {e : Option ι → ℕ × ℕ}

local notation "Par" => linePreserving (R := R) (ι := ι)
local notation "Parε" => linePreserving (R := DualNumber R) (ι := ι)
local notation "red" => AlgHom.toRingHom (fstHom R R R)

/-- The commutator kernel together with the variation of the cyclic vector. -/
abbrev FramedDirections (P : AdaptedNestedPoint R e) :=
  LinearMap.ker (lineMoment P.x P.y) × (Option ι → R)

/-- The directions respecting the normalized adapted words. -/
abbrev AdaptedDirectionSlice (P : AdaptedNestedPoint R e) :=
  LinearMap.ker (lineFramedGaugeRetraction P.x P.y P.vector e)

private def dualLineMatrix (X dX : Par) : Parε :=
  ⟨Matrix.of fun i j ↦ ⟨X.val i j, dX.val i j⟩,
    (mem_linePreserving_iff _).mpr fun i ↦ by
      apply TrivSqZeroExt.ext
      · exact (mem_linePreserving_iff _).mp X.prop i
      · exact (mem_linePreserving_iff _).mp dX.prop i⟩

private def lineMatrixDirection (X : Parε) : Par :=
  ⟨X.val.map (fun a ↦ a.snd), (mem_linePreserving_iff _).mpr fun i ↦
    congrArg TrivSqZeroExt.snd ((mem_linePreserving_iff _).mp X.prop i)⟩

private theorem dualLineMatrix_traceEq (X dX : Par) :
    Matrix.dualNumberEquiv (dualLineMatrix X dX).val = ⟨X.val, dX.val⟩ := rfl

private theorem lineMatrixDirection_dual (X dX : Par) :
    lineMatrixDirection (dualLineMatrix X dX) = dX := rfl

private theorem dualLineMatrix_reconstruct (X : Parε) :
    dualLineMatrix (linePreservingMap red X) (lineMatrixDirection X) = X := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  exact TrivSqZeroExt.ext rfl rfl

private theorem commute_dualLineMatrix_iff (X Y A B : Par) :
    Commute (dualLineMatrix X A).val (dualLineMatrix Y B).val ↔
      Commute X.val Y.val ∧ lineMoment X Y (A, B) = 0 := by
  let m := Matrix.dualNumberEquiv (n := Option ι) (R := R)
  have h : Commute (dualLineMatrix X A).val (dualLineMatrix Y B).val ↔
      Commute (m (dualLineMatrix X A).val) (m (dualLineMatrix Y B).val) := by
    constructor
    · intro h
      exact h.map m
    · intro h
      simpa only [AlgEquiv.symm_apply_apply] using h.map m.symm
  rw [h, dualLineMatrix_traceEq, dualLineMatrix_traceEq]
  constructor
  · intro hc
    have h0 := congrArg TrivSqZeroExt.fst hc.eq
    have h1 := congrArg TrivSqZeroExt.snd hc.eq
    change X.val * Y.val = Y.val * X.val at h0
    change X.val * B.val + A.val * Y.val = Y.val * A.val + B.val * X.val at h1
    refine ⟨h0, ?_⟩
    rw [lineMoment_apply_formula]
    calc
      _ = (X.val * B.val + A.val * Y.val) - (Y.val * A.val + B.val * X.val) := by abel
      _ = 0 := sub_eq_zero.mpr h1
  · rintro ⟨hc, hm⟩
    apply TrivSqZeroExt.ext
    · exact hc.eq
    · change X.val * B.val + A.val * Y.val = Y.val * A.val + B.val * X.val
      apply sub_eq_zero.mp
      calc
        _ = lineMoment X Y (A, B) := by rw [lineMoment_apply_formula]; abel
        _ = 0 := hm

variable (P : AdaptedNestedPoint R e)

/-- First-order points with the given adapted special fiber. -/
abbrev AdaptedDualLifts :=
  {Q : AdaptedNestedPoint (DualNumber R) e // Q.map red = P}

private def framedDirectionOfLift (q : AdaptedDualLifts P) : FramedDirections P := by
  let A := lineMatrixDirection q.val.x
  let B := lineMatrixDirection q.val.y
  have hx : linePreservingMap red q.val.x = P.x := congrArg AdaptedNestedPoint.x q.property
  have hy : linePreservingMap red q.val.y = P.y := congrArg AdaptedNestedPoint.y q.property
  have hAX : dualLineMatrix P.x A = q.val.x := hx ▸ dualLineMatrix_reconstruct q.val.x
  have hBY : dualLineMatrix P.y B = q.val.y := hy ▸ dualLineMatrix_reconstruct q.val.y
  have hc : Commute (dualLineMatrix P.x A).val (dualLineMatrix P.y B).val := by
    rw [hAX, hBY]
    exact q.val.commute
  exact (⟨(A, B), (commute_dualLineMatrix_iff P.x P.y A B).mp hc |>.2⟩,
    fun i ↦ (q.val.vector i).snd)

private theorem matrixDirection_vector_parts (q : AdaptedDualLifts P) (i : Option ι) :
    (q.val.vector i).fst = P.vector i :=
  congrFun (congrArg AdaptedNestedPoint.vector q.property) i

private theorem matrixDirection_x_parts (q : AdaptedDualLifts P) :
    q.val.x.val.map (fun d ↦ d.fst) = P.x.val :=
  congrArg Subtype.val (congrArg AdaptedNestedPoint.x q.property)

private theorem matrixDirection_y_parts (q : AdaptedDualLifts P) :
    q.val.y.val.map (fun d ↦ d.fst) = P.y.val :=
  congrArg Subtype.val (congrArg AdaptedNestedPoint.y q.property)

private theorem wordSnd_of_lift (q : AdaptedDualLifts P) (w : ℕ × ℕ) :
    TrivSqZeroExt.snd ∘ ((word q.val.x q.val.y w).val *ᵥ q.val.vector) =
      lineWordVectorDifferential P.x P.y P.vector w
        ((framedDirectionOfLift P q).1.val, (framedDirectionOfLift P q).2) := by
  rw [word_val]
  exact lineWordVectorDifferential_eq_dual_snd P.x P.y P.vector w _ q.val.x.val q.val.y.val q.val.vector
    (matrixDirection_x_parts P q) (matrixDirection_y_parts P q) rfl rfl
    (funext (matrixDirection_vector_parts P q)) rfl

private def sliceDirectionOfLift (q : AdaptedDualLifts P) : AdaptedDirectionSlice P := by
  let z := framedDirectionOfLift P q
  refine ⟨z, (lineFramedGaugeRetraction_eq_zero_iff P.x P.y P.vector e z).mpr ⟨?_, ?_⟩⟩
  · intro i
    rw [← wordSnd_of_lift P q, q.val.someWord]
    funext j
    by_cases h : j = some i <;> simp [Function.comp_apply, h]
  · rw [← wordSnd_of_lift P q, Function.comp_apply, q.val.lastWord]
    rfl

private def dualLiftOfSlice (z : AdaptedDirectionSlice P) : AdaptedDualLifts P := by
  let A := dualLineMatrix P.x z.val.1.val.1
  let B := dualLineMatrix P.y z.val.1.val.2
  let u : Option ι → DualNumber R := fun i ↦ ⟨P.vector i, z.val.2 i⟩
  have hComm : Commute A.val B.val :=
    (commute_dualLineMatrix_iff _ _ _ _).mpr ⟨P.commute, LinearMap.mem_ker.mp z.val.1.property⟩
  obtain ⟨hs, hn⟩ := (lineFramedGaugeRetraction_eq_zero_iff P.x P.y P.vector e z.val).mp
    (LinearMap.mem_ker.mp z.property)
  have hf (w : ℕ × ℕ) : TrivSqZeroExt.fst ∘ ((word A B w).val *ᵥ u) =
      (word P.x P.y w).val *ᵥ P.vector :=
    (word_mulVec_map red A B u w).symm
  have hd (w : ℕ × ℕ) : TrivSqZeroExt.snd ∘ ((word A B w).val *ᵥ u) =
      lineWordVectorDifferential P.x P.y P.vector w (z.val.1.val, z.val.2) := by
    rw [word_val]
    exact lineWordVectorDifferential_eq_dual_snd P.x P.y P.vector w _ A.val B.val u rfl rfl rfl rfl
      rfl rfl
  refine ⟨⟨A, B, u, hComm, ?_, ?_⟩, AdaptedNestedPoint.ext_data rfl rfl rfl⟩
  · intro i
    funext j
    apply TrivSqZeroExt.ext
    · have h := congrFun ((hf (e (some i))).trans (P.someWord i)) j
      by_cases hj : j = some i
      · simpa [hj] using h
      · simpa [hj] using h
    · have h := congrFun ((hd (e (some i))).trans (hs i)) j
      by_cases hj : j = some i <;> simpa [Function.comp_apply, hj] using h
  · apply TrivSqZeroExt.ext
    · exact (congrFun (hf (e none)) none).trans P.lastWord
    · exact (congrFun (hd (e none)) none).trans hn

/-- The actual dual-number points of the adapted equations are the linear
slice complementary to changes of frame. -/
def adaptedDualLiftEquivSlice : AdaptedDualLifts P ≃ AdaptedDirectionSlice P where
  toFun := sliceDirectionOfLift P
  invFun := dualLiftOfSlice P
  left_inv q := by
    apply Subtype.ext
    apply AdaptedNestedPoint.ext_data
    · change dualLineMatrix P.x (lineMatrixDirection q.val.x) = q.val.x
      rw [← show linePreservingMap red q.val.x = P.x from congrArg AdaptedNestedPoint.x q.property]
      exact dualLineMatrix_reconstruct q.val.x
    · change dualLineMatrix P.y (lineMatrixDirection q.val.y) = q.val.y
      rw [← show linePreservingMap red q.val.y = P.y from congrArg AdaptedNestedPoint.y q.property]
      exact dualLineMatrix_reconstruct q.val.y
    · funext i
      exact TrivSqZeroExt.ext (matrixDirection_vector_parts P q i).symm rfl
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext (lineMatrixDirection_dual _ _) (lineMatrixDirection_dual _ _)
    · rfl

theorem adaptedDualLiftEquivSlice_x (q : AdaptedDualLifts P) (i j : Option ι) :
    ((adaptedDualLiftEquivSlice P q).val.1.val.1.val) i j = (q.val.x.val i j).snd := rfl

theorem adaptedDualLiftEquivSlice_y (q : AdaptedDualLifts P) (i j : Option ι) :
    ((adaptedDualLiftEquivSlice P q).val.1.val.2.val) i j = (q.val.y.val i j).snd := rfl

theorem adaptedDualLiftEquivSlice_vector (q : AdaptedDualLifts P) (i : Option ι) :
    (adaptedDualLiftEquivSlice P q).val.2 i = (q.val.vector i).snd := rfl

end QtSelection.Geometry.NestedCommutator
