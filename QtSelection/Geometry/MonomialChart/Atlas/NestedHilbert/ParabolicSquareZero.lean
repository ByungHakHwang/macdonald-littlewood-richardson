import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ParabolicCommutator
import QtSelection.Geometry.MonomialTangent.TraceBridge.LinearSquareZero

/-!
# Change of coefficients and square-zero correction for matrices preserving a line
-/

namespace QtSelection.Geometry.NestedCommutator

open Matrix
open TraceBridge


variable {A B ι : Type*} [CommRing A] [CommRing B] [Fintype ι] [DecidableEq ι]

local notation "ParA" => linePreserving (R := A) (ι := ι)
local notation "ParB" => linePreserving (R := B) (ι := ι)

/-- Coefficient change for matrices preserving the distinguished line. -/
def linePreservingMap (f : A →+* B) : ParA →+* ParB where
  toFun X := ⟨X.val.map f, fun i ↦ by
    change f (X.val (some i) none) = 0
    rw [X.property i, map_zero]⟩
  map_one' := Subtype.ext (map_one f.mapMatrix)
  map_mul' X Y := Subtype.ext (map_mul f.mapMatrix X.val Y.val)
  map_zero' := Subtype.ext (map_zero f.mapMatrix)
  map_add' X Y := Subtype.ext (map_add f.mapMatrix X.val Y.val)

@[simp] theorem linePreservingMap_val (f : A →+* B) (X : ParA) :
    (linePreservingMap f X : ParB).val = X.val.map f := rfl

/-- Surjective coefficient change is surjective on the line-preserving block. -/
theorem linePreservingMap_surjective (f : A →+* B) (hf : Function.Surjective f) :
    Function.Surjective (linePreservingMap (ι := ι) f) := by
  intro X
  choose a ha using fun i j ↦ hf (X.val i j)
  let Y : Matrix (Option ι) (Option ι) A := fun
    | some _, none => 0
    | i, j => a i j
  refine ⟨⟨Y, fun _ ↦ rfl⟩, Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
  cases i with
  | none => cases j <;> exact ha _ _
  | some i =>
    cases j with
    | none => exact (map_zero f).trans (X.property i).symm
    | some j => exact ha (some i) (some j)

/-- Coefficient change viewed as a semilinear map. -/
def linePreservingLinearMap (f : A →+* B) : ParA →ₛₗ[f] ParB where
  toFun := linePreservingMap f
  map_add' X Y := map_add (linePreservingMap f) X Y
  map_smul' r X := Subtype.ext <| Matrix.ext fun i j ↦ by
    change f (r * X.val i j) = f r * f (X.val i j)
    exact map_mul f r (X.val i j)

@[simp] theorem linePreservingLinearMap_apply (f : A →+* B) (X : ParA) :
    linePreservingLinearMap f X = linePreservingMap f X := rfl

/-- Coefficient reduction on a pair of line-preserving matrices. -/
def linePreservingPairMap (f : A →+* B) : ParA × ParA →ₛₗ[f] ParB × ParB where
  toFun := Prod.map (linePreservingLinearMap f) (linePreservingLinearMap f)
  map_add' X Y := Prod.ext (map_add (linePreservingLinearMap f) X.1 Y.1)
    (map_add (linePreservingLinearMap f) X.2 Y.2)
  map_smul' r X := Prod.ext (map_smulₛₗ (linePreservingLinearMap f) r X.1)
    (map_smulₛₗ (linePreservingLinearMap f) r X.2)

@[simp] theorem linePreservingPairMap_apply (f : A →+* B) (X : ParA × ParA) :
    linePreservingPairMap f X = (linePreservingMap f X.1, linePreservingMap f X.2) := rfl

theorem linePreservingPairMap_surjective (f : A →+* B) (hf : Function.Surjective f) :
    Function.Surjective (linePreservingPairMap (ι := ι) f) :=
  (linePreservingMap_surjective f hf).prodMap (linePreservingMap_surjective f hf)

theorem lineMoment_map (f : A →+* B) (X Y : ParA) (p : ParA × ParA) :
    (lineMoment X Y p).map f =
      lineMoment (linePreservingMap f X) (linePreservingMap f Y) (linePreservingPairMap f p) :=
  map_commutatorLinearization f X.val Y.val (p.1.val, p.2.val)

local notation "MatA" => Matrix (Option ι) (Option ι) A
local notation "MatB" => Matrix (Option ι) (Option ι) B

/-- Compatible linear tests that fix the commutator defect give commuting
lifts that still preserve the distinguished line. -/
theorem exists_commuting_linePreserving_lifts (f : A →+* B) (hf : Function.Surjective f)
    (hSq : ∀ a b : A, f a = 0 → f b = 0 → a * b = 0)
    (X Y : ParA) (hXY : Commute (linePreservingMap f X).val (linePreservingMap f Y).val)
    (T : MatA →ₗ[A] MatA) (T' : MatB →ₗ[B] MatB)
    (hT : ∀ D, (T D).map f = T' (D.map f))
    (hImage : ∀ D, T' D ∈ LinearMap.range (lineMoment (linePreservingMap f X) (linePreservingMap f Y)))
    (hFix : T (X.val * Y.val - Y.val * X.val) = X.val * Y.val - Y.val * X.val) :
    ∃ X' Y' : ParA, linePreservingMap f X' = linePreservingMap f X ∧
      linePreservingMap f Y' = linePreservingMap f Y ∧ Commute X'.val Y'.val := by
  let C := X.val * Y.val - Y.val * X.val
  have hC : C.map f = 0 := by
    change f.mapMatrix (X.val * Y.val - Y.val * X.val) = 0
    simp only [map_sub, map_mul]
    exact sub_eq_zero.mpr hXY.eq
  obtain ⟨p, hp, hCorrection⟩ :=
    exists_squareZero_linear_correction (P := ParA × ParA) (Q := ParB × ParB) f hSq
    (linePreservingPairMap f) (linePreservingPairMap_surjective f hf)
    (lineMoment X Y) (lineMoment (linePreservingMap f X) (linePreservingMap f Y))
    T T' (lineMoment_map f X Y) hT hImage C hC hFix
  have hp₁ : linePreservingMap f p.1 = 0 := congrArg (fun q : ParB × ParB ↦ q.1) hp
  have hp₂ : linePreservingMap f p.2 = 0 := congrArg (fun q : ParB × ParB ↦ q.2) hp
  have hp₁' : p.1.val.map f = 0 := congrArg Subtype.val hp₁
  have hp₂' : p.2.val.map f = 0 := congrArg Subtype.val hp₂
  refine ⟨X - p.1, Y - p.2, ?_, ?_, ?_⟩
  · rw [map_sub, hp₁, sub_zero]
  · rw [map_sub, hp₂, sub_zero]
  · change (X.val - p.1.val) * (Y.val - p.2.val) = (Y.val - p.2.val) * (X.val - p.1.val)
    apply sub_eq_zero.mp
    calc
      (X.val - p.1.val) * (Y.val - p.2.val) - (Y.val - p.2.val) * (X.val - p.1.val) =
          C - lineMoment X Y p + (p.1.val * p.2.val - p.2.val * p.1.val) := by
        rw [lineMoment_apply_formula]
        dsimp only [C]
        noncomm_ring
      _ = 0 := by
        rw [hCorrection, sub_self, matrix_mul_eq_zero_of_map_eq_zero f hSq hp₁' hp₂',
          matrix_mul_eq_zero_of_map_eq_zero f hSq hp₂' hp₁', sub_self, add_zero]

end QtSelection.Geometry.NestedCommutator
