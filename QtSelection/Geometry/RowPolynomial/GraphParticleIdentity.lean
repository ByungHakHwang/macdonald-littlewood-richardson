import QtSelection.Geometry.RowPolynomial.ActualParticle
import QtSelection.Geometry.RowPolynomial.GraphDivisibilityExtraction
import QtSelection.Geometry.Punctual.ChartBaseMatching
import QtSelection.Geometry.Character.OrderedLabelAllocation

/-!
# The particle identity in the ordered input algebra
-/

noncomputable section

open AlgebraicGeometry MvPolynomial
open scoped Polynomial TensorProduct

namespace QtSelection.Geometry.RowPolynomials

open Character MonomialChart MonomialChart.Atlas MonomialChart.Representable RowPolynomial

universe u

variable {n m s t : ℕ}

/-- The selected labels of the two inputs, viewed as consecutive labelled
blocks in the ordered output. -/
def appendSelectedLabels (leftLabel : Fin s ↪ OrderedLabel.{u} n)
    (rightLabel : Fin t ↪ OrderedLabel.{u} m) : Fin (s + t) ↪ OrderedLabel.{u} (n + m) :=
  finSumFinEquiv.symm.toEmbedding.trans
    ((leftLabel.sumMap rightLabel).trans (orderedLabelConsecutiveEquiv n m).toEmbedding)

@[simp] theorem appendSelectedLabels_castAdd (leftLabel : Fin s ↪ OrderedLabel.{u} n)
    (rightLabel : Fin t ↪ OrderedLabel.{u} m) (i : Fin s) :
    appendSelectedLabels leftLabel rightLabel (Fin.castAdd t i) = ⟨Fin.castAdd m (leftLabel i).down⟩ := by
  simp [appendSelectedLabels]

@[simp] theorem appendSelectedLabels_natAdd (leftLabel : Fin s ↪ OrderedLabel.{u} n)
    (rightLabel : Fin t ↪ OrderedLabel.{u} m) (i : Fin t) :
    appendSelectedLabels leftLabel rightLabel (Fin.natAdd s i) = ⟨Fin.natAdd n (rightLabel i).down⟩ := by
  simp [appendSelectedLabels]

variable (K : Type u) [Field K] (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m)
variable (L : FerrersIndex.{u} (n + m)) (R : Type u) [CommRing R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords E)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]

local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "C'" => orderedChartFiberRing K L R
local notation "T" => A ⊗[R] B
local instance : CommRing (A ⊗[R] B) :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance

local notation "xInput[" leftLabel "," rightLabel "," b "]" => rowTensorAlphabet (S := R)
  (fun i ↦ orderedChartFiberCoordinate K D R (leftLabel i, b))
  (fun j ↦ orderedChartFiberCoordinate K E R (rightLabel j, b))

private theorem orderedChartInputEval_appendSelectedLabels (f : C' →ₐ[R] T)
    (hf : f.comp (orderedChartFiberEval K L R) = orderedChartInputEval K D E R)
    (leftLabel : Fin s ↪ OrderedLabel.{u} n) (rightLabel : Fin t ↪ OrderedLabel.{u} m)
    (b : Bool) (i : Fin (s + t)) :
    f (orderedChartFiberCoordinate K L R (appendSelectedLabels leftLabel rightLabel i, b)) =
      xInput[leftLabel, rightLabel, b] i := by
  rw [← show orderedChartFiberEval K L R (MvPolynomial.X
      (appendSelectedLabels leftLabel rightLabel i, b)) = _ from aeval_X _ _,
    ← AlgHom.comp_apply, hf]
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · cases b <;> simp [rowTensorAlphabet, orderedChartInputEval, orderedPointEval]
  · cases b <;> simp [rowTensorAlphabet, orderedChartInputEval, orderedPointEval]

variable [CharZero K] [Algebra K R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]

set_option maxHeartbeats 800000 in
/-- The particle numerator of the output remains divisible by its marked
horizontal factors under the label-compatible map to the two ordered inputs. -/
theorem exists_orderedChartMatching_particleIdentity_of_isospectralFlat
    [Nontrivial R] (hnm : 0 < n + m) [Flat (isospectralToHilbert K hnm)]
    (rows : RowPolynomials R (L.down.val.colLen 0))
    (hDegree : ∀ i, (rows.polynomial i).natDegree = L.down.val.rowLen i)
    (hI : (homEquivChartIdeal (IsScalarTower.toAlgHom K
      (CoordinateRing K (ferrersWords L)) R)).val = rows.namedIdeal)
    (f : C' →ₐ[R] T) (hf : f.comp (orderedChartFiberEval K L R) = orderedChartInputEval K D E R)
    (leftLabel : Fin s ↪ OrderedLabel.{u} n) (rightLabel : Fin t ↪ OrderedLabel.{u} m)
    (θ : YoungDiagram) :
    ∃ ξ : Polynomial T, ξ * (∏ i : Fin (s + t), (Polynomial.X -
        Polynomial.C (xInput[leftLabel, rightLabel, false] i))) =
      (∏ i : Fin (s + t), rows.polynomial (θ.betaNumber (s + t) i.val)).map (algebraMap R T) *
        Polynomial.C (rowSchurValue R xInput[leftLabel, rightLabel, true] θ) := by
  let label := appendSelectedLabels leftLabel rightLabel
  let x (i : Fin (s + t)) := orderedChartFiberCoordinate K L R (label i, false)
  let y (i : Fin (s + t)) := orderedChartFiberCoordinate K L R (label i, true)
  let x' : Fin (s + t) → T := xInput[leftLabel, rightLabel, false]
  let y' : Fin (s + t) → T := xInput[leftLabel, rightLabel, true]
  have hx (i : Fin (s + t)) : f (x i) = x' i :=
    orderedChartInputEval_appendSelectedLabels K D E L R f hf leftLabel rightLabel false i
  have hy (i : Fin (s + t)) : f (y i) = y' i :=
    orderedChartInputEval_appendSelectedLabels K D E L R f hf leftLabel rightLabel true i
  have hEval : f.comp (aeval y) = aeval y' := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X, hy]
  let p := TauCeti.diagramSchurPoly (s + t) R θ
  let q := ∏ i : Fin (s + t), rows.polynomial (θ.betaNumber (s + t) i.val)
  have h : (∏ i, (Polynomial.X - Polynomial.C (x i))) ∣
      Polynomial.C (aeval y p) * q.map (algebraMap R C') := by
    simpa only [q, Polynomial.map_prod] using
      orderedChartFiber_dvd_particleNumerator_of_isospectralFlat K L R hnm rows hDegree hI label θ
  have hCoeff : f.toRingHom.comp (algebraMap R C') = algebraMap R T :=
    RingHom.ext f.commutes
  have hRow : (q.map (algebraMap R C')).map f.toRingHom = q.map (algebraMap R T) := by
    rw [Polynomial.map_map, hCoeff]
  have hSchur : (Polynomial.C (aeval y p)).map f.toRingHom = Polynomial.C (aeval y' p) := by
    rw [Polynomial.map_C, ← show f (aeval y p) = _ from DFunLike.congr_fun hEval p]
    rfl
  have hFactor (i : Fin (s + t)) :
      (Polynomial.X - Polynomial.C (x i)).map f.toRingHom =
        Polynomial.X - Polynomial.C (x' i) := by
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact congrArg (fun a ↦ Polynomial.X - Polynomial.C a) (hx i)
  obtain ⟨ξ, hξ⟩ := map_dvd (Polynomial.mapRingHom f.toRingHom) h
  refine ⟨ξ, ?_⟩
  change ξ * (∏ i, (Polynomial.X - Polynomial.C (x' i))) =
    q.map (algebraMap R T) * Polynomial.C (aeval y' p)
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_prod,
    hFactor, hSchur, hRow] at hξ
  simpa only [mul_comm] using hξ.symm

end QtSelection.Geometry.RowPolynomials
