import QtSelection.Geometry.Character.HaimanPairingOfFlat
import QtSelection.Geometry.Punctual.OrderedChartSignFrame
import QtSelection.Geometry.Punctual.GraphPrincipalKernel

/-!
# The ordered output algebra on the graph closure
-/

noncomputable section

open AlgebraicGeometry MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart

universe u v w

variable (K : Type u) [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R]
set_option quotPrecheck false
set_option hygiene false
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "U" => A ⊗[R] B
local notation "left" => (Algebra.TensorProduct.includeLeft : A →ₐ[R] U)
local notation "right" => (Algebra.TensorProduct.includeRight : B →ₐ[R] U)
local notation "c" => hilbertChartTriple K D E L R hn hm h
local notation "graph" => globalUnionGraphMap K hn hm h
set_option hygiene true

variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]

local instance graphMatchingSurjectionRing : CommRing (A ⊗[R] B) :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance

private def inputFirstLabel (n m : ℕ) (i : OrderedLabel.{u} n × Bool) : OrderedLabel.{u} (n + m) × Bool :=
  (⟨Fin.castAdd m i.1.down⟩, i.2)

private def inputSecondLabel (n m : ℕ) (i : OrderedLabel.{u} m × Bool) : OrderedLabel.{u} (n + m) × Bool :=
  (⟨Fin.natAdd n i.1.down⟩, i.2)

private theorem orderedChartInputEval_rename_first :
    (orderedChartInputEval K D E R).comp (rename (R := R) (inputFirstLabel n m)) =
      (left).comp (orderedChartFiberEval K D R) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, b⟩
  cases b <;> simp only [AlgHom.comp_apply, rename_X, inputFirstLabel, orderedChartInputEval,
    orderedPointEval, aeval_X, orderedAppend_castAdd, Bool.false_eq_true, ite_false, ite_true,
    orderedChartFiberEval]

private theorem orderedChartInputEval_rename_second :
    (orderedChartInputEval K D E R).comp (rename (R := R) (inputSecondLabel n m)) =
      (right).comp (orderedChartFiberEval K E R) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, b⟩
  cases b <;> simp only [AlgHom.comp_apply, rename_X, inputSecondLabel, orderedChartInputEval,
    orderedPointEval, aeval_X, orderedAppend_natAdd, Bool.false_eq_true, ite_false, ite_true,
    orderedChartFiberEval]

/-- The full list of input labels generates the tensor product of the two ordered chart algebras. -/
theorem orderedChartInputEval_surjective : Function.Surjective (orderedChartInputEval K D E R) := by
  intro t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, map_add _ _ _⟩
  | tmul a b =>
    obtain ⟨x, rfl⟩ := orderedChartFiberEval_surjective K D R a
    obtain ⟨y, rfl⟩ := orderedChartFiberEval_surjective K E R b
    refine ⟨rename (inputFirstLabel n m) x * rename (inputSecondLabel n m) y, ?_⟩
    rw [map_mul, ← AlgHom.comp_apply, orderedChartInputEval_rename_first,
      ← AlgHom.comp_apply, orderedChartInputEval_rename_second]
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

variable [CharZero K] [IsAlgClosed K] [Algebra K R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

/-- The actual affine graph closure ideal in the coefficient ring. -/
def graphClosureChartIdeal : Ideal R :=
  ((graph).ker.comap c).ideal ⟨⊤, isAffineOpen_top _⟩ |>.comap (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

end QtSelection.Geometry.MonomialChart.Atlas
