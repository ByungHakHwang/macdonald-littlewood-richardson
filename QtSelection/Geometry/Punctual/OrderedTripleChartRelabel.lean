import QtSelection.Geometry.Punctual.OrderedTripleHilbertChart
import QtSelection.Geometry.Punctual.OrderedMatchingSignRepresentation

/-!
# The block permutations of the actual ordered triple equations
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped TensorProduct

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Character Representable

variable (K : Type u) [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R]
set_option quotPrecheck false
set_option hygiene false
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "C" => orderedChartFiberRing K L R
local notation "U" => A ⊗[R] B
local notation "T" => U ⊗[R] C
local notation "input" => orderedChartInputEval K D E R
local notation "output" => orderedChartFiberEval K L R
local notation "c" => isospectralTripleHilbertChart K D E L R hn hm h
local notation "a" => orderedUnionTripleChartEquation K hn hm h (c)
set_option hygiene true

variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

private abbrev triplePermType (_ : Type u) (n m : ℕ) := OrderedMatchingPerm.{u} n m
private abbrev tripleCoordinateIndex (_ : Type u) (n m : ℕ) := orderedLabelCoordinateEquivFin.{u} (n + m)
local notation "G" => triplePermType K n m
local notation "ξ" => tripleCoordinateIndex K n m

local instance orderedTripleRelabelInputRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance orderedTripleRelabelInputAlgebra : Algebra R U :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := A) («B» := B)
local instance orderedTripleRelabelRing : CommRing T :=
  @Algebra.TensorProduct.instCommRing R U C inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance orderedTripleRelabelAlgebra : Algebra R T :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := U) («B» := C)

/-- The output relabelling induced by the two input block permutations. -/
def orderedTripleLabelBlock {n m : ℕ} (g : OrderedMatchingPerm.{u} n m) :
    Equiv.Perm (OrderedLabel.{u} (n + m)) :=
  Equiv.permCongr (orderedLabelConsecutiveEquiv n m) (Equiv.Perm.sumCongr g.1 g.2)

/-- Each plane axis is preserved while the corresponding labels are permuted. -/
def orderedTripleEquationPerm {n m : ℕ} (g : OrderedMatchingPerm.{u} n m) :
    Equiv.Perm (Fin (2 * (n + m))) :=
  Equiv.permCongr (orderedLabelCoordinateEquivFin (n + m))
    (Equiv.prodCongr (orderedTripleLabelBlock g) (Equiv.refl Bool))

/-- Simultaneous block permutation of the three ordered chart coefficient factors. -/
def orderedTripleChartRelabel (g : G) : T ≃ₐ[R] T :=
  Algebra.TensorProduct.congr (orderedChartMatchingRelabel K D E R hn hm g.1 g.2)
    (orderedChartFiberRelabelEquiv K L R h (orderedTripleLabelBlock g))

local notation "ρ[" g "]" => orderedTripleChartRelabel K D E L R hn hm h g

private theorem inputEval_relabel_coordinate (g : G) (j : OrderedLabel.{u} (n + m) × Bool) :
    orderedChartMatchingRelabel K D E R hn hm g.1 g.2 (input (X j)) =
      input (X (orderedTripleLabelBlock g j.1, j.2)) := by
  rcases j with ⟨i, b⟩
  have hh := DFunLike.congr_fun (orderedChartInputEval_comp_blockRelabel K D E R hn hm g.1 g.2) (X (i, b))
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, renameEquiv_apply, rename_X,
    Equiv.prodCongr_apply, Prod.map_apply', Equiv.refl_apply, orderedTripleLabelBlock] using hh.symm

private theorem outputEval_relabel_coordinate (g : G) (j : OrderedLabel.{u} (n + m) × Bool) :
    orderedChartFiberRelabelEquiv K L R h (orderedTripleLabelBlock g) (output (X j)) =
      output (X (orderedTripleLabelBlock g j.1, j.2)) := by
  have hh := DFunLike.congr_fun (orderedChartFiberEval_comp_relabel K L R (orderedTripleLabelBlock g)) (X j)
  change orderedChartFiberRelabel K L R (orderedTripleLabelBlock g) (output (X j)) = _
  simpa only [AlgHom.comp_apply, rename_X] using hh.symm

variable [CharZero K] [Algebra K R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]

/-- The original ordered chart equations transform by the same block permutation. -/
theorem orderedTripleChartRelabel_equation (g : G) (i : Fin (2 * (n + m))) :
    ρ[g] (a i) = a (orderedTripleEquationPerm g i) := by
  let j := (ξ).symm i
  have hj : (ξ).symm (orderedTripleEquationPerm g i) = (orderedTripleLabelBlock g j.1, j.2) := by
    dsimp only [orderedTripleEquationPerm, j]
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  rw [orderedUnionTripleHilbertChart_equation, orderedUnionTripleHilbertChart_equation, hj, map_sub]
  let f := orderedChartMatchingRelabel K D E R hn hm g.1 g.2
  let k := orderedChartFiberRelabelEquiv K L R h (orderedTripleLabelBlock g)
  change
    (f (input (X j)) ⊗ₜ[R] k (1 : C)) -
      (f (1 : U) ⊗ₜ[R] k (output (X j))) = _
  rw [map_one, map_one]
  dsimp only [f, k]
  rw [inputEval_relabel_coordinate, outputEval_relabel_coordinate]

end QtSelection.Geometry.MonomialChart.Atlas
