import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.MatchingPresentation

/-!
# Ordered matching over an arbitrary affine base
-/

noncomputable section

open scoped TensorProduct
open MvPolynomial

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart

variable (K : Type u) [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R]

local notation "D₀" => CoordinateRing K (ferrersWords D)
local notation "E₀" => CoordinateRing K (ferrersWords E)
local notation "L₀" => CoordinateRing K (ferrersWords L)

set_option quotPrecheck false
set_option hygiene false
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "C" => orderedChartFiberRing K L R
local notation "left" => (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B)
local notation "right" => (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B)
local notation "F" => (chartAffineFamily (IsScalarTower.toAlgHom K D₀ R) (by simp) : AffineFamily PlaneVar R n)
local notation "G" => (chartAffineFamily (IsScalarTower.toAlgHom K E₀ R) (by simp) : AffineFamily PlaneVar R m)
local notation "H" => (chartAffineFamily (IsScalarTower.toAlgHom K L₀ R) (by simp) : AffineFamily PlaneVar R (n + m))
set_option hygiene true

variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]

/-- Evaluation of the appended input labels over the affine coefficient ring. -/
def orderedChartInputEval : MvPolynomial (OrderedLabel.{u} (n + m) × Bool) R →ₐ[R] A ⊗[R] B :=
  orderedPointEval R (orderedAppend
    (fun i ↦ (left (orderedChartFiberCoordinate K D R (i, false)),
      left (orderedChartFiberCoordinate K D R (i, true))))
    (fun i ↦ (right (orderedChartFiberCoordinate K E R (i, false)),
      right (orderedChartFiberCoordinate K E R (i, true)))))

theorem orderedChartInputEval_X_castAdd (i : OrderedLabel.{u} n) (b : Bool) :
    orderedChartInputEval K D E R (X (⟨Fin.castAdd m i.down⟩, b)) =
      Algebra.TensorProduct.includeLeft (S := R) (R := R) («B» := orderedChartFiberRing K E R)
        (orderedChartFiberCoordinate K D R (i, b)) := by
  cases b <;> simp only [orderedChartInputEval, orderedPointEval, aeval_X,
    orderedAppend_castAdd, Bool.false_eq_true, ite_false, ite_true]

theorem orderedChartInputEval_X_natAdd (i : OrderedLabel.{u} m) (b : Bool) :
    orderedChartInputEval K D E R (X (⟨Fin.natAdd n i.down⟩, b)) =
      Algebra.TensorProduct.includeRight (R := R) («A» := orderedChartFiberRing K D R)
        (orderedChartFiberCoordinate K E R (i, b)) := by
  cases b <;> simp only [orderedChartInputEval, orderedPointEval, aeval_X,
    orderedAppend_natAdd, Bool.false_eq_true, ite_false, ite_true]

/-- The output relations evaluated on the ordered input algebra. -/
def orderedChartMatchingIdeal : Ideal (A ⊗[R] B) :=
  (RingHom.ker (orderedChartFiberEval K L R).toRingHom).map (orderedChartInputEval K D E R).toRingHom

/-- The commutative ring structure of the ordered input algebra. Modules that take quotients by
`orderedChartMatchingIdeal` use this one constant as a local instance. -/
@[reducible] def orderedChartInputCommRing : CommRing (A ⊗[R] B) :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance

/-- The coefficient algebra structure of the ordered input algebra, shared in the same way. -/
@[reducible] def orderedChartInputAlgebra : Algebra R (A ⊗[R] B) :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := A) («B» := B)

private theorem matching_comp_firstLabel (f : C →ₐ[R] A ⊗[R] B)
    (hf : f.comp (orderedChartFiberEval K L R) = orderedChartInputEval K D E R)
    (i : OrderedLabel.{u} n) :
    f.comp (orderedChartFiberLabelEval K L R ⟨Fin.castAdd m i.down⟩) =
      (left).comp (orderedChartFiberLabelEval K D R i) := by
  apply algHom_ext
  intro v
  cases v
  · have h := DFunLike.congr_fun hf (X (⟨Fin.castAdd m i.down⟩, false))
    simpa only [AlgHom.comp_apply, orderedChartFiberLabelEval, orderedChartFiberEval, aeval_X,
      orderedChartInputEval, orderedPointEval, orderedAppend_castAdd, Bool.false_eq_true,
      ite_false] using h
  · have h := DFunLike.congr_fun hf (X (⟨Fin.castAdd m i.down⟩, true))
    simpa only [AlgHom.comp_apply, orderedChartFiberLabelEval, orderedChartFiberEval, aeval_X,
      orderedChartInputEval, orderedPointEval, orderedAppend_castAdd, ite_true] using h

private theorem matching_comp_secondLabel (f : C →ₐ[R] A ⊗[R] B)
    (hf : f.comp (orderedChartFiberEval K L R) = orderedChartInputEval K D E R)
    (i : OrderedLabel.{u} m) :
    f.comp (orderedChartFiberLabelEval K L R ⟨Fin.natAdd n i.down⟩) =
      (right).comp (orderedChartFiberLabelEval K E R i) := by
  apply algHom_ext
  intro v
  cases v
  · have h := DFunLike.congr_fun hf (X (⟨Fin.natAdd n i.down⟩, false))
    simpa only [AlgHom.comp_apply, orderedChartFiberLabelEval, orderedChartFiberEval, aeval_X,
      orderedChartInputEval, orderedPointEval, orderedAppend_natAdd, Bool.false_eq_true,
      ite_false] using h
  · have h := DFunLike.congr_fun hf (X (⟨Fin.natAdd n i.down⟩, true))
    simpa only [AlgHom.comp_apply, orderedChartFiberLabelEval, orderedChartFiberEval, aeval_X,
      orderedChartInputEval, orderedPointEval, orderedAppend_natAdd, ite_true] using h

variable [CharZero K] [IsAlgClosed K] [Algebra K R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]

/-- Ordered matching detects containment in each input Hilbert family over an
arbitrary affine base, including rings with nilpotents. -/
theorem chartFamilyIdeal_le_inf_of_orderedChartMatching (hn : 0 < n) (hm : 0 < m)
    (hLeft : Function.Injective left) (hRight : Function.Injective right)
    (f : C →ₐ[R] A ⊗[R] B)
    (hMatch : f.comp (orderedChartFiberEval K L R) = orderedChartInputEval K D E R) :
    (H).ideal ≤ (F).ideal ⊓ (G).ideal := by
  let i : OrderedLabel.{u} n := ⟨⟨0, hn⟩⟩
  let j : OrderedLabel.{u} m := ⟨⟨0, hm⟩⟩
  let a : OrderedLabel.{u} (n + m) := ⟨Fin.castAdd m i.down⟩
  let b : OrderedLabel.{u} (n + m) := ⟨Fin.natAdd n j.down⟩
  have h := Nat.add_pos_left hn m
  have hFA : RingHom.ker (orderedChartFiberLabelEval K D R i).toRingHom = (F).ideal :=
    orderedChartFiberLabelEval_ker K D hn R i
  have hGB : RingHom.ker (orderedChartFiberLabelEval K E R j).toRingHom = (G).ideal :=
    orderedChartFiberLabelEval_ker K E hm R j
  have hHA : RingHom.ker (orderedChartFiberLabelEval K L R a).toRingHom = (H).ideal :=
    orderedChartFiberLabelEval_ker K L h R a
  have hHB : RingHom.ker (orderedChartFiberLabelEval K L R b).toRingHom = (H).ideal :=
    orderedChartFiberLabelEval_ker K L h R b
  apply le_inf
  · intro s hs
    rw [← hHA] at hs
    rw [← hFA]
    change orderedChartFiberLabelEval K L R a s = 0 at hs
    change orderedChartFiberLabelEval K D R i s = 0
    apply hLeft
    change ((left).comp (orderedChartFiberLabelEval K D R i)) s = left 0
    rw [← matching_comp_firstLabel K D E L R f hMatch i, AlgHom.comp_apply, hs, map_zero, map_zero]
  · intro s hs
    rw [← hHB] at hs
    rw [← hGB]
    change orderedChartFiberLabelEval K L R b s = 0 at hs
    change orderedChartFiberLabelEval K E R j s = 0
    apply hRight
    change ((right).comp (orderedChartFiberLabelEval K E R j)) s = right 0
    rw [← matching_comp_secondLabel K D E L R f hMatch j, AlgHom.comp_apply, hs, map_zero, map_zero]

/-- Under disjointness the vanishing matching relations force equality of
the actual families over the entire affine base. -/
theorem chartFamily_eq_disjointUnion_of_orderedChartMatching (hn : 0 < n) (hm : 0 < m)
    (hLeft : Function.Injective left) (hRight : Function.Injective right)
    (f : C →ₐ[R] A ⊗[R] B)
    (hMatch : f.comp (orderedChartFiberEval K L R) = orderedChartInputEval K D E R)
    (hc : IsCoprime (F).ideal (G).ideal) : H = (F).disjointUnion G hc := by
  have hLe := chartFamilyIdeal_le_inf_of_orderedChartMatching K D E L R hn hm
    hLeft hRight f hMatch
  exact AffineFamily.eq_disjointUnion_of_ideal_le F G H hc (hLe.trans inf_le_left) (hLe.trans inf_le_right)

end QtSelection.Geometry.MonomialChart.Atlas
