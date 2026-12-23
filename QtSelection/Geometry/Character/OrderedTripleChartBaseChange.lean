import QtSelection.Geometry.Punctual.OrderedTripleHilbertChart
import QtSelection.Geometry.Character.OrderedLabelAllocation

/-!
# Base change of the ordered triple chart algebra

The coefficient extension of the tensor product chart is the tensor
product of the individually specialized ordered fibres. The comparison
preserves the input and output evaluations of labelled polynomials.
-/

noncomputable section

open AlgebraicGeometry MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Punctual Character

universe u


section TensorFactorBaseChange

variable (R S A B : Type u) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B]

private def distributeCoefficientExtension :
    S ⊗[R] (A ⊗[R] B) ≃ₐ[S] (S ⊗[R] A) ⊗[S] (S ⊗[R] B) :=
  ((Algebra.TensorProduct.cancelBaseChange R S S (S ⊗[R] A) B).trans
    (Algebra.TensorProduct.assoc R R S S A B)).symm

private theorem distributeCoefficientExtension_tmul (s : S) (a : A) (b : B) :
    distributeCoefficientExtension R S A B (s ⊗ₜ[R] (a ⊗ₜ[R] b)) =
      (s ⊗ₜ[R] a) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] b) := by
  rw [distributeCoefficientExtension, AlgEquiv.symm_trans_apply,
    Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.cancelBaseChange_symm_tmul]

end TensorFactorBaseChange

section OrderedFibre

variable (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n)
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords D)) S]
  [IsScalarTower (CoordinateRing K (ferrersWords D)) R S]

/-- Associativity of coefficient extension for an actual ordered chart fibre. -/
def orderedChartFiberCoefficientBaseChange :
    S ⊗[R] orderedChartFiberRing K D R ≃ₐ[S] orderedChartFiberRing K D S :=
  Algebra.TensorProduct.cancelBaseChange (CoordinateRing K (ferrersWords D)) R S S
    (reducedOrderedChartRing K D)

@[simp]
theorem orderedChartFiberCoefficientBaseChange_tmul (s : S) (r : R) (x : reducedOrderedChartRing K D) :
    orderedChartFiberCoefficientBaseChange K D R S
      (s ⊗ₜ[R] (r ⊗ₜ[CoordinateRing K (ferrersWords D)] x)) =
        (r • s) ⊗ₜ[CoordinateRing K (ferrersWords D)] x :=
  Algebra.TensorProduct.cancelBaseChange_tmul _ _ _ _ _ _ _ _

@[simp]
theorem orderedChartFiberCoefficientBaseChange_coordinate (s : S) (i : OrderedLabel.{u} n × Bool) :
    orderedChartFiberCoefficientBaseChange K D R S (s ⊗ₜ[R] orderedChartFiberCoordinate K D R i) =
      s • orderedChartFiberCoordinate K D S i := by
  unfold orderedChartFiberCoordinate
  rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply,
    orderedChartFiberCoefficientBaseChange_tmul, one_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end OrderedFibre

section OrderedTriple

variable (K : Type u) [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords E)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [Algebra (CoordinateRing K (ferrersWords D)) S]
  [Algebra (CoordinateRing K (ferrersWords E)) S]
  [Algebra (CoordinateRing K (ferrersWords L)) S]
  [IsScalarTower (CoordinateRing K (ferrersWords D)) R S]
  [IsScalarTower (CoordinateRing K (ferrersWords E)) R S]
  [IsScalarTower (CoordinateRing K (ferrersWords L)) R S]

local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "C" => orderedChartFiberRing K L R
local notation "U" => A ⊗[R] B
local notation "T" => U ⊗[R] C
local notation "A'" => orderedChartFiberRing K D S
local notation "B'" => orderedChartFiberRing K E S
local notation "C'" => orderedChartFiberRing K L S
local notation "U'" => A' ⊗[S] B'
local notation "T'" => U' ⊗[S] C'

local instance orderedTripleBaseChangeInputRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance inferInstance inferInstance
local instance orderedTripleBaseChangeInputAlgebra : Algebra R U :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := A) («B» := B)
local instance orderedTripleBaseChangeTripleRing : CommRing T :=
  @Algebra.TensorProduct.instCommRing R U C inferInstance inferInstance inferInstance inferInstance inferInstance
local instance orderedTripleBaseChangeTripleAlgebra : Algebra R T :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := U) («B» := C)
local instance orderedTripleBaseChangeExtendedInputRing : CommRing U' :=
  @Algebra.TensorProduct.instCommRing S A' B' inferInstance inferInstance inferInstance inferInstance inferInstance
local instance orderedTripleBaseChangeExtendedInputAlgebra : Algebra S U' :=
  Algebra.TensorProduct.leftAlgebra (R := S) (S := S) («A» := A') («B» := B')
local instance orderedTripleBaseChangeExtendedTripleRing : CommRing T' :=
  @Algebra.TensorProduct.instCommRing S U' C' inferInstance inferInstance inferInstance inferInstance inferInstance
local instance orderedTripleBaseChangeExtendedTripleAlgebra : Algebra S T' :=
  Algebra.TensorProduct.leftAlgebra (R := S) (S := S) («A» := U') («B» := C')

local notation "eA" => orderedChartFiberCoefficientBaseChange K D R S
local notation "eB" => orderedChartFiberCoefficientBaseChange K E R S
local notation "eC" => orderedChartFiberCoefficientBaseChange K L R S

/-- The extended tensor of the three ordered Ferrers chart fibres is the
tensor of the three individually extended fibres. -/
def orderedTripleChartCoefficientBaseChange : S ⊗[R] T ≃ₐ[S] T' :=
  (distributeCoefficientExtension R S U C).trans <|
    Algebra.TensorProduct.congr
      ((distributeCoefficientExtension R S A B).trans (Algebra.TensorProduct.congr eA eB))
      eC

local notation "eT" => orderedTripleChartCoefficientBaseChange K D E L R S

/-- The comparison on each tensor of the three ordered chart factors. -/
theorem orderedTripleChartCoefficientBaseChange_tmul (s : S) (a : A) (b : B) (c : C) :
    eT (s ⊗ₜ[R] ((a ⊗ₜ[R] b) ⊗ₜ[R] c)) =
      (eA (s ⊗ₜ[R] a) ⊗ₜ[S] eB (1 ⊗ₜ[R] b)) ⊗ₜ[S] eC (1 ⊗ₜ[R] c) := by
  rw [orderedTripleChartCoefficientBaseChange, AlgEquiv.trans_apply, distributeCoefficientExtension_tmul,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
    AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, distributeCoefficientExtension_tmul,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  rfl


variable [Algebra ℚ K] [Algebra K R] [Algebra K S]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) S]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) S]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) S]
  (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

end OrderedTriple

end QtSelection.Geometry.MonomialChart.Atlas
