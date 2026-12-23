import QtSelection.Geometry.Character.TripleChartMatching
import QtSelection.Geometry.Character.OrderedTripleChartBaseChange
import QtSelection.Geometry.Character.KoszulTensorComparison

/-!
# Specialization to the named monomial point of the actual triple chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable Replication Punctual Koszul
open Column (monomialChartPointOfCard monomialIsospectralFiberRingOfCardEquiv
  monomialIsospectralFiberRingOfCardEquiv_coordinate)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private def tripleDiagrams (D E F : YoungDiagram) : Role → YoungDiagram
  | .left => D
  | .right => E
  | .output => F

variable (K : Type) [Field K] {n m : ℕ} (D E F : YoungDiagram)
  (hD : D.card = n) (hE : E.card = m) (hF : F.card = n + m)

local notation "diagrams" => tripleDiagrams D E F
local notation "sizes" => (And.intro hD (And.intro hE hF))
local notation "L" => monomialFerrersIndexOfCard D hD
local notation "M" => monomialFerrersIndexOfCard E hE
local notation "N" => monomialFerrersIndexOfCard F hF
local notation "R" => TripleChartRing K L M N
local notation "CL" => CoordinateRing K (ferrersWords L)
local notation "CM" => CoordinateRing K (ferrersWords M)
local notation "CN" => CoordinateRing K (ferrersWords N)

local instance monomialTripleBaseChangeHilbertInputRing : CommRing (CL ⊗[K] CM) :=
  @Algebra.TensorProduct.instCommRing K CL CM inferInstance inferInstance inferInstance inferInstance inferInstance
local instance monomialTripleBaseChangeHilbertInputAlgebra : Algebra K (CL ⊗[K] CM) :=
  Algebra.TensorProduct.leftAlgebra («R» := K) (S := K) («A» := CL) («B» := CM)
local instance monomialTripleBaseChangeHilbertTripleRing : CommRing R :=
  @Algebra.TensorProduct.instCommRing K (CL ⊗[K] CM) CN
    inferInstance inferInstance inferInstance inferInstance inferInstance
local instance monomialTripleBaseChangeHilbertTripleAlgebra : Algebra K R :=
  Algebra.TensorProduct.leftAlgebra («R» := K) (S := K) («A» := CL ⊗[K] CM) («B» := CN)

attribute [local instance] tripleChartLeftAlgebra tripleChartMiddleAlgebra tripleChartOutputAlgebra
attribute [local instance] tripleChartLeft_isScalarTower tripleChartMiddle_isScalarTower
  tripleChartOutput_isScalarTower

/-- The residue algebra structure at the named monomial triple. -/
abbrev monomialTripleChartPointAlgebra : Algebra R K :=
  (monomialTripleChartPoint K diagrams sizes).toRingHom.toAlgebra

local instance monomialTripleBaseChangePointAlgebra : Algebra R K := monomialTripleChartPointAlgebra K D E F hD hE hF
local instance monomialTripleBaseChangeLeftPointAlgebra : Algebra CL K := (monomialChartPointOfCard K D hD).toRingHom.toAlgebra
local instance monomialTripleBaseChangeMiddlePointAlgebra : Algebra CM K := (monomialChartPointOfCard K E hE).toRingHom.toAlgebra
local instance monomialTripleBaseChangeOutputPointAlgebra : Algebra CN K := (monomialChartPointOfCard K F hF).toRingHom.toAlgebra

local instance monomialTripleBaseChangeLeftPointTower : @IsScalarTower CL R K (tripleChartLeftAlgebra K L M N).toSMul
    (inferInstance : Algebra R K).toSMul (inferInstance : Algebra CL K).toSMul :=
  IsScalarTower.of_algebraMap_eq («R» := CL) (S := R) («A» := K) fun c ↦ by
  change monomialChartPointOfCard K D hD c =
    monomialTripleChartPoint K diagrams sizes (tripleChartLeftFactor K L M N c)
  rw [monomialTripleChartPoint, tripleChartLeftFactor, AlgHom.comp_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.productMap_left_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.productMap_left_apply]
  rfl

local instance monomialTripleBaseChangeMiddlePointTower : @IsScalarTower CM R K (tripleChartMiddleAlgebra K L M N).toSMul
    (inferInstance : Algebra R K).toSMul (inferInstance : Algebra CM K).toSMul :=
  IsScalarTower.of_algebraMap_eq («R» := CM) (S := R) («A» := K) fun c ↦ by
  change monomialChartPointOfCard K E hE c =
    monomialTripleChartPoint K diagrams sizes (tripleChartMiddleFactor K L M N c)
  rw [monomialTripleChartPoint, tripleChartMiddleFactor, AlgHom.comp_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.productMap_left_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.productMap_right_apply]
  rfl

local instance monomialTripleBaseChangeOutputPointTower : @IsScalarTower CN R K (tripleChartOutputAlgebra K L M N).toSMul
    (inferInstance : Algebra R K).toSMul (inferInstance : Algebra CN K).toSMul :=
  IsScalarTower.of_algebraMap_eq («R» := CN) (S := R) («A» := K) fun c ↦ by
  change monomialChartPointOfCard K F hF c =
    monomialTripleChartPoint K diagrams sizes (tripleChartOutputFactor K L M N c)
  rw [monomialTripleChartPoint, tripleChartOutputFactor,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.productMap_right_apply]
  rfl

local notation "A" => orderedChartFiberRing K L R
local notation "B" => orderedChartFiberRing K M R
local notation "C" => orderedChartFiberRing K N R
local notation "U" => A ⊗[R] B
local notation "T" => U ⊗[R] C
local notation "A₀" => orderedChartFiberRing K L K
local notation "B₀" => orderedChartFiberRing K M K
local notation "C₀" => orderedChartFiberRing K N K
local notation "U₀" => A₀ ⊗[K] B₀
local notation "T₀" => U₀ ⊗[K] C₀
local notation "F₁" => monomialIsospectralFiberRing K D
local notation "F₂" => monomialIsospectralFiberRing K E
local notation "F₃" => monomialIsospectralFiberRing K F
local notation "V" => F₁ ⊗[K] F₂
local notation "W" => V ⊗[K] F₃

local instance monomialTripleBaseChangeOrderedInputRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance inferInstance inferInstance
local instance monomialTripleBaseChangeOrderedInputAlgebra : Algebra R U :=
  Algebra.TensorProduct.leftAlgebra («R» := R) (S := R) («A» := A) («B» := B)
local instance monomialTripleBaseChangeOrderedTripleRing : CommRing T :=
  @Algebra.TensorProduct.instCommRing R U C inferInstance inferInstance inferInstance inferInstance inferInstance
local instance monomialTripleBaseChangeOrderedTripleAlgebra : Algebra R T :=
  Algebra.TensorProduct.leftAlgebra («R» := R) (S := R) («A» := U) («B» := C)
local instance monomialTripleBaseChangeSpecializedInputRing : CommRing U₀ :=
  @Algebra.TensorProduct.instCommRing K A₀ B₀ inferInstance inferInstance inferInstance inferInstance inferInstance
local instance monomialTripleBaseChangeSpecializedInputAlgebra : Algebra K U₀ :=
  Algebra.TensorProduct.leftAlgebra («R» := K) (S := K) («A» := A₀) («B» := B₀)
local instance monomialTripleBaseChangeSpecializedTripleRing : CommRing T₀ :=
  @Algebra.TensorProduct.instCommRing K U₀ C₀ inferInstance inferInstance inferInstance inferInstance inferInstance
local instance monomialTripleBaseChangeSpecializedTripleAlgebra : Algebra K T₀ :=
  Algebra.TensorProduct.leftAlgebra («R» := K) (S := K) («A» := U₀) («B» := C₀)
local instance monomialTripleBaseChangeFibreInputRing : CommRing V :=
  @Algebra.TensorProduct.instCommRing K F₁ F₂ inferInstance inferInstance inferInstance inferInstance inferInstance
local instance monomialTripleBaseChangeFibreInputAlgebra : Algebra K V :=
  Algebra.TensorProduct.leftAlgebra («R» := K) (S := K) («A» := F₁) («B» := F₂)
local instance monomialTripleBaseChangeFibreTripleRing : CommRing W :=
  @Algebra.TensorProduct.instCommRing K V F₃ inferInstance inferInstance inferInstance inferInstance inferInstance
local instance monomialTripleBaseChangeFibreTripleAlgebra : Algebra K W :=
  Algebra.TensorProduct.leftAlgebra («R» := K) (S := K) («A» := V) («B» := F₃)

local notation "leftCard" => monomialIsospectralFiberRingOfCardEquiv K D hD
local notation "middleCard" => monomialIsospectralFiberRingOfCardEquiv K E hE
local notation "outputCard" => monomialIsospectralFiberRingOfCardEquiv K F hF

/-- The actual ordered chart specialized at its monomial point gives the
three actual isospectral monomial fibres. -/
def monomialOrderedTripleChartBaseChange : K ⊗[R] T ≃ₐ[K] W :=
  (orderedTripleChartCoefficientBaseChange K L M N R K).trans
    (Algebra.TensorProduct.congr (Algebra.TensorProduct.congr leftCard middleCard) outputCard)

local notation "specializeTriple" => monomialOrderedTripleChartBaseChange K D E F hD hE hF
local notation "extendLeft" => orderedChartFiberCoefficientBaseChange K L R K
local notation "extendMiddle" => orderedChartFiberCoefficientBaseChange K M R K
local notation "extendOutput" => orderedChartFiberCoefficientBaseChange K N R K

/-- On pure tensors each factor is specialized by its own monomial point. -/
theorem monomialOrderedTripleChartBaseChange_tmul (k : K) (a : A) (b : B) (c : C) :
    specializeTriple (k ⊗ₜ[R] ((a ⊗ₜ[R] b) ⊗ₜ[R] c)) =
      (leftCard (extendLeft (k ⊗ₜ[R] a)) ⊗ₜ[K] middleCard (extendMiddle (1 ⊗ₜ[R] b))) ⊗ₜ[K]
        outputCard (extendOutput (1 ⊗ₜ[R] c)) :=
  congrArg (Algebra.TensorProduct.congr (Algebra.TensorProduct.congr leftCard middleCard) outputCard)
    (orderedTripleChartCoefficientBaseChange_tmul K L M N R K k a b c)

private def cardLabel {d e : ℕ} (h : d = e) (i : OrderedLabel.{0} e) : OrderedLabel.{0} d :=
  Equiv.ulift.symm (Fin.cast h.symm i.down)

/-- The comparison sends the first chart's variables to their coordinates
in its actual monomial fibre. -/
theorem monomialOrderedTripleChartBaseChange_leftCoordinate (i : OrderedLabel.{0} n) (b : Bool) :
    specializeTriple (1 ⊗ₜ[R] ((orderedChartFiberCoordinate K L R (i, b) ⊗ₜ[R] (1 : B)) ⊗ₜ[R] (1 : C))) =
      (monomialIsospectralFiberCoordinate K D (cardLabel hD i, b) ⊗ₜ[K] (1 : F₂)) ⊗ₜ[K] (1 : F₃) := by
  simp only [monomialOrderedTripleChartBaseChange_tmul, orderedChartFiberCoefficientBaseChange_coordinate,
    one_smul, monomialIsospectralFiberRingOfCardEquiv_coordinate, Algebra.TensorProduct.one_def.symm, map_one]
  rfl

/-- The comparison sends the second chart's variables to their coordinates
in its actual monomial fibre. -/
theorem monomialOrderedTripleChartBaseChange_middleCoordinate (i : OrderedLabel.{0} m) (b : Bool) :
    specializeTriple (1 ⊗ₜ[R] (((1 : A) ⊗ₜ[R] orderedChartFiberCoordinate K M R (i, b)) ⊗ₜ[R] (1 : C))) =
      ((1 : F₁) ⊗ₜ[K] monomialIsospectralFiberCoordinate K E (cardLabel hE i, b)) ⊗ₜ[K] (1 : F₃) := by
  simp only [monomialOrderedTripleChartBaseChange_tmul, orderedChartFiberCoefficientBaseChange_coordinate,
    one_smul, monomialIsospectralFiberRingOfCardEquiv_coordinate, Algebra.TensorProduct.one_def.symm, map_one]
  rfl

/-- The comparison sends the output chart's variables to their coordinates
in its actual monomial fibre. -/
theorem monomialOrderedTripleChartBaseChange_outputCoordinate (i : OrderedLabel.{0} (n + m)) (b : Bool) :
    specializeTriple (1 ⊗ₜ[R] ((1 : U) ⊗ₜ[R] orderedChartFiberCoordinate K N R (i, b))) =
      (1 : V) ⊗ₜ[K] monomialIsospectralFiberCoordinate K F (cardLabel hF i, b) := by
  rw [Algebra.TensorProduct.one_def («R» := R) («A» := A) («B» := B), monomialOrderedTripleChartBaseChange_tmul]
  simp only [orderedChartFiberCoefficientBaseChange_coordinate, one_smul,
    monomialIsospectralFiberRingOfCardEquiv_coordinate, Algebra.TensorProduct.one_def.symm, map_one]
  rfl

variable [Algebra ℚ K] (hn : 0 < n) (hm : 0 < m)

/-- The specialized coordinate equations are the differences between the
same labelled input and output variables in the three monomial fibres. -/
def monomialOrderedTripleFiberEquations (i : Fin (2 * (n + m))) : W :=
  let v := (orderedLabelCoordinateEquivFin (n + m)).symm i
  orderedAppend
      (fun j ↦ (monomialIsospectralFiberCoordinate K D (cardLabel hD j, v.2) ⊗ₜ[K] (1 : F₂)) ⊗ₜ[K] (1 : F₃))
      (fun j ↦ ((1 : F₁) ⊗ₜ[K] monomialIsospectralFiberCoordinate K E (cardLabel hE j, v.2)) ⊗ₜ[K] (1 : F₃)) v.1 -
    (1 : V) ⊗ₜ[K] monomialIsospectralFiberCoordinate K F (cardLabel hF v.1, v.2)

set_option maxHeartbeats 1600000 in
/-- The affine ordered union-graph equations specialize to the stated
coordinate differences in the three actual monomial fibres. -/
theorem monomialOrderedTripleChartBaseChange_equation (i : Fin (2 * (n + m))) :
    specializeTriple (1 ⊗ₜ[R] orderedUnionTripleChartEquation K hn hm (Nat.add_pos_left hn m)
      (isospectralTripleHilbertChart K L M N R hn hm (Nat.add_pos_left hn m)) i) =
    monomialOrderedTripleFiberEquations K D E F hD hE hF i := by
  rw [orderedUnionTripleHilbertChart_equation, monomialOrderedTripleFiberEquations]
  generalize hv : (orderedLabelCoordinateEquivFin (n + m)).symm i = v
  obtain ⟨j, b⟩ := v
  simp only [orderedChartFiberEval, aeval_X]
  change specializeTriple (1 ⊗ₜ[R]
    (orderedChartInputEval K L M R (X (j, b)) ⊗ₜ[R] (1 : C) -
      (1 : U) ⊗ₜ[R] orderedChartFiberCoordinate K N R (j, b))) = _
  rw [TensorProduct.tmul_sub, map_sub, monomialOrderedTripleChartBaseChange_outputCoordinate]
  congr 1
  obtain ⟨j, rfl⟩ := (orderedLabelConsecutiveEquiv.{0} n m).surjective j
  cases j with
  | inl j =>
    cases b <;> simp only [orderedChartInputEval, orderedPointEval, aeval_X, orderedLabelConsecutiveEquiv_inl,
      orderedAppend_castAdd, Bool.false_eq_true, ite_false, ite_true, Algebra.TensorProduct.includeLeft_apply,
      monomialOrderedTripleChartBaseChange_leftCoordinate]
  | inr j =>
    cases b <;> simp only [orderedChartInputEval, orderedPointEval, aeval_X, orderedLabelConsecutiveEquiv_inr,
      orderedAppend_natAdd, Bool.false_eq_true, ite_false, ite_true, Algebra.TensorProduct.includeRight_apply,
      monomialOrderedTripleChartBaseChange_middleCoordinate]

local instance monomialTripleBaseChangeFibreRestrictionAlgebra : Algebra R W := ((algebraMap K W).comp (algebraMap R K)).toAlgebra
local instance monomialTripleBaseChangeFibreRestrictionTower : @IsScalarTower R K W (inferInstance : Algebra R K).toSMul
    (inferInstance : Algebra K W).toSMul (inferInstance : Algebra R W).toSMul :=
  IsScalarTower.of_algebraMap_eq («R» := R) (S := K) («A» := W) fun _ ↦ rfl

local instance monomialTripleBaseChangeCoefficientExtensionTower : @IsScalarTower R K (K ⊗[R] T) (inferInstance : Algebra R K).toSMul
    (inferInstance : Algebra K (K ⊗[R] T)).toSMul (inferInstance : Algebra R (K ⊗[R] T)).toSMul :=
  IsScalarTower.of_algebraMap_eq («R» := R) (S := K) («A» := K ⊗[R] T) fun _ ↦ rfl

local notation "chartEquations" => orderedUnionTripleChartEquation K hn hm (Nat.add_pos_left hn m)
  (isospectralTripleHilbertChart K L M N R hn hm (Nat.add_pos_left hn m))
local notation "fiberEquations" => monomialOrderedTripleFiberEquations K D E F hD hE hF
local notation "pointModule" => ModuleCat.of R K
local notation "restrictToChart" => ModuleCat.restrictScalars (algebraMap R K)

/-- The ordered coordinate Koszul complex tensored at the monomial point
is the Koszul complex on the three actual monomial fibres. -/
def monomialOrderedTripleChartTensorComplexIso : scalarTensorComplex R chartEquations pointModule ≅
    ((restrictToChart).mapHomologicalComplex (ComplexShape.down ℕ)).obj (scalarComplex K fiberEquations) := by
  let e := (Algebra.TensorProduct.comm R T K).trans ((specializeTriple).restrictScalars R)
  refine scalarTensorComplexComparison R K chartEquations fiberEquations e ?_ (Iso.refl _)
  funext i
  change specializeTriple (1 ⊗ₜ[R] chartEquations i) = fiberEquations i
  exact monomialOrderedTripleChartBaseChange_equation K D E F hD hE hF hn hm i

end QtSelection.Geometry.Character
