import QtSelection.Algebra.TensorProductSemiconj
import QtSelection.Geometry.Character.MonomialTripleCoordinateTrace
import QtSelection.Geometry.Character.MonomialMatchingPointData
import QtSelection.Geometry.Character.OrderedMatchingPointTor
import QtSelection.Geometry.Character.PointKoszulWeightedChain

/-!
# Specialization of the actual ordered triple Koszul actions
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable Punctual Replication Koszul

set_option maxRecDepth 3000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option maxSynthPendingDepth 4
set_option quotPrecheck false
set_option maxHeartbeats 350000

attribute [local instance] tripleChartLeftAlgebra tripleChartMiddleAlgebra tripleChartOutputAlgebra
attribute [local instance] tripleChartLeft_isScalarTower tripleChartMiddle_isScalarTower tripleChartOutput_isScalarTower
attribute [local instance] monomialTripleBaseChangeHilbertInputRing monomialTripleBaseChangeHilbertInputAlgebra
  monomialTripleBaseChangeHilbertTripleRing monomialTripleBaseChangeHilbertTripleAlgebra
  monomialTripleBaseChangePointAlgebra monomialTripleBaseChangeLeftPointAlgebra monomialTripleBaseChangeMiddlePointAlgebra
  monomialTripleBaseChangeOutputPointAlgebra monomialTripleBaseChangeLeftPointTower monomialTripleBaseChangeMiddlePointTower
  monomialTripleBaseChangeOutputPointTower monomialTripleBaseChangeOrderedInputRing monomialTripleBaseChangeOrderedInputAlgebra
  monomialTripleBaseChangeOrderedTripleRing monomialTripleBaseChangeOrderedTripleAlgebra
  monomialTripleBaseChangeSpecializedInputRing monomialTripleBaseChangeSpecializedInputAlgebra
  monomialTripleBaseChangeSpecializedTripleRing monomialTripleBaseChangeSpecializedTripleAlgebra
  monomialTripleBaseChangeFibreInputRing monomialTripleBaseChangeFibreInputAlgebra
  monomialTripleBaseChangeFibreTripleRing monomialTripleBaseChangeFibreTripleAlgebra

local notation "perm[" g "]" => orderedTripleChartKoszulPerm g

variable (K : Type) [Field K] {n m : ℕ} (D E F : YoungDiagram)
  (hD : D.card = n) (hE : E.card = m) (hF : F.card = n + m)

local notation "L" => monomialFerrersIndexOfCard D hD
local notation "M" => monomialFerrersIndexOfCard E hE
local notation "N" => monomialFerrersIndexOfCard F hF
local notation "R" => TripleChartRing K L M N
local notation "A" => orderedChartFiberRing K L R
local notation "B" => orderedChartFiberRing K M R
local notation "C" => orderedChartFiberRing K N R
local notation "T" => (A ⊗[R] B) ⊗[R] C
local notation "F₁" => monomialIsospectralFiberRing K D
local notation "F₂" => monomialIsospectralFiberRing K E
local notation "F₃" => monomialIsospectralFiberRing K F
local notation "W" => (F₁ ⊗[K] F₂) ⊗[K] F₃
local notation "ext" => monomialOrderedTripleChartBaseChange K D E F hD hE hF

local notation "b" => monomialOrderedTripleFiberEquations K D E F hD hE hF
local notation "ι" => KoszulFin.{0} (2 * (n + m))
local notation "ρ[" g "]" => monomialTripleChartFibreRelabel K D E F hD hE hF g

attribute [local instance] monomialTripleBaseChangeFibreRestrictionAlgebra
  monomialTripleBaseChangeFibreRestrictionTower monomialTripleBaseChangeCoefficientExtensionTower

variable [CharZero K] (hn : 0 < n) (hm : 0 < m)

local notation "hp" => Nat.add_pos_left hn m
local notation "a" => orderedUnionTripleChartEquation K hn hm hp (isospectralTripleHilbertChart K L M N R hn hm hp)
local notation "G" => OrderedMatchingPerm.{0} n m
local notation "j" => monomialOrderedTripleChartTensorComplexIso K D E F hD hE hF hn hm
local notation "res" => ModuleCat.restrictScalars (algebraMap R K)
local notation "shape" => ComplexShape.down ℕ
include hn hm in
private theorem fibreRelabel_equation (g : G) (i : ι) :
    ρ[g] (finEquations b i) = finEquations b (perm[g] i) := by
  change ρ[g] (b i.down) = b ((perm[g] i).down)
  have h := orderedTripleChartRelabel_finEquations K L M N R hn hm hp g i
  change orderedTripleChartRelabel K L M N R hn hm hp g (a i.down) = a ((perm[g] i).down) at h
  rw [← monomialOrderedTripleChartBaseChange_equation K D E F hD hE hF hn hm i.down,
    ← monomialOrderedTripleChartBaseChange_relabel K D E F hD hE hF hn hm g,
    h,
    monomialOrderedTripleChartBaseChange_equation K D E F hD hE hF hn hm]

/-- The actual coordinate Koszul relabelling at the monomial triple. -/
def monomialTripleFibreKoszulRelabel (g : G) : scalarComplex K b ⟶ scalarComplex K b :=
  scalarComplexRelabel K b ρ[g] (perm[g]) (fibreRelabel_equation K D E F hD hE hF hn hm g)

local notation "e" => AlgEquiv.trans (Algebra.TensorProduct.comm R T K) ((ext).restrictScalars R)

private theorem e_equations : e ∘ (algebraMap T (T ⊗[R] K) ∘ a) = b := by
  funext i
  exact monomialOrderedTripleChartBaseChange_equation K D E F hD hE hF hn hm i

set_option maxHeartbeats 700000 in
/-- The point Koszul comparison carries the actual label action to the
native label action on the three monomial fibres. -/
theorem monomialOrderedTripleChartTensorComplexIso_relabel (g : G) :
    orderedTriplePointKoszulRelabel K L M N R hn hm hp g ≫ (j).hom =
      (j).hom ≫ ((res).mapHomologicalComplex shape).map (monomialTripleFibreKoszulRelabel K D E F hD hE hF hn hm g) := by
  let φ := (orderedTripleChartRelabel K L M N R hn hm hp g).toAlgHom
  let f : T ⊗[R] K →ₐ[R] W := AlgEquiv.toAlgHom e
  have he : Function.Semiconj f (scalarBaseChangeRelabel R K φ) ((ρ[g]).restrictScalars R) := by
    refine Algebra.semiconj_of_tmul f (scalarBaseChangeRelabel R K φ) ((ρ[g]).restrictScalars R) fun t k ↦ ?_
    rw [show scalarBaseChangeRelabel R K φ (t ⊗ₜ[R] k) = φ t ⊗ₜ[R] k from Algebra.TensorProduct.map_tmul ..]
    exact monomialOrderedTripleChartBaseChange_relabel K D E F hD hE hF hn hm g k t
  have hLabel := fibreRelabel_equation K D E F hD hE hF hn hm g
  exact scalarTensorComplexComparison_relabel R K a b e
    (e_equations K D E F hD hE hF hn hm) (Iso.refl _) (perm[g]) φ ρ[g]
    (orderedTripleChartRelabel_finEquations K L M N R hn hm hp g) hLabel he
    (monomialTripleFibreKoszulRelabel K D E F hD hE hF hn hm g) (by simp [monomialTripleFibreKoszulRelabel])

omit [CharZero K] in
private theorem e_scalars (k : K) : e ((1 : T) ⊗ₜ[R] k) = algebraMap K W k := by
  change ext (k ⊗ₜ[R] (1 : T)) = _
  exact (ext).commutes k

local notation "specialize" => AlgHom.comp (AlgEquiv.toAlgHom e) (IsScalarTower.toAlgHom R T (T ⊗[R] K))

local instance monomialTripleKoszulPointTower : @IsScalarTower K R K (inferInstance : Algebra K R).toSMul
    (inferInstance : Algebra R K).toSMul (inferInstance : Algebra K K).toSMul :=
  monomialTripleChartPoint_isScalarTower K D E F hD hE hF

omit [CharZero K] in
private theorem specialize_base_scalars (k : K) :
    specialize (algebraMap R T (algebraMap K R k)) = algebraMap K W k := by
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R K W, ← IsScalarTower.algebraMap_apply K R K,
    Algebra.algebraMap_self_apply]

local notation "weights[" s "," t "]" => monomialTripleFibreScaleMatrix K (n := n) (m := m) s t
local notation "chartWeights[" s "," t "]" => (weights[s,t]).map ((algebraMap R T).comp (algebraMap K R))
local notation "tor[" s "," t "]" => monomialTripleChartFibreScale K D E F s t

private theorem diagonal_eq_toLin {I S S' : Type} [CommRing S] [CommRing S'] [Fintype I] [DecidableEq I]
    (f : S →+* S') (v : I → S) (w : I → S') (h : ∀ i, w i = f (v i)) :
    (LinearMap.pi fun i ↦ w i • (LinearMap.proj i : (I → S') →ₗ[S'] S')) =
      Matrix.toLin (Pi.basisFun S' I) (Pi.basisFun S' I) ((Matrix.diagonal v).map f) := by
  refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
  rw [Matrix.diagonal_map (map_zero f), Matrix.toLin_eq_toLin', Matrix.toLin'_apply]
  simp [Matrix.mulVec_diagonal, h]

omit [CharZero K] in
private theorem orderedTripleDiagonal_isMatrix (s t : Kˣ) :
    orderedTripleChartDiagonalScale K L M N R s t =
      Matrix.toLin (Pi.basisFun T ι) (Pi.basisFun T ι) (chartWeights[s,t]) := by
  have h (axis : Bool) : algebraMap R T (CycleForm.pencilWeights (algebraMap K R s) (algebraMap K R t) axis) =
      (algebraMap R T).comp (algebraMap K R) (CycleForm.pencilWeights (s : K) (t : K) axis) := by
    cases axis <;> rfl
  exact diagonal_eq_toLin ((algebraMap R T).comp (algebraMap K R)) _ _ fun i ↦ h _

omit [CharZero K] in
private theorem chartWeights_specialize (s t : Kˣ) :
    (chartWeights[s,t]).map specialize = (weights[s,t]).map (algebraMap K W) := by
  ext i k
  exact specialize_base_scalars K D E F hD hE hF ((weights[s,t]) i k)

local notation "σ[" s "," t "]" => tripleChartScale K L M N s t
local notation "h₁[" s "," t "]" => tripleChartScale_algebraMap_left K L M N s t
local notation "h₂[" s "," t "]" => tripleChartScale_algebraMap_middle K L M N s t
local notation "h₃[" s "," t "]" => tripleChartScale_algebraMap_output K L M N s t
local notation "hPoint[" s "," t "]" => monomialTripleChartPoint_eval_scale K s t D E F hD hE hF
local notation "τ[" s "," t "]" => orderedTripleChartScaleEquiv K R s t σ[s,t] L M N h₁[s,t] h₂[s,t] h₃[s,t]

omit [CharZero K] in
private theorem specialize_scale (s t : Kˣ) : Function.Semiconj specialize τ[s,t] tor[s,t] := by
  intro x
  exact monomialOrderedTripleChartBaseChange_scale K D E F hD hE hF s t (σ[s,t]).toRingHom
    h₁[s,t] h₂[s,t] h₃[s,t] hPoint[s,t] 1 x

private theorem chartScaleMatrix_covector (s t : Kˣ) :
    (coordinateCovector (finEquations a)).comp
      (Matrix.toLin (Pi.basisFun T ι) (Pi.basisFun T ι) (chartWeights[s,t])) =
      coordinateCovector (finEquations (τ[s,t] ∘ a)) := by
  rw [← orderedTripleDiagonal_isMatrix K D E F hD hE hF s t]
  exact orderedTripleChartDiagonalScale_covector K L M N R hn hm hp s t σ[s,t] h₁[s,t] h₂[s,t] h₃[s,t]

include hn hm in
private theorem fibreScaleMatrix_covector (s t : Kˣ) :
    (coordinateCovector (finEquations b)).comp
      (Matrix.toLin (Pi.basisFun W ι) (Pi.basisFun W ι) ((weights[s,t]).map (algebraMap K W))) =
      coordinateCovector (finEquations (tor[s,t] ∘ b)) := by
  rw [← chartWeights_specialize K D E F hD hE hF s t]
  exact pointKoszul_covector_specialize R K T W a b e (e_equations K D E F hD hE hF hn hm)
    τ[s,t] ((tor[s,t]).restrictScalars R) (specialize_scale K D E F hD hE hF s t)
    (chartWeights[s,t]) (chartScaleMatrix_covector K D E F hD hE hF hn hm s t)

/-- The native torus action on the monomial triple fibre complex. -/
def monomialTripleFibreKoszulScale (s t : Kˣ) : scalarComplex K b ⟶ scalarComplex K b :=
  scalarComplexCoefficientMatrixEnd K W b tor[s,t] weights[s,t]
    (fibreScaleMatrix_covector K D E F hD hE hF hn hm s t)

local instance monomialTripleKoszulNoetherian : IsNoetherianRing R := tripleChartRing_isNoetherian K L M N
local instance monomialTripleKoszulNontrivial : Nontrivial R := monomialTripleChartRing_nontrivial K D E F hD hE hF

variable [IsAlgClosed K] [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
  [Flat (isospectralToHilbert K (Nat.add_pos_left hn m))]

set_option maxHeartbeats 950000 in
/-- The point Koszul comparison carries the actual moving-base torus to
the native torus and the two scalar coordinate weights on the monomial fibres. -/
theorem monomialOrderedTripleChartTensorComplexIso_scale
    (hOpen : IsOpenImmersion (hilbertChartTriple K L M N R hn hm hp)) (s t : Kˣ) :
    orderedTriplePointKoszulScale K L M N R hn hm hp s t σ[s,t] h₁[s,t] h₂[s,t] h₃[s,t] hOpen hPoint[s,t] ≫ (j).hom =
      (j).hom ≫ ((res).mapHomologicalComplex shape).map (monomialTripleFibreKoszulScale K D E F hD hE hF hn hm s t) := by
  let hBase := orderedTripleChartScaleEquiv_comp_algebraMap K L M N R s t σ[s,t] h₁[s,t] h₂[s,t] h₃[s,t]
  let φ := scalarComplexAutomorphism (σ[s,t]).toRingEquiv τ[s,t] hBase a
    (Matrix.toLin (Pi.basisFun T ι) (Pi.basisFun T ι) (chartWeights[s,t]))
    (chartScaleMatrix_covector K D E F hD hE hF hn hm s t)
  let P := orderedUnionTripleHilbertChartProjectiveResolution K L M N R hn hm hp hOpen
  have hφ : scalarComplexAutomorphism (σ[s,t]).toRingEquiv τ[s,t] hBase a
      (orderedTripleChartDiagonalScale K L M N R s t)
      (orderedTripleChartDiagonalScale_covector K L M N R hn hm hp s t σ[s,t] h₁[s,t] h₂[s,t] h₃[s,t]) = φ := by
    congr 1
    exact orderedTripleDiagonal_isMatrix K D E F hD hE hF s t
  change pointTensorResolutionAction K (σ[s,t]).toRingEquiv hPoint[s,t] P _ ≫ (j).hom = _
  rw [hφ]
  exact scalarTensorComplexComparison_weighted_chain R K T W a b e
    (e_equations K D E F hD hE hF hn hm) (e_scalars K D E F hD hE hF)
    (σ[s,t]).toRingEquiv τ[s,t] hBase hPoint[s,t] tor[s,t] (specialize_scale K D E F hD hE hF s t)
    (chartWeights[s,t]) (weights[s,t]) (chartWeights_specialize K D E F hD hE hF s t)
    (chartScaleMatrix_covector K D E F hD hE hF hn hm s t)
    (fibreScaleMatrix_covector K D E F hD hE hF hn hm s t)

/-- The actual relabelling followed by the torus agrees with the associated
endomorphism of the native monomial fibre complex. -/
theorem monomialOrderedTripleChartTensorComplexIso_relabel_scale
    (hOpen : IsOpenImmersion (hilbertChartTriple K L M N R hn hm hp)) (s t : Kˣ) (g : G) :
    (orderedTriplePointKoszulRelabel K L M N R hn hm hp g ≫
      orderedTriplePointKoszulScale K L M N R hn hm hp s t σ[s,t] h₁[s,t] h₂[s,t] h₃[s,t] hOpen hPoint[s,t]) ≫ (j).hom =
      (j).hom ≫ ((res).mapHomologicalComplex shape).map
        (monomialTripleFibreKoszulRelabel K D E F hD hE hF hn hm g ≫
          monomialTripleFibreKoszulScale K D E F hD hE hF hn hm s t) := by
  rw [Category.assoc, monomialOrderedTripleChartTensorComplexIso_scale K D E F hD hE hF hn hm hOpen,
    ← Category.assoc, monomialOrderedTripleChartTensorComplexIso_relabel K D E F hD hE hF hn hm,
    Category.assoc, Functor.map_comp]

end QtSelection.Geometry.Character
