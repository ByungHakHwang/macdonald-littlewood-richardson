import QtSelection.Geometry.Character.MonomialTriplePolynomialTorAction
import QtSelection.Geometry.Character.MonomialTripleSignExteriorTraceAllLengths
import QtSelection.Geometry.Character.PolynomialDifferenceWeightedTrace
import QtSelection.Geometry.Character.MonomialMatchingAverage
import QtSelection.Geometry.Character.ChainComplexEulerTrace
import QtSelection.Geometry.Character.KoszulFiniteSupport

/-!
# The character formula in all ordered lengths

The same weighted polynomial Tor comparison computes the character
when a block of labels is empty. The corresponding fibre contributes
its actual degree-zero character.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas Koszul QtSelection.Macdonald

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option quotPrecheck false

attribute [local instance] monomialTripleBaseChangeFibreInputRing monomialTripleBaseChangeFibreInputAlgebra
  monomialTripleBaseChangeFibreTripleRing monomialTripleBaseChangeFibreTripleAlgebra

local notation "π[" g "]" => orderedTripleEquationPerm g

variable (K : Type) [Field K] {n m : ℕ}

local notation "N" => 2 * (n + m)
local notation "G" => OrderedMatchingPerm.{0} n m

variable (D E L : YoungDiagram) (hD : D.card = n) (hE : E.card = m) (hL : L.card = n + m)

local notation "F₁" => monomialIsospectralFiberRing K D
local notation "F₂" => monomialIsospectralFiberRing K E
local notation "F₃" => monomialIsospectralFiberRing K L
local notation "V" => F₁ ⊗[K] F₂
local notation "W" => V ⊗[K] F₃
local notation "A" => OrderedLabel.{0} D.card
local notation "B" => OrderedLabel.{0} E.card
local notation "I" => (A ⊕ B) ⊕ (A ⊕ B)
local notation "j" => monomialTripleConsecutiveLabelEquiv D E L hD hE hL
local notation "p₁[" g "]" => (monomialLabelOfCardEquiv D hD).permCongr (Prod.fst g)
local notation "p₂[" g "]" => (monomialLabelOfCardEquiv E hE).permCongr (Prod.snd g)
local notation "a" => monomialOrderedInputEvaluationCoordinates K D E hD hE
local notation "b" => monomialOrderedOutputEvaluationCoordinates (n := n) (m := m) K L hL
local notation "Cplx" => polynomialDifferenceComplex K V F₃ a b
local notation "w[" g "]" => ((Fintype.card G : K)⁻¹ * orderedMatchingBlockSign K g)

variable (s t : Kˣ)

local notation "u[" g "]" => monomialTriplePolynomialTorAction K D E L hD hE hL s t g
local notation "σ[" g "]" => monomialTriplePolynomialEquiv K s t g
local notation "ψA[" g "]" => monomialTriplePolynomialInputEquiv K s t g D E hD hE
local notation "ψB[" g "]" => monomialTriplePolynomialOutputEquiv K s t g L hL
local notation "axisWeights" => (fun i ↦ (monomialTriplePolynomialAxisWeight K (n := n) (m := m) s t i : K))
local notation "U[" g "]" => polynomialDifferenceWeightedChain K V F₃ a b σ[g] ψA[g] ψB[g] π[g] axisWeights
  (monomialTriplePolynomialEquiv_X K s t g)
  (monomialTriplePolynomialInputEquiv_eval K s t g D E hD hE)
  (monomialTriplePolynomialOutputEquiv_eval K s t g L hL)

/-- Alternating block-sign trace on the native polynomial Tor of the
actual ordered fibres, for any pair of lengths. -/
def monomialPolynomialTorEulerTraceAllLengths : K :=
  ∑ d ∈ Finset.range (N + 1), (-1 : K) ^ d * ∑ g : G,
    w[g] * LinearMap.trace K _ ((u[g]) d).hom

private theorem monomialTripleFibreTensor_finite : Module.Finite K W := by
  let : Module.Finite K F₁ := monomialIsospectralFiberRing_finite_allLengths K D
  let : Module.Finite K F₂ := monomialIsospectralFiberRing_finite_allLengths K E
  let : Module.Finite K F₃ := monomialIsospectralFiberRing_finite_allLengths K L
  let : Module.Finite K V := inferInstance
  infer_instance

/-- The polynomial Tor character is the alternating term character of
the actual coordinate-difference complex in every length. -/
theorem monomialPolynomialTorEulerTraceAllLengths_eq_termAverage :
    monomialPolynomialTorEulerTraceAllLengths K D E L hD hE hL s t =
      ∑ d ∈ Finset.range (N + 1), (-1 : K) ^ d * ∑ g : G,
        w[g] * LinearMap.trace K ((Cplx).X d) ((U[g]).f d).hom := by
  let : Module.Finite K W := monomialTripleFibreTensor_finite K D E L
  let : ∀ d, FiniteDimensional K ((Cplx).X d) := fun d ↦
    finite_scalarComplex_term W K (polynomialCoordinateDifferences K V F₃ a b) d
  have hEuler := chainComplex_weighted_alternating_trace_eq_homology (Cplx)
    (fun g : G ↦ U[g]) (fun g : G ↦ w[g]) N
    (scalarComplex_top_d W K (polynomialCoordinateDifferences K V F₃ a b))
  refine Eq.trans ?_ hEuler.symm
  unfold monomialPolynomialTorEulerTraceAllLengths
  refine Finset.sum_congr rfl fun d _ ↦ congrArg (((-1 : K) ^ d) * ·) ?_
  refine Finset.sum_congr rfl fun g _ ↦ congrArg (w[g] * ·) ?_
  exact trace_polynomialEvaluationsTorAction_eq_weighted_homology K V F₃ a b σ[g] ψA[g] ψB[g] π[g] axisWeights
    (monomialTriplePolynomialEquiv_X K s t g)
    (monomialTriplePolynomialInputEquiv_eval K s t g D E hD hE)
    (monomialTriplePolynomialOutputEquiv_eval K s t g L hL) d

local notation "op[" X "," g "]" => (monomialFiberWeightedAlgHomAllLengths K X s t g).toLinearMap
local notation "χ[" g "," k "]" =>
  monomialFiberWeightedTraceAllLengths K D s t g *
    monomialFiberWeightedTraceAllLengths K E s t k *
      monomialFiberWeightedTraceAllLengths K L s t ((j).permCongr (Equiv.Perm.sumCongr g k))

private theorem allLengthCoefficientOperator (g : G) :
    (Algebra.TensorProduct.congr ψA[g] ψB[g]).toAlgHom.toLinearMap =
      TensorProduct.map (TensorProduct.map op[D,p₁[g]] op[E,p₂[g]])
        op[L,(j).permCongr (Equiv.Perm.sumCongr p₁[g] p₂[g])] := by
  rw [monomialTriplePolynomialCoefficients_eq_relabel_scale K s t g D E L hD hE hL]
  have hPerm := monomialTripleConsecutiveLabelEquiv_permCongr D E hD hE L hL g
  change (j).permCongr (Equiv.Perm.sumCongr p₁[g] p₂[g]) =
    (monomialLabelOfCardEquiv L hL).permCongr (orderedTripleLabelBlock g) at hPerm
  rw [hPerm]
  apply TensorProduct.ext'
  intro p z
  induction p using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, monomialTripleChartFibreScale,
      monomialTripleChartFibreRelabel, Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul,
      monomialFiberWeightedAlgHomAllLengths]
  | add p q hp hq =>
    simp only [TensorProduct.add_tmul, map_add, hp, hq]

private theorem allLengthCoefficientTrace (g : G) :
    LinearMap.trace K W (Algebra.TensorProduct.congr ψA[g] ψB[g]).toAlgHom.toLinearMap =
      χ[p₁[g],p₂[g]] := by
  let : Module.Finite K F₁ := monomialIsospectralFiberRing_finite_allLengths K D
  let : Module.Finite K F₂ := monomialIsospectralFiberRing_finite_allLengths K E
  let : Module.Finite K F₃ := monomialIsospectralFiberRing_finite_allLengths K L
  let : AddCommGroup V := @TensorProduct.addCommGroup K _ F₁ F₂ _ _ _ _
  let : Module.Finite K V := inferInstance
  rw [allLengthCoefficientOperator K D E L hD hE hL s t g]
  rw [@LinearMap.trace_tensorProduct' K _ V _ _ F₃ _ _ _ _ _ _,
    @LinearMap.trace_tensorProduct' K _ F₁ _ _ F₂ _ _ _ _ _ _]
  rfl

local notation "θ[" π "," r "]" => LinearMap.trace K (⋀[K]^r (I → K))
  (exteriorPower.map r (permutationCoordinateMap π (s : K) (t : K)))
local notation "extTrace[" g "," k "," r "]" => θ[(Equiv.Perm.sumCongr g k)⁻¹,r]

private theorem allLengthAlternatingTermTrace (g : G) :
    (∑ d ∈ Finset.range (N + 1), (-1 : K) ^ d * LinearMap.trace K ((Cplx).X d) ((U[g]).f d).hom) =
      ∑ d ∈ Finset.range (N + 1), (-1 : K) ^ d * (χ[p₁[g],p₂[g]] * extTrace[p₁[g],p₂[g],d]) := by
  let : Module.Finite K W := monomialTripleFibreTensor_finite K D E L
  have hMatrix : polynomialDifferenceWeightedMatrix π[g] axisWeights =
      monomialTripleFibreScaleMatrix K s t * ((orderedTripleChartKoszulPerm g)⁻¹).permMatrix K :=
    monomialTriplePolynomialWeightedMatrix_eq K s t g
  have hCard : Fintype.card I = N := by
    simp only [Fintype.card_sum, OrderedLabel, Fintype.card_ulift, Fintype.card_fin, hD, hE, two_mul]
  have hExt := alternating_exteriorTrace_monomialTripleMatrix D E hD hE K s t g
  rw [hCard] at hExt
  simp_rw [trace_polynomialDifferenceWeightedChain K V F₃ a b σ[g] ψA[g] ψB[g] π[g] axisWeights,
    hMatrix, allLengthCoefficientTrace K D E L hD hE hL s t g,
    mul_left_comm ((-1 : K) ^ _) (χ[p₁[g],p₂[g]]), ← Finset.mul_sum]
  exact congrArg (χ[p₁[g],p₂[g]] * ·) hExt

theorem monomialPolynomialTorEulerTraceAllLengths_eq_signExteriorTrace :
    monomialPolynomialTorEulerTraceAllLengths K D E L hD hE hL s t =
      monomialTripleSignExteriorTraceAllLengths K D E L j s t := by
  rw [monomialPolynomialTorEulerTraceAllLengths_eq_termAverage]
  trans (∑ d ∈ Finset.range (N + 1), (-1 : K) ^ d * ∑ g : G,
    w[g] * (χ[p₁[g],p₂[g]] * extTrace[p₁[g],p₂[g],d]))
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range (N + 1))]
    exact Finset.sum_congr rfl fun g _ ↦ by
      simp only [mul_left_comm ((-1 : K) ^ _) (w[g]), ← Finset.mul_sum]
      exact congrArg (w[g] * ·) (allLengthAlternatingTermTrace K D E L hD hE hL s t g)
  · rw [monomialMatchingTermAverage_transport D E hD hE K (fun g k r ↦ χ[g,k] * extTrace[g,k,r])]
    unfold monomialTripleSignExteriorTraceAllLengths
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    apply Finset.sum_congr rfl
    intro k _
    let p := Equiv.Perm.sumCongr g k
    let ε : K := ↑(permutationSign (k := K) (MonoidHom.id (Equiv.Perm (A ⊕ B))) p)
    have hAlt : (∑ r ∈ Finset.range (Fintype.card I + 1), (-1 : K) ^ r * θ[p⁻¹,r]) =
        ∑ r ∈ Finset.range (Fintype.card I + 1), (-1 : K) ^ r * θ[p,r] := by
      rw [alternating_exteriorTrace_permutation, alternating_exteriorTrace_permutation]
      simp only [Equiv.Perm.parts_partition, Equiv.Perm.cycleType_inv, Equiv.Perm.support_inv]
    change ε * (∑ r ∈ Finset.range (Fintype.card I + 1), (-1 : K) ^ r * (χ[g,k] * θ[p⁻¹,r])) =
      χ[g,k] * ε * (∑ r ∈ Finset.range (Fintype.card I + 1), (-1 : K) ^ r * θ[p,r])
    simp_rw [mul_left_comm ((-1 : K) ^ _) (χ[g,k]), ← Finset.mul_sum]
    rw [hAlt]
    ring

variable [CharZero K] [IsAlgClosed K]
variable (ev : QTField →+* K)
variable (hFlatD : ∀ hd : 0 < D.card, Flat (isospectralToHilbert K hd))
variable (hFlatE : ∀ hd : 0 < E.card, Flat (isospectralToHilbert K hd))
variable (hFlatL : ∀ hd : 0 < L.card, Flat (isospectralToHilbert K hd))

local notation "qUnit" => Units.map (RingHom.toMonoidHom ev) (Units.mk0 qParameter qParameter_ne_zero)
local notation "tUnit" => Units.map (RingHom.toMonoidHom ev) (Units.mk0 tParameter tParameter_ne_zero)

include hFlatD hFlatE hFlatL in
/-- The literal polynomial Tor character equals the normalized Macdonald
structure coefficient, including both possible empty inputs. -/
theorem monomialPolynomialTorEulerTraceAllLengths_eq_mapped_structureCoeff :
    monomialPolynomialTorEulerTraceAllLengths K D E L hD hE hL qUnit (tUnit)⁻¹ =
      ev ((-1 : QTField) ^ (D.card + E.card) * (tParameter⁻¹) ^
        (D.card + E.card + diagramNStatistic D + diagramNStatistic E + diagramNStatistic L) *
          diagramLowerProduct D * diagramLowerProduct E * diagramUpperProduct L *
            stableStructureCoeff D E L) := by
  rw [monomialPolynomialTorEulerTraceAllLengths_eq_signExteriorTrace]
  exact monomialTripleSignExteriorTraceAllLengths_eq_mapped_structureCoeff_of_flat K D E L j ev
    (by omega) qUnit (tUnit)⁻¹ rfl (by simp [map_inv₀]) hFlatD hFlatE hFlatL

end QtSelection.Geometry.Character
