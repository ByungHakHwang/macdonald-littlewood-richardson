import QtSelection.Geometry.Column.TanisakiOrbitFiberRelabel
import QtSelection.Geometry.Column.TanisakiOrbitFamilyRank
import QtSelection.Geometry.Column.TanisakiOrbitFunctionTrace
import QtSelection.Geometry.Column.PolynomialFiberTrace
import QtSelection.Geometry.Column.PolynomialFiniteOrderTrace

/-!
# Trace of the coalesced orbit fibre

Label permutations act on the finite free polynomial family with finite
order. Their traces at parameters zero and one agree, and the fibre at
one is the function algebra of the distinct row assignments.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas

variable (K : Type u) [Field K] (μ : YoungDiagram) {H : ℕ} (z : Fin H → K)

local notation "Orbit" => TanisakiOrbit μ H
local notation "A" => tanisakiOrbitFamily K μ z
local notation "I" => tanisakiOrbitSpecialFiberIdeal K μ z
local notation "F" => tanisakiOrbitSpecialFiber K μ z

local instance : IsScalarTower K (Polynomial K) A :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

theorem trace_tanisakiOrbitSpecialFiberRelabel_eq_orbit [CharZero K]
    (hz : Function.Injective z) (σ : Equiv.Perm (OrderedLabel.{u} μ.card)) :
    LinearMap.trace K F (tanisakiOrbitSpecialFiberRelabel K μ z σ).toLinearMap =
      LinearMap.trace K (Orbit → K) (tanisakiOrbitFunctionsRelabel K μ (H := H) σ) := by
  let f := tanisakiOrbitFamilyLabelRepresentation K μ z σ
  let J := tanisakiOrbitParameterIdeal K μ z 1
  let g := tanisakiOrbitFiberRelabel K μ z σ J (Polynomial.X - Polynomial.C 1)
    (tanisakiOrbitParameterIdeal_eq_span K μ z 1)
  have hzero := trace_polynomialFiber_of_commutes (0 : K) I
    (tanisakiOrbitParameterIdeal_zero K μ z).symm f
    (tanisakiOrbitSpecialFiberRelabel K μ z σ).toLinearMap (fun _ ↦ rfl)
  have hone := trace_polynomialFiber_of_commutes (1 : K) J rfl f g.toLinearMap (fun _ ↦ rfl)
  have hpow : f ^ orderOf σ = 1 := by
    change (tanisakiOrbitFamilyLabelRepresentation K μ z σ) ^ orderOf σ = 1
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have heval := eval_polynomial_trace_eq_of_pow_eq_one f (orderOf_pos σ) hpow (0 : K) 1
  let e := (tanisakiOrbitFiberEvalOneEquiv K μ z hz).toLinearEquiv
  have heval_conj (x : A ⧸ J) :
      e (g.toLinearMap x) = tanisakiOrbitFunctionsRelabel K μ (H := H) σ (e x) := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    funext a
    change tanisakiOrbitFiberEvalOneEquiv K μ z hz
      (g (Ideal.Quotient.mk J p)) a =
      tanisakiOrbitFunctionsRelabel K μ (H := H) σ
        (tanisakiOrbitFiberEvalOneEquiv K μ z hz (Ideal.Quotient.mk J p)) a
    simp only [g, tanisakiOrbitFiberRelabel_mk, tanisakiOrbitFunctionsRelabel_apply]
    change ((tanisakiOrbitFamilyRelabel K μ z σ p).val a).eval 1 =
      (p.val (tanisakiOrbitRelabel μ σ.symm a)).eval 1
    rw [tanisakiOrbitFamilyRelabel_apply]
  have he : e.conj g.toLinearMap = tanisakiOrbitFunctionsRelabel K μ (H := H) σ := by
    apply LinearMap.ext
    intro b
    change e (g.toLinearMap (e.symm b)) = _
    rw [heval_conj, e.apply_symm_apply]
  rw [hzero, heval, ← hone, ← LinearMap.trace_conj' g.toLinearMap e, he]

end QtSelection.Geometry.Column
