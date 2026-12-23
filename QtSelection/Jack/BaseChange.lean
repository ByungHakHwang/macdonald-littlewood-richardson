import QtSelection.Jack.Embedding
import QtSelection.Jack.LocalPairing
import QtSelection.Jack.PowerCoordinates

/-!
# Transport of the Macdonald pairing along the Jack path

The coefficients in the power-sum basis are independent of the construction
of that basis. After the substitution into the rational function field of the
deformation, the Macdonald pairing on any locally regular coordinates
agrees with the regular pairing that specializes to the Jack form.
-/

noncomputable section

namespace QtSelection.Jack

open scoped Polynomial
open MvPolynomial (macdonaldGFamily isUnit_det_macdonaldGFamily_fractionRing)
open _root_.QtSelection.Macdonald
open _root_.QtSelection.Macdonald.KernelJet (genericPairing)

/-- Express the generic Macdonald pairing using parameter-independent power-sum coordinates. -/
theorem genericPairing_eq_weightedPairing_coordinates (N d : ℕ) (hd : d ≤ N)
    (x y : TauCeti.symmetricHomogeneousSubmodule (Fin N) QTField d) :
    genericPairing N d x y = weightedPairing (powerSumPartNorm qParameter tParameter)
      ((parameterFreePowerBasis N d hd QTField).equivFun x)
      ((parameterFreePowerBasis N d hd QTField).equivFun y) := by
  let hq : ∀ r : ℕ, 1 - qParameter ^ (r + 1) ≠ 0 := one_sub_qParameter_pow_ne_zero
  let ht : ∀ r : ℕ, 1 - tParameter ^ (r + 1) ≠ 0 := one_sub_tParameter_pow_ne_zero
  let hdet : IsUnit ((TauCeti.msymmBasis (Fin N) QTField d).det
    (macdonaldGFamily (Fin N) qParameter tParameter d)) :=
    isUnit_det_macdonaldGFamily_fractionRing
  have hb : powerSumBasis N d hd qParameter tParameter hq ht hdet =
      parameterFreePowerBasis N d hd QTField := by
    apply DFunLike.ext
    intro rho
    rw [powerSumBasis_apply, parameterFreePowerBasis_apply]
  have hm := macdonaldPairing_eq_weightedPairing_repr N d hd qParameter tParameter hq ht hdet x y
  rw [hb] at hm
  simpa only [genericPairing, qParameter, tParameter, qPolynomial, tPolynomial] using hm

@[simp]
theorem jackFieldMap_deformedQ : jackFieldMap qParameter = deformedQ (RatFunc.X : JackField) := by
  simp [deformedQ]

@[simp]
theorem jackFieldMap_deformedT : jackFieldMap tParameter = deformedT JackField := by
  simp [deformedT]

theorem jackFieldMap_powerSumPartNorm {d : ℕ} (rho : d.Partition) :
    jackFieldMap (powerSumPartNorm qParameter tParameter rho) =
      powerSumPartNorm (deformedQ (RatFunc.X : JackField)) (deformedT JackField) rho := by
  simp only [powerSumPartNorm_eq_multiplicityFactor_mul, map_mul, map_natCast, map_multiset_prod,
    Multiset.map_map, Function.comp_apply, map_div₀, map_sub, map_one, map_pow,
    jackFieldMap_deformedQ, jackFieldMap_deformedT]

/-- The local deformation pairing agrees with the generic Macdonald pairing after embedding
both into the deformation's rational function field. -/
theorem toRatFunc_deformedPairing_eq_jackFieldMap_genericPairing (N d : ℕ) (hd : d ≤ N)
    (x y : TauCeti.symmetricHomogeneousSubmodule (Fin N) QTField d)
    (a b : d.Partition → LocalRing JackField)
    (ha : toRatFunc ∘ a = jackFieldMap ∘ (parameterFreePowerBasis N d hd QTField).equivFun x)
    (hb : toRatFunc ∘ b = jackFieldMap ∘ (parameterFreePowerBasis N d hd QTField).equivFun y) :
    toRatFunc (deformedPairing (RatFunc.X : JackField) d a b) =
      jackFieldMap (genericPairing N d x y) := by
  rw [toRatFunc_deformedPairing, genericPairing_eq_weightedPairing_coordinates N d hd,
    map_weightedPairing, ha, hb]
  have h : jackFieldMap ∘ powerSumPartNorm (d := d) qParameter tParameter =
      powerSumPartNorm (deformedQ (RatFunc.X : JackField)) (deformedT JackField) :=
    funext jackFieldMap_powerSumPartNorm
  rw [h]

end QtSelection.Jack
