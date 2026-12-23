import QtSelection.Geometry.Column.TanisakiRelabel
import QtSelection.Geometry.Column.TanisakiOrbitCount
import QtSelection.Geometry.Column.TanisakiOrbitSpecialization
import QtSelection.Geometry.Column.TanisakiOrbitTrace

/-!
# The equivariant Tanisaki quotient comparison

Garsia–Procesi branching bounds the quotient dimension from above by the
row-assignment count. The coalesced orbit family has dimension equal to
that count and receives a surjection from the Tanisaki quotient.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas

variable (K : Type u) [Field K] (μ : YoungDiagram) {H : ℕ} (z : Fin H → K)

private abbrev comparisonOrbit := TanisakiOrbit.{u} μ H
private abbrev comparisonFiber := tanisakiOrbitSpecialFiber.{u, u} K μ z

local notation "Orbit" => comparisonOrbit μ (H := H)
local notation "F" => comparisonFiber K μ z
local notation "Q" => tanisakiQuotient K μ

/-- The Tanisaki quotient is the coalesced fibre of the row-assignment family. -/
def tanisakiQuotientOrbitSpecialFiberEquiv (hH : μ.colLen 0 ≤ H) (hz : Function.Injective z) :
    Q ≃ₐ[K] F := by
  let f := tanisakiQuotientToOrbitSpecialFiber K μ z hH
  have hsurj : Function.Surjective f := tanisakiQuotientToOrbitSpecialFiber_surjective K μ z hH
  let _ : Module.Finite K F := Module.Finite.of_surjective f.toLinearMap hsurj
  have hdim : Module.finrank K Q = Module.finrank K F := by
    apply le_antisymm
    · rw [finrank_tanisakiOrbitSpecialFiber K μ z hz]
      exact tanisakiQuotient_finrank_le_card_orbit μ H K hH
    · exact LinearMap.finrank_le_finrank_of_surjective (f := f.toLinearMap) hsurj
  exact AlgEquiv.ofBijective f ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := f.toLinearMap)).mpr hsurj, hsurj⟩

private theorem tanisakiQuotientToOrbitSpecialFiber_comp_relabel (hH : μ.colLen 0 ≤ H)
    (σ : Equiv.Perm (OrderedLabel.{u} μ.card)) :
    (tanisakiQuotientToOrbitSpecialFiber K μ z hH).comp (tanisakiQuotientRelabel K μ σ) =
      (tanisakiOrbitSpecialFiberRelabel K μ z σ).comp (tanisakiQuotientToOrbitSpecialFiber K μ z hH) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  let f : OrderedLabel.{u} μ.card → F := fun j ↦ Ideal.Quotient.mk
    (tanisakiOrbitSpecialFiberIdeal K μ z) (tanisakiOrbitFamilyCoordinate K μ z j)
  change MvPolynomial.aeval f (MvPolynomial.rename σ (MvPolynomial.X i)) =
    tanisakiOrbitSpecialFiberRelabel K μ z σ (MvPolynomial.aeval f (MvPolynomial.X i))
  rw [MvPolynomial.rename_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  exact congrArg (Ideal.Quotient.mk (tanisakiOrbitSpecialFiberIdeal K μ z))
    (tanisakiOrbitFamilyRelabel_coordinate K μ z σ i).symm

/-- Under the orbit comparison, relabelling the Tanisaki quotient is the
label action in the special fibre. -/
theorem tanisakiQuotientOrbitSpecialFiberEquiv_relabel (hH : μ.colLen 0 ≤ H)
    (hz : Function.Injective z) (σ : Equiv.Perm (OrderedLabel.{u} μ.card)) (x : Q) :
    tanisakiQuotientOrbitSpecialFiberEquiv K μ z hH hz (tanisakiQuotientRelabel K μ σ x) =
      tanisakiOrbitSpecialFiberRelabel K μ z σ (tanisakiQuotientOrbitSpecialFiberEquiv K μ z hH hz x) :=
  DFunLike.congr_fun (tanisakiQuotientToOrbitSpecialFiber_comp_relabel K μ z hH σ) x

theorem trace_tanisakiQuotientRelabel_eq_orbit [CharZero K]
    (hH : μ.colLen 0 ≤ H) (hz : Function.Injective z) (σ : Equiv.Perm (OrderedLabel.{u} μ.card)) :
    LinearMap.trace K Q (tanisakiQuotientRelabel K μ σ).toLinearMap =
      LinearMap.trace K (Orbit → K) (tanisakiOrbitFunctionsRelabel K μ (H := H) σ) := by
  let e := (tanisakiQuotientOrbitSpecialFiberEquiv K μ z hH hz).toLinearEquiv
  have hc : e.conj (tanisakiQuotientRelabel K μ σ).toLinearMap =
      (tanisakiOrbitSpecialFiberRelabel K μ z σ).toLinearMap := by
    apply LinearMap.ext
    intro y
    change e (tanisakiQuotientRelabel K μ σ (e.symm y)) =
      tanisakiOrbitSpecialFiberRelabel K μ z σ y
    have hr := tanisakiQuotientOrbitSpecialFiberEquiv_relabel K μ z hH hz σ (e.symm y)
    change e (tanisakiQuotientRelabel K μ σ (e.symm y)) =
      tanisakiOrbitSpecialFiberRelabel K μ z σ (e (e.symm y)) at hr
    simpa only [e.apply_symm_apply] using hr
  rw [← LinearMap.trace_conj' (tanisakiQuotientRelabel K μ σ).toLinearMap e, hc,
    trace_tanisakiOrbitSpecialFiberRelabel_eq_orbit K μ z hz σ]

end QtSelection.Geometry.Column
