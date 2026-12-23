import QtSelection.Algebra.ExteriorPowerBaseChange
import QtSelection.Algebra.SplitDeterminantLine
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Smooth.Basic

/-!
# Cotangent transitivity with a chosen relative basis

For a formally smooth second algebra, the Jacobi–Zariski sequence
gives a short exact sequence of Kähler differentials. A relative basis
and chosen lifts describe the determinant map by wedging the base
differentials before the lifted relative differentials.
-/

noncomputable section

open KaehlerDifferential Module
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

set_option quotPrecheck false
set_option hygiene false
local notation "i" => mapBaseChange K R A
local notation "p" => KaehlerDifferential.map K R A A
set_option hygiene true

variable (K R A : Type*) [CommRing K] [CommRing R] [CommRing A]
  [Algebra K R] [Algebra K A] [Algebra R A] [IsScalarTower K R A]
  [Algebra.FormallySmooth R A]

/-- The first map in the cotangent transitivity sequence is injective
when the second algebra is formally smooth. -/
theorem kaehlerTransitivity_injective :
    Function.Injective (mapBaseChange K R A) := by
  apply LinearMap.ker_eq_bot.mp
  rw [(Algebra.H1Cotangent.exact_δ_mapBaseChange K R A).linearMap_ker_eq]
  apply LinearMap.range_eq_bot.mpr
  ext x
  rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]

variable {ι : Type*} (b : Basis ι A Ω[A⁄R]) (v : ι → Ω[A⁄K])
  (hv : ∀ j : ι, KaehlerDifferential.map K R A A (v j) = b j)

include hv in
omit [Algebra.FormallySmooth R A] in
private theorem kaehlerTransitivity_section_eq : (p) ∘ₗ b.constr A v = LinearMap.id := by
  apply b.ext
  intro j
  rw [LinearMap.comp_apply, b.constr_basis, hv, LinearMap.id_apply]

private def kaehlerTransitivityBasisSplit :
    { e : Ω[A⁄K] ≃ₗ[A] (A ⊗[R] Ω[R⁄K]) × Ω[A⁄R] //
      (i) = e.symm.toLinearMap ∘ₗ LinearMap.inl A _ _ ∧
      (p) = LinearMap.snd A _ _ ∘ₗ e.toLinearMap } :=
  (exact_mapBaseChange_map K R A).splitSurjectiveEquiv
    (kaehlerTransitivity_injective K R A)
    ⟨b.constr A v, kaehlerTransitivity_section_eq K R A b v hv⟩

/-- Base differentials and a chosen lift of the relative basis split
the absolute differential module. -/
def kaehlerTransitivitySplit :
    Ω[A⁄K] ≃ₗ[A] (A ⊗[R] Ω[R⁄K]) × Ω[A⁄R] :=
  (kaehlerTransitivityBasisSplit K R A b v hv).val

@[simp]
theorem kaehlerTransitivitySplit_symm_inl (w : A ⊗[R] Ω[R⁄K]) :
    (kaehlerTransitivitySplit K R A b v hv).symm (w, 0) = (i) w :=
  (LinearMap.congr_fun (kaehlerTransitivityBasisSplit K R A b v hv).property.1 w).symm

@[simp]
theorem kaehlerTransitivitySplit_snd (w : Ω[A⁄K]) :
    (kaehlerTransitivitySplit K R A b v hv w).2 = (p) w :=
  (LinearMap.congr_fun (kaehlerTransitivityBasisSplit K R A b v hv).property.2 w).symm

@[simp]
theorem kaehlerTransitivitySplit_symm_inr (j : ι) :
    (kaehlerTransitivitySplit K R A b v hv).symm (0, b j) = v j := by
  let h := (exact_mapBaseChange_map K R A).splitSurjectiveEquiv
    (kaehlerTransitivity_injective K R A)
  let s := (⟨b.constr A v, kaehlerTransitivity_section_eq K R A b v hv⟩ :
    {l : Ω[A⁄R] →ₗ[A] Ω[A⁄K] // (p) ∘ₗ l = LinearMap.id})
  have he := congrArg Subtype.val (h.symm_apply_apply s)
  change ((kaehlerTransitivitySplit K R A b v hv).symm.toLinearMap ∘ₗ
    LinearMap.inr A _ _) = b.constr A v at he
  exact (LinearMap.congr_fun he (b j)).trans (b.constr_basis A v j)

variable {d e : ℕ} (a : Basis (Fin d) R Ω[R⁄K])
  (c : Basis (Fin e) A Ω[A⁄R]) (w : Fin e → Ω[A⁄K])
  (hw : ∀ j : Fin e, KaehlerDifferential.map K R A A (w j) = c j)

end QtSelection.Geometry.Canonical
