import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCotangentPointEvaluation
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartTangentCoefficient

/-!
# Coefficient extension of actual cotangent coordinates
-/

noncomputable section

open Module
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open NestedCommutator TraceBridge

universe u

private theorem dual_heq_of_evaluation {C R ι M : Type*}
    [CommRing C] [CommRing R] [Algebra C R] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] [Module C M]
    {e : Option ι → ℕ × ℕ} {P Q : AdaptedNestedPoint R e} (h : P = Q)
    (coeff : M →ₗ[C] AdaptedDirectionSlice Q) (hcoeff : IsBaseChange R coeff)
    (v : M → AdaptedDirectionSlice P) (hv : ∀ y, HEq (v y) (coeff y))
    (p : Dual R (AdaptedDirectionSlice P)) (q : Dual R (AdaptedDirectionSlice Q))
    (heval : ∀ y, p (v y) = q (coeff y)) : HEq p q := by
  subst Q
  apply heq_of_eq
  apply hcoeff.algHom_ext
  intro y
  exact (congrArg p (eq_of_heq (hv y)).symm).trans (heval y)

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
  (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
  (hs : ∀ i : ULift.{u} (Fin n), ferrersWords E (ix (some i)) = ferrersWords D i)
  (hn : 0 < n) {R : Type u} [CommRing R] [Algebra S R]
  (f : AlgHom S (nestedChartRing S D E) R)

local notation "C" => nestedChartRing S D E
local notation "ΩC" => KaehlerDifferential S (C)
local notation "idC" => AlgHom.id S (C)
local notation "f'" => f.comp (idC)
local notation "P" => adaptedNestedChartPointEquiv S D E ix hs hn (Nat.succ_pos n) (idC)
local notation "Q" => adaptedNestedChartPointEquiv S D E ix hs hn (Nat.succ_pos n) (f')

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback of a relative differential from the chart ring to an affine
test algebra evaluates under the dual of the adapted tangent coefficient map. -/
theorem chartPointKaehlerEquivDualSlice_coefficient (x : ΩC) :
    let _ : Algebra (C) (C) := (idC).toRingHom.toAlgebra
    let _ : Algebra (C) R := f.toRingHom.toAlgebra
    HEq
      (chartPointKaehlerEquivDualSlice S D E hDE ix hs hn (f') ((1 : R) ⊗ₜ[(C)] x))
      ((adaptedSliceCoefficientMap_isBaseChange (S := R) (P)).toDual
        (chartPointKaehlerEquivDualSlice S D E hDE ix hs hn (idC) ((1 : C) ⊗ₜ[(C)] x))) := by
  let _ : Algebra (C) (C) := (idC).toRingHom.toAlgebra
  let _ : Algebra (C) R := f.toRingHom.toAlgebra
  let u := adaptedSliceCoefficientMap (S := R) (P)
  let hb := adaptedSliceCoefficientMap_isBaseChange (S := R) (P)
  let eC := chartPointKaehlerEquivDualSlice S D E hDE ix hs hn (idC)
  let eR := chartPointKaehlerEquivDualSlice S D E hDE ix hs hn (f')
  let dC := chartPointDerivationLinearEquivSlice S D E ix hs hn (Nat.succ_pos n) (idC)
  let dR := chartPointDerivationLinearEquivSlice S D E ix hs hn (Nat.succ_pos n) (f')
  let T (z : AdaptedDirectionSlice P) := dR (mapPointDerivation (idC) f (dC.symm z))
  have hP : Q = (P).map (algebraMap (C) R) :=
    adaptedNestedChartPointEquiv_comp S D E ix hs hn (Nat.succ_pos n) (idC) f
  have hT (z : AdaptedDirectionSlice P) : HEq (T z) (u z) := by
    dsimp only [T]
    simpa only [dC, LinearEquiv.apply_symm_apply] using
      chartPointTangent_coefficient S D E ix hs hn (Nat.succ_pos n) (idC) f (dC.symm z)
  refine dual_heq_of_evaluation hP u hb T hT _ _ (dC.surjective.forall.2 fun δ ↦ ?_)
  refine (congrArg (eR ((1 : R) ⊗ₜ[(C)] x))
      (congrArg (fun z ↦ dR (mapPointDerivation (idC) f z)) (dC.symm_apply_apply δ))).trans
    (Eq.trans ?_ (hb.toDual_comp_apply (eC ((1 : C) ⊗ₜ[(C)] x)) (dC δ)).symm)
  let L : ΩC →ₗ[(C)] R :=
    (((LinearMap.applyₗ (R := R) (M₂ := R)) (dR (mapPointDerivation (idC) f δ))).comp
      eR.toLinearMap).restrictScalars
      (C) ∘ₗ (TensorProduct.mk (C) R ΩC) 1
  let L' : ΩC →ₗ[(C)] R :=
    (Algebra.linearMap (C) R).comp (((LinearMap.applyₗ (R := C) (M₂ := C)) (dC δ)).comp eC.toLinearMap
      ∘ₗ (TensorProduct.mk (C) (C) ΩC) 1)
  have e : L = L' := by
    apply Derivation.liftKaehlerDifferential_unique
    apply Derivation.ext
    intro c
    change eR ((1 : R) ⊗ₜ[(C)] KaehlerDifferential.D S (C) c)
        (dR (mapPointDerivation (idC) f δ)) =
      algebraMap (C) R (eC ((1 : C) ⊗ₜ[(C)] KaehlerDifferential.D S (C) c) (dC δ))
    exact (Eq.trans (chartPointKaehlerEquivDualSlice_apply_tmul_d S D E hDE ix hs hn (f')
        (mapPointDerivation (idC) f δ) 1 c) (one_mul _)).trans
      (congrArg (algebraMap (C) R) (Eq.trans (chartPointKaehlerEquivDualSlice_apply_tmul_d S D E hDE
        ix hs hn (idC) δ 1 c) (one_mul _))).symm
  exact LinearMap.congr_fun e x

end QtSelection.Geometry.MonomialChart.Atlas
