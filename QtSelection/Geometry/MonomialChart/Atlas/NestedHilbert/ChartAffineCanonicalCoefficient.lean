import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartAffineCotangentCoefficient
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalAffineOverlap
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedResidualPairingCoefficient

/-!
# Coefficient transport of native top forms on compatible Ferrers charts
-/

noncomputable section

open Module QtSelection.Algebra
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open NestedCommutator

universe u


section ExteriorComposition

variable {C R M N P : Type*} [CommRing C] [CommRing R] [Algebra C R]
  [AddCommGroup M] [Module C M] [AddCommGroup N] [Module C N]
  [AddCommGroup P] [Module C P] [Module R P] [IsScalarTower C R P]

private theorem exteriorCoefficientMap_precomp (d : ℕ) (f : M →ₗ[C] N) (g : N →ₗ[C] P)
    (z : ⋀[C]^d M) :
    exteriorCoefficientMap (A := R) d g (exteriorPower.map d f z) =
      exteriorCoefficientMap (A := R) d (g.comp f) z := by
  let l := (exteriorCoefficientMap (A := R) d g).comp (exteriorPower.map d f)
  let r := exteriorCoefficientMap (A := R) d (g.comp f)
  have h : l = r := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro x
    change exteriorCoefficientMap (A := R) d g (exteriorPower.map d f (exteriorPower.ιMulti C d x)) =
      exteriorCoefficientMap (A := R) d (g.comp f) (exteriorPower.ιMulti C d x)
    rw [exteriorPower.map_apply_ιMulti, exteriorCoefficientMap_ιMulti, exteriorCoefficientMap_ιMulti]
    rfl
  exact LinearMap.congr_fun h z

variable {Q : Type*} [AddCommGroup Q] [Module C Q] [Module R Q] [IsScalarTower C R Q]

private theorem exteriorCoefficientMap_postcomp (d : ℕ) (f : M →ₗ[C] P) (g : P →ₗ[R] Q)
    (z : ⋀[C]^d M) :
    exteriorPower.map d g (exteriorCoefficientMap (A := R) d f z) =
      exteriorCoefficientMap (A := R) d ((g.restrictScalars C).comp f) z := by
  let l := ((exteriorPower.map d g).restrictScalars C).comp (exteriorCoefficientMap (A := R) d f)
  let r := exteriorCoefficientMap (A := R) d ((g.restrictScalars C).comp f)
  have h : l = r := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro x
    change exteriorPower.map d g (exteriorCoefficientMap (A := R) d f (exteriorPower.ιMulti C d x)) =
      exteriorCoefficientMap (A := R) d ((g.restrictScalars C).comp f) (exteriorPower.ιMulti C d x)
    rw [exteriorCoefficientMap_ιMulti, exteriorPower.map_apply_ιMulti, exteriorCoefficientMap_ιMulti]
    rfl
  exact LinearMap.congr_fun h z

end ExteriorComposition

private theorem adaptedCanonicalEval_coefficient_heq {C R M N ι : Type*} [CommRing C] [CommRing R]
    [Algebra C R] [AddCommGroup M] [Module C M] [AddCommGroup N] [Module C N] [Module R N]
    [IsScalarTower C R N] [Fintype ι] [DecidableEq ι]
    {words : Option ι → ℕ × ℕ} {P Q : AdaptedNestedPoint R words} (h : P = Q)
    (u : M →ₗ[C] N) (e : N ≃ₗ[R] Dual R (AdaptedDirectionSlice P))
    (v : M →ₗ[C] Dual R (AdaptedDirectionSlice Q)) (he : ∀ x, HEq (e (u x)) (v x))
    (x : ⋀[C]^(2 * (1 + Fintype.card ι)) M) (y : AdaptedResidualLine P) (z : AdaptedResidualLine Q)
    (hy : HEq y z) :
    adaptedCotangentDeterminantProjective P
        (exteriorMapEquiv _ e (exteriorCoefficientMap (A := R) _ u x)) y =
      adaptedCotangentDeterminantProjective Q (exteriorCoefficientMap (A := R) _ v x) z := by
  subst Q
  cases hy
  have hE : (e.toLinearMap.restrictScalars C).comp u = v := LinearMap.ext fun x ↦ eq_of_heq (he x)
  let d := 2 * (1 + Fintype.card ι)
  have hPost := exteriorCoefficientMap_postcomp d u e.toLinearMap x
  have hV := congrArg (fun t ↦ exteriorCoefficientMap (A := R) d t x) hE
  exact congrArg (fun t : ⋀[R]^d (Dual R (AdaptedDirectionSlice P)) ↦
    adaptedCotangentDeterminantProjective P t y) (hPost.trans hV)

/-- The canonical evaluation at an extended adapted point is the coefficient extension of the
evaluation at the original point. -/
private theorem adaptedCanonicalEval_coefficient {C R M N ι : Type u} [CommRing C] [CommRing R]
    [Algebra C R] [AddCommGroup M] [Module C M] [AddCommGroup N] [Module C N] [Module R N]
    [IsScalarTower C R N] [Fintype ι] [DecidableEq ι] {words : Option ι → ℕ × ℕ}
    (P : AdaptedNestedPoint C words) {Q : AdaptedNestedPoint R words}
    (h : Q = P.map (algebraMap C R))
    (u : M →ₗ[C] N) (κ : M ≃ₗ[C] Dual C (AdaptedDirectionSlice P))
    (κ' : N ≃ₗ[R] Dual R (AdaptedDirectionSlice Q))
    (he : ∀ x, HEq (κ' (u x)) ((adaptedSliceCoefficientMap_isBaseChange (S := R) P).toDual (κ x)))
    (x : ⋀[C]^(2 * (1 + Fintype.card ι)) M) (y : AdaptedResidualLine P) (z : AdaptedResidualLine Q)
    (hz : HEq z (adaptedResidualLineCoefficientMap (S := R) P y)) :
    adaptedCotangentDeterminantProjective Q
        (exteriorMapEquiv _ κ' (exteriorCoefficientMap (A := R) _ u x)) z =
      algebraMap C R (adaptedCotangentDeterminantProjective P (exteriorMapEquiv _ κ x) y) := by
  let v := (adaptedSliceCoefficientMap_isBaseChange (S := R) P).toDual
  have hm := adaptedCanonicalEval_coefficient_heq h u κ' (v.comp κ.toLinearMap) he x z _ hz
  have hv := congrArg (fun t ↦ adaptedCotangentDeterminantProjective (P.map (algebraMap C R)) t
    (adaptedResidualLineCoefficientMap (S := R) P y))
      (exteriorCoefficientMap_precomp _ κ.toLinearMap v x).symm
  exact hm.trans (hv.trans
    (adaptedCanonicalResidualPairing_coefficient (A := R) P (exteriorMapEquiv _ κ x) y))

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
  (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
  (hs : ∀ i : ULift.{u} (Fin n), ferrersWords E (ix (some i)) = ferrersWords D i)
  (hn : 0 < n)

local notation "C" => nestedChartRing S D E
local notation "idC" => AlgHom.id S (C)
local notation "P" => universalAdaptedNestedPoint S D E ix hs hn (Nat.succ_pos n)
local notation "d₀" => 2 * (n + 1)

local notation "d₁" => chartCanonicalDegree ix

variable {R : Type u} [CommRing R] [Algebra S R]

local notation "Q[" p "]" => adaptedNestedChartPointEquiv S D E ix hs hn (Nat.succ_pos n) p

private def chartRefinementKaehlerCoefficientMap (f : AlgHom S C R) (hf : f.toRingHom.FormallyEtale) :
    let _ : Algebra C R := f.toRingHom.toAlgebra
    KaehlerDifferential S C →ₗ[C] KaehlerDifferential S R := by
  let _ : Algebra C R := f.toRingHom.toAlgebra
  exact ((chartRefinementKaehler S D E f hf).toLinearMap.restrictScalars C).comp
    (TensorProduct.mk C R (KaehlerDifferential S C) 1)

/-- The affine-refinement canonical evaluation agrees with the coefficient
extension of chart evaluation on forms and residual vectors from the chart. -/
theorem chartAffineOpenCanonicalEquiv_coefficient
    (f : AlgHom S C R) (hf : f.toRingHom.FormallyEtale) (x : ⋀[C]^d₀ (KaehlerDifferential S C))
    (y : AdaptedResidualLine P) (z : AdaptedResidualLine (Q[f])) :
    let _ : Algebra C R := f.toRingHom.toAlgebra
    HEq z (adaptedResidualLineCoefficientMap (S := R) (P) y) →
    chartAffineOpenCanonicalEquiv S D E ix hs hn f hf hDE
        (exteriorCoefficientMap (A := R) d₀ (chartRefinementKaehlerCoefficientMap S D E f hf) x) z =
      algebraMap C R (chartUniversalCanonicalEquiv S D E hDE ix hs hn x y) := by
  intro aCR hz
  let : Algebra C R := aCR
  let κ := chartUniversalCotangentEquiv S D E hDE ix hs hn
  let κ' := chartAffineOpenCotangentEquiv S D E hDE ix hs hn f hf
  let u := chartRefinementKaehlerCoefficientMap S D E f hf
  let h := chartCanonicalDegree_eq ix
  let x₁ := projectiveExteriorDegreeIso h x
  have hd := splitProjectiveDegreeEquiv_coefficient (fun d ↦ exteriorCoefficientMap (A := R) d u) h x
  have hQ : (Q[f]) = (P).map (algebraMap C R) := by
    change (Q[f]) = (P).map f.toRingHom
    simpa only [AlgHom.comp_id, universalAdaptedNestedPoint] using
      adaptedNestedChartPointEquiv_comp S D E ix hs hn (Nat.succ_pos n) (idC) f
  have hm := adaptedCanonicalEval_coefficient (P) hQ u κ κ'
    (chartAffineOpenCotangentEquiv_coefficient S D E hDE ix hs hn f hf) x₁ y z hz
  refine Eq.trans ?_ hm
  exact congrArg (fun t : ⋀[R]^d₁ (KaehlerDifferential S R) ↦
    adaptedCotangentDeterminantProjective (Q[f]) (exteriorMapEquiv d₁ κ' t) z) hd

end QtSelection.Geometry.MonomialChart.Atlas
