import QtSelection.Geometry.Punctual.ChartBaseMatching
import QtSelection.Geometry.Punctual.MatchingQuotientBaseChange
import QtSelection.Geometry.Punctual.OrderedInputQuotient

/-!
# Transport of the ordered chart matching ideal through a coefficient quotient
-/

noncomputable section

open scoped TensorProduct
open MvPolynomial

namespace QtSelection.Geometry.MonomialChart.Atlas

open Punctual Representable

universe u


variable (K : Type u) [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable (I : Ideal R)

local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "C₀" => orderedChartFiberRing K L R
local notation "T" => R ⧸ I
local notation "P" => MvPolynomial (OrderedLabel (n + m) × Bool) R
local notation "P₁" => MvPolynomial (OrderedLabel (n + m) × Bool) T
local notation "q" => Ideal.Quotient.mk I
local notation "qP" => Ideal.Quotient.mk (I.map (algebraMap R P))
local notation "qA" => Ideal.Quotient.mk (I.map (algebraMap R (A ⊗[R] B)))
local notation "qC" => Ideal.Quotient.mk (I.map (algebraMap R C₀))
local notation "eP" => (quotientEquivQuotientMvPolynomial I : P₁ ≃ₐ[R] (P ⧸ I.map (algebraMap R P)))
local notation "eA" => orderedInputQuotientEquiv K D E R I
local notation "eC" => orderedChartFiberQuotientEquiv K L R I
local notation "left" => orderedChartInputEval K D E R
local notation "right" => orderedChartFiberEval K L R
local notation "left₁" => orderedChartInputEval K D E T
local notation "right₁" => orderedChartFiberEval K L T

attribute [local instance] QtSelection.Geometry.MonomialChart.Atlas.orderedChartInputCommRing

private theorem polynomialQuotient_eval (z : P) : (eP) (MvPolynomial.map q z) = qP z := by
  suffices (eP).toRingHom.comp (MvPolynomial.map q) = qP from DFunLike.congr_fun this z
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, MvPolynomial.map_C]
    exact (eP).commutes r
  · intro j
    rw [RingHom.comp_apply, MvPolynomial.map_X]
    exact eval₂Hom_X' _ _ _

private theorem inputQuotient_eval (z : P) : (eA) (left₁ (MvPolynomial.map q z)) = qA (left z) := by
  suffices (eA).toRingHom.comp ((left₁).toRingHom.comp (MvPolynomial.map q)) =
      (qA).comp (left).toRingHom from DFunLike.congr_fun this z
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, orderedChartInputEval, orderedPointEval, aeval_C]
    exact (eA).commutes r
  · rintro ⟨⟨j⟩, b⟩
    refine Fin.addCases (fun k ↦ ?_) (fun l ↦ ?_) j
    · simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [orderedChartInputEval_X_castAdd K D E T (⟨k⟩ : OrderedLabel.{u} n),
        orderedChartInputEval_X_castAdd K D E R (⟨k⟩ : OrderedLabel.{u} n)]
      exact orderedInputQuotientEquiv_left_coordinate K D E R I (⟨k⟩, b)
    · simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [orderedChartInputEval_X_natAdd K D E T (⟨l⟩ : OrderedLabel.{u} m),
        orderedChartInputEval_X_natAdd K D E R (⟨l⟩ : OrderedLabel.{u} m)]
      exact orderedInputQuotientEquiv_right_coordinate K D E R I (⟨l⟩, b)

private theorem outputQuotient_eval (z : P) : (eC) (right₁ (MvPolynomial.map q z)) = qC (right z) := by
  suffices (eC).toRingHom.comp ((right₁).toRingHom.comp (MvPolynomial.map q)) =
      (qC).comp (right).toRingHom from DFunLike.congr_fun this z
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, orderedChartFiberEval, aeval_C]
    exact (eC).commutes r
  · intro j
    simp [orderedChartFiberEval]

/-- The actual chart matching ideal modulo extended coefficients is the
matching ideal of the actual charts with the quotient coefficients. -/
theorem orderedChartMatchingIdeal_map_quotient :
    (orderedChartMatchingIdeal K D E L R).map qA =
      (orderedChartMatchingIdeal K D E L T).map (eA).toRingHom := by
  let l := (eA).toRingHom.comp ((left₁).toRingHom.comp (eP).symm.toRingHom)
  let r := (eC).toRingHom.comp ((right₁).toRingHom.comp (eP).symm.toRingHom)
  have hl : l.comp qP = (qA).comp (left).toRingHom := by
    apply RingHom.ext
    intro z
    change (eA) (left₁ ((eP).symm (qP z))) = qA (left z)
    rw [← polynomialQuotient_eval, AlgEquiv.symm_apply_apply]
    exact inputQuotient_eval K D E R I z
  have hr : r.comp qP = (qC).comp (right).toRingHom := by
    apply RingHom.ext
    intro z
    change (eC) (right₁ ((eP).symm (qP z))) = qC (right z)
    rw [← polynomialQuotient_eval, AlgEquiv.symm_apply_apply]
    exact outputQuotient_eval K L R I z
  have hker : RingHom.ker r = (RingHom.ker (right₁).toRingHom).map (eP).toRingHom := by
    rw [show r = (eC).toRingHom.comp ((right₁).toRingHom.comp (eP).symm.toRingHom) from rfl,
      RingHom.ker_comp_of_injective _ (eC).injective, ← RingHom.comap_ker]
    exact Ideal.comap_symm (eP).toRingEquiv
  calc
    _ = (RingHom.ker r).map l :=
      matchingIdeal_map_coefficientQuotient (left) (right) (orderedChartFiberEval_surjective K L R) I l r hl hr
    _ = _ := by
      rw [hker, orderedChartMatchingIdeal, Ideal.map_map, Ideal.map_map]
      congr 1
      apply RingHom.ext
      intro z
      change (eA) (left₁ ((eP).symm ((eP) z))) = (eA) (left₁ z)
      rw [AlgEquiv.symm_apply_apply]

end QtSelection.Geometry.MonomialChart.Atlas
