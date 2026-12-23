import QtSelection.Geometry.Punctual.ChartBaseMatching
import QtSelection.Geometry.Punctual.OrderedInputQuotient

/-!
# Localization of the ordered chart matching ideal
-/

noncomputable section

open scoped TensorProduct
open MvPolynomial

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u


variable (K : Type u) [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable (M : Submonoid R)

local notation "L₀" => CoordinateRing K (ferrersWords L)
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "C₀" => orderedChartFiberRing K L R
local notation "T" => Localization M

local instance orderedMatchingLocInputRing : CommRing (A ⊗[R] B) :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance

local notation "U" => A ⊗[R] B
local notation "Uloc" => Localization (Algebra.algebraMapSubmonoid U M)
local notation "Cloc" => Localization (Algebra.algebraMapSubmonoid C₀ M)

local instance orderedMatchingLocTensorRing : CommRing (T ⊗[R] U) :=
  @Algebra.TensorProduct.instCommRing R T U inferInstance inferInstance inferInstance
    inferInstance inferInstance

local instance orderedMatchingLocTensorLocalAlgebra : Algebra T (T ⊗[R] U) :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := T) («A» := T) («B» := U)

local instance orderedMatchingLocTensorBaseAlgebra : Algebra R (T ⊗[R] U) :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := T) («B» := U)

local notation "A₁" => orderedChartFiberRing K D T
local notation "B₁" => orderedChartFiberRing K E T
local notation "C₁" => orderedChartFiberRing K L T
local notation "P" => MvPolynomial (OrderedLabel (n + m) × Bool) R
local notation "P₁" => MvPolynomial (OrderedLabel (n + m) × Bool) T
local notation "qP" => MvPolynomial.map (σ := OrderedLabel (n + m) × Bool) (algebraMap R T)

/-- The ordered input chart over localized coefficients is the localized input chart. -/
def orderedInputLocalizationEquiv : A₁ ⊗[T] B₁ ≃ₐ[T] Uloc :=
  (orderedInputBaseChangeEquiv K D E R T).trans (Localization.tensorRightAlgEquiv M U)

/-- The ordered output chart over localized coefficients is the localized output chart. -/
def orderedOutputLocalizationEquiv : C₁ ≃ₐ[T] Cloc :=
  (Algebra.TensorProduct.cancelBaseChange L₀ R T T (reducedOrderedChartRing K L)).symm.trans
    (Localization.tensorRightAlgEquiv M C₀)

local notation "eU" => orderedInputLocalizationEquiv K D E R M
local notation "eC" => orderedOutputLocalizationEquiv K L R M
local notation "left" => orderedChartInputEval K D E R
local notation "right" => orderedChartFiberEval K L R
local notation "left₁" => orderedChartInputEval K D E T
local notation "right₁" => orderedChartFiberEval K L T
local notation "inclLeft" => (Algebra.TensorProduct.includeLeft : A →ₐ[R] U)
local notation "inclRight" => (Algebra.TensorProduct.includeRight : B →ₐ[R] U)
local notation "inclLeft₁" => (Algebra.TensorProduct.includeLeft : A₁ →ₐ[T] A₁ ⊗[T] B₁)
local notation "inclRight₁" => (Algebra.TensorProduct.includeRight : B₁ →ₐ[T] A₁ ⊗[T] B₁)

private theorem inputLocalization_first (i : OrderedLabel.{u} n × Bool) :
    eU (inclLeft₁ (orderedChartFiberCoordinate K D T i)) =
      algebraMap U Uloc (inclLeft (orderedChartFiberCoordinate K D R i)) := by
  simp only [orderedInputLocalizationEquiv, AlgEquiv.trans_apply, orderedChartFiberCoordinate,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.one_def, orderedInputBaseChangeEquiv_tmul, mul_one,
    Localization.tensorRightAlgEquiv_apply_one_tmul]

private theorem inputLocalization_second (i : OrderedLabel.{u} m × Bool) :
    eU (inclRight₁ (orderedChartFiberCoordinate K E T i)) =
      algebraMap U Uloc (inclRight (orderedChartFiberCoordinate K E R i)) := by
  simp only [orderedInputLocalizationEquiv, AlgEquiv.trans_apply, orderedChartFiberCoordinate,
    Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.one_def, orderedInputBaseChangeEquiv_tmul, mul_one,
    Localization.tensorRightAlgEquiv_apply_one_tmul]

private theorem outputLocalization_coordinate (i : OrderedLabel.{u} (n + m) × Bool) :
    eC (orderedChartFiberCoordinate K L T i) =
      algebraMap C₀ Cloc (orderedChartFiberCoordinate K L R i) := by
  simp only [orderedOutputLocalizationEquiv, orderedChartFiberCoordinate, AlgEquiv.trans_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.cancelBaseChange_symm_tmul,
    Localization.tensorRightAlgEquiv_apply_one_tmul]

private theorem inputLocalization_eval (z : P) :
    eU (left₁ (qP z)) = algebraMap U Uloc (left z) := by
  suffices (eU).toRingHom.comp ((left₁).toRingHom.comp qP) = (algebraMap U Uloc).comp (left).toRingHom from
    DFunLike.congr_fun this z
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, orderedChartInputEval, orderedPointEval, aeval_C]
    change eU (algebraMap T (A₁ ⊗[T] B₁) (algebraMap R T r)) = _
    rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply R T Uloc,
      ← IsScalarTower.algebraMap_apply R U Uloc]
  · rintro ⟨⟨i⟩, b⟩
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [orderedChartInputEval_X_castAdd K D E T (⟨j⟩ : OrderedLabel.{u} n),
        orderedChartInputEval_X_castAdd K D E R (⟨j⟩ : OrderedLabel.{u} n)]
      exact inputLocalization_first K D E R M (⟨j⟩, b)
    · simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [orderedChartInputEval_X_natAdd K D E T (⟨j⟩ : OrderedLabel.{u} m),
        orderedChartInputEval_X_natAdd K D E R (⟨j⟩ : OrderedLabel.{u} m)]
      exact inputLocalization_second K D E R M (⟨j⟩, b)

private theorem outputLocalization_eval (z : P) :
    eC (right₁ (qP z)) = algebraMap C₀ Cloc (right z) := by
  suffices (eC).toRingHom.comp ((right₁).toRingHom.comp qP) = (algebraMap C₀ Cloc).comp (right).toRingHom from
    DFunLike.congr_fun this z
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, orderedChartFiberEval, aeval_C]
    change eC (algebraMap T C₁ (algebraMap R T r)) = _
    rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply R T Cloc,
      ← IsScalarTower.algebraMap_apply R C₀ Cloc]
  · intro i
    simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, orderedChartFiberEval, aeval_X]
    change eC (orderedChartFiberCoordinate K L T i) = _
    exact outputLocalization_coordinate K L R M i

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Localizing the actual matching ideal gives the matching ideal of the localized charts. -/
theorem orderedChartMatchingIdeal_map_localization :
    (orderedChartMatchingIdeal K D E L R).map (algebraMap U Uloc) =
      (orderedChartMatchingIdeal K D E L T).map (eU).toRingHom := by
  let : IsLocalization (Algebra.algebraMapSubmonoid P M) P₁ := MvPolynomial.isLocalization M T
  have hT : (Algebra.algebraMapSubmonoid P M).map (right).toRingHom =
      Algebra.algebraMapSubmonoid C₀ M := Algebra.algebraMapSubmonoid_map_eq M right
  let r : P₁ →+* Cloc := IsLocalization.map Cloc (right).toRingHom (hT.symm ▸ Submonoid.le_comap_map _)
  have hr : (eC).toRingHom.comp (right₁).toRingHom = r := by
    apply IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid P M)
    apply RingHom.ext
    intro z
    change eC (right₁ (qP z)) = r (algebraMap P P₁ z)
    rw [IsLocalization.map_eq]
    exact outputLocalization_eval K L R M z
  have hker : (RingHom.ker (right).toRingHom).map qP = RingHom.ker (right₁).toRingHom := by
    change (RingHom.ker (right).toRingHom).map (algebraMap P P₁) = _
    rw [← IsLocalization.ker_map (S := P₁) Cloc (right).toRingHom hT]
    change RingHom.ker r = _
    rw [← hr]
    exact RingHom.ker_comp_of_injective _ (eC).injective
  rw [orderedChartMatchingIdeal, orderedChartMatchingIdeal, ← hker]
  simp only [Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro z
  exact (inputLocalization_eval K D E R M z).symm

end QtSelection.Geometry.MonomialChart.Atlas
