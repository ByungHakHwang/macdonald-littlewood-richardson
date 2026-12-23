import QtSelection.Geometry.Character.EmptyInputDiagonalWeightedEuler
import QtSelection.Geometry.Character.GraphClosureEmptyOriginalAmbientPointEval
import QtSelection.Geometry.Character.GraphClosureEmptyOriginalSameFerrersPointScale
import QtSelection.Geometry.Character.GraphClosureEmptyMatchingOriginalSignTransport

/-!
# The native graph sign character on the one-input diagonal
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Algebra.TensorProduct
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Canonical Koszul Replication MonomialChart.Atlas MonomialChart.Representable _root_.QtSelection.Macdonald

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (D : YoungDiagram) (hn : 0 < D.card)
  {W X : Scheme} (m : W ≅ emptyInputOrderedMatching K hn) (jX : X ≅ emptyInputGraphAmbient K hn)
  (pW : W ⟶ X) (hW : pW ≫ jX.hom = emptyInputMatchingToNormalizedAmbient K hn m)
  (ev : QTField →+* K)

local notation "D₀" => diagramFerrersIndex.{0} D
local notation "A" => CoordinateRing K (ferrersWords D₀)
local notation "R" => PairRing K D₀ D₀
local instance emptyInputOriginalTensorRing : CommRing R :=
  @Algebra.TensorProduct.instCommRing K A A inferInstance inferInstance inferInstance inferInstance inferInstance
local notation "v" => (monomialChartPoint.{0} (K := K) K D : A →ₐ[K] K)
local notation "μ" => (lmul' K : R →ₐ[K] A)
local notation "q" => emptyInputDiagonalChartPrime K D
local notation "p" => (Ideal.comap (AlgHom.toRingHom (μ)) (q) : Ideal R)
local notation "S" => Localization.AtPrime p
local notation "a" => Units.map ev.toMonoidHom (Units.mk0 qParameter qParameter_ne_zero)
local notation "b" => (Units.map ev.toMonoidHom (Units.mk0 tParameter tParameter_ne_zero))⁻¹
local notation "hσ" => monomialChartScaleEquiv_fixesPoint K D (a) (b)

private def emptyInputOriginalMonomialLocalScale : S ≃ₐ[K] S :=
  emptyInputSameFerrersPairLocalScale K D₀ (a) (b) (v) (hσ)

local notation "σₚ" => emptyInputOriginalMonomialLocalScale K D ev
local notation "fₚ" => Geometry.closedImmersionLocalAlgHom (K := K) («A» := R) (B := A) (μ) (q)
local notation "x" => emptyInputOriginalSameFerrersPairPoint K D₀ hn jX (v)
local notation "B" => X.presheaf.stalk (x)
local notation "J" => emptyInputOriginalSameFerrersPointIdeal K D₀ hn jX (v)
local notation "Y" => emptyInputMatchingOriginalSignSheaf K hn m jX pW hW
local notation "M" => emptyInputMatchingOriginalSameFerrersPointSignModule K D₀ hn m jX pW hW (v)
local notation "β" => emptyInputOriginalSameFerrersPointRingScale K D₀ hn (a) (b) jX (v) (hσ)
local notation "g" => emptyInputMatchingOriginalSameFerrersPointSignScale K D₀ hn (a) (b) m jX pW hW (v) (hσ)
local notation "j" => (emptyInputOriginalSameFerrersPairStalkIso K D₀ hn jX (v)).commRingCatIsoToRingEquiv.symm
local notation "c₀" => emptyInputOriginalSameFerrersPairChart K D₀ hn jX
local notation "ε" => graphAmbientCoefficientEquiv (c₀)
local notation "j₀" => emptyInputOriginalSameFerrersPointGerm K D₀ hn jX (v)
local notation "w" => ev (qParameter ^ (∑ c ∈ D.cells, c.2) * (tParameter⁻¹) ^ diagramNStatistic D)

omit [CharZero K] [IsAlgClosed K] in
private theorem emptyInputOriginalMonomialStalk_conjugacy (z : S) :
    (j) ((σₚ) z) = (β) ((j) z) := by
  have h := emptyInputOriginalSameFerrersPairStalkIso_torus K D₀ hn jX (a) (b) (v) (hσ)
  have hz := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) ((j) z)
  change (j).symm ((β) ((j) z)) = (σₚ) ((j).symm ((j) z)) at hz
  apply (j).symm.injective
  exact ((j).symm_apply_apply ((σₚ) z)).trans
    ((hz.trans (congrArg (σₚ) ((j).symm_apply_apply z))).symm)

omit [CharZero K] [IsAlgClosed K] in
private theorem emptyInputOriginalMonomialStalk_germ (r : R) : (j₀) r = (j) (algebraMap R S r) := by
  have h := emptyInputOriginalSameFerrersPairStalkIso_germ K D₀ hn jX (v)
  have hr := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) ((ε).symm r)
  change (j).symm ((j₀) r) = algebraMap R S ((ε) ((ε).symm r)) at hr
  apply (j).symm.injective
  exact hr.trans ((congrArg (algebraMap R S) ((ε).apply_symm_apply r)).trans
    ((j).symm_apply_apply (algebraMap R S r)).symm)

omit [CharZero K] [IsAlgClosed K] in
private theorem emptyInputOriginalMonomialStalk_ideal : J = (RingHom.ker (fₚ).toRingHom).map (j).toRingHom := by
  have hf : Function.Surjective (μ) := fun z ↦ ⟨z ⊗ₜ[K] 1, by simp⟩
  have hKer : RingHom.ker (fₚ).toRingHom = (RingHom.ker (μ).toRingHom).map (algebraMap R S) :=
    Geometry.closedImmersionLocalAlgHom_ker (μ) (q) hf
  have hGerm : (j₀) = (j).toRingHom.comp (algebraMap R S) :=
    RingHom.ext (emptyInputOriginalMonomialStalk_germ K D hn jX)
  change (RingHom.ker (μ).toRingHom).map (j₀) = (RingHom.ker (fₚ).toRingHom).map (j).toRingHom
  rw [hGerm, hKer, Ideal.map_map]

omit [CharZero K] [IsAlgClosed K] in
private theorem emptyInputOriginalMonomialStalk_weight :
    (j₀) (algebraMap K R (emptyInputDeterminantWeight K D₀ (a) (b))) = (j) (algebraMap K S (w)) := by
  have hStat : emptyInputDeterminantWeight K D₀ (a) (b) = (w) := by
    have hD₀ : (D₀).down.val = D := rfl
    have hLeg : (∑ c ∈ D.cells, leg D c) = diagramNStatistic D := sum_leg_eq_row_sum D
    rw [emptyInputDeterminantWeight_eq_hookStatistics, hD₀, sum_arm_eq_column_sum, hLeg]
    simp [Units.val_inv_eq_inv_val]
  exact (congrArg ((j₀).comp (algebraMap K R)) hStat).trans
    ((emptyInputOriginalMonomialStalk_germ K D hn jX _).trans
      (congrArg (j) (IsScalarTower.algebraMap_apply K R S (w)).symm))

omit [CharZero K] [IsAlgClosed K] in
/-- The coefficient map used by the one-input character is the native
stalk evaluation of the original Hilbert point. -/
theorem emptyInputOriginalMonomialStalk_evaluation :
    let p₀ := emptyInputOriginalSameFerrersPairRationalPoint K D₀ hn jX (v)
    (X.presheaf.stalkCongr
      (.of_eq (emptyInputOriginalSameFerrersPairRationalPoint_closedPoint K D₀ hn jX (v)).symm)).hom ≫
        Scheme.stalkClosedPointTo p₀ =
      CommRingCat.ofHom (emptyInputDiagonalStalkEvaluation K D (j)) :=
  emptyInputOriginalSameFerrersPairStalkIso_eval K D₀ hn jX (v)

/-- The weighted point Tor trace on the actual original matching sign
stalk, using the chart rational evaluation and the native torus action. -/
def emptyInputOriginalPointSignEuler (N : ℕ) : K :=
  let : Algebra K B := ((j).toRingHom.comp (algebraMap K S)).toAlgebra
  let : Algebra B K := (emptyInputDiagonalStalkEvaluation K D (j)).toAlgebra
  let hθ := emptyInputDiagonalStalkEvaluation_fixesPoint K D (j) (β) (σₚ)
    (emptyInputSameFerrersPairLocalScale_fixesPoint K D₀ (a) (b) (v) (hσ))
    (emptyInputOriginalMonomialStalk_conjugacy K D hn jX ev)
  pointTorSemilinearEulerTrace K B (β) hθ (g) N

/-- The alternating trace on the actual original-ambient matching sign
stalk is the all-length polynomial Tor character of the diagonal triple. -/
theorem exists_emptyInputOriginalPointSignEuler_eq_monomialPolynomialTor
    (hFlat : ∀ (n : ℕ) (hn : 0 < n), Flat (isospectralToHilbert K hn))
    (hSocle : punctualOrderedFiberSocleOne K) :
    ∃ r, ∀ N, r ≤ N →
      let value := emptyInputOriginalPointSignEuler K D hn m jX pW hW ev N
      value = monomialPolynomialTorEulerTraceAllLengths K ⊥ D D
        (n := 0) (m := D.card) rfl rfl (Nat.zero_add D.card).symm (a) (b) ∧
      value = monomialPolynomialTorEulerTraceAllLengths K D ⊥ D
        (n := D.card) (m := 0) rfl rfl rfl (a) (b) := by
  let : Flat (isospectralToHilbert K hn) := hFlat D.card hn
  obtain ⟨i, hi⟩ := exists_emptyInputMatchingOriginalSameFerrersPointSignScale_frame_of_flat_of_socle
    K D₀ hn (a) (b) m jX pW hW (v) (hσ) hSocle
  have hOne : ((g) (i 1) : M) = (j) (algebraMap K S (w)) • i 1 :=
    hi.trans (congrArg (fun z : B ↦ z • i 1) (emptyInputOriginalMonomialStalk_weight K D hn jX ev))
  exact exists_emptyInputDiagonalPointEuler_of_stalkRingFrame K D ev hFlat (σₚ)
    (emptyInputSameFerrersPairLocalScale_fixesPoint K D₀ (a) (b) (v) (hσ))
    (emptyInputSameFerrersPairLocalScale_preservesKernel K D₀ (a) (b) (v) (hσ))
    (fun z ↦ (emptyInputSameFerrersPairLocalScale_algebraMap K D₀ (a) (b) (v) (hσ) z).symm)
    (j) (β) (emptyInputOriginalMonomialStalk_conjugacy K D hn jX ev) (g) J
    (emptyInputOriginalMonomialStalk_ideal K D hn jX) i.toModuleIso.symm hOne

/-- The point Tor character of the original graph tensor sheaf, with its
matching action transported along the canonical sign comparison. -/
def emptyInputOriginalGraphPointSignEuler (F : X.Modules) (eF : F ≅ Y) (N : ℕ) : K :=
  let : Algebra K B := ((j).toRingHom.comp (algebraMap K S)).toAlgebra
  let : Algebra B K := (emptyInputDiagonalStalkEvaluation K D (j)).toAlgebra
  let hθ := emptyInputDiagonalStalkEvaluation_fixesPoint K D (j) (β) (σₚ)
    (emptyInputSameFerrersPairLocalScale_fixesPoint K D₀ (a) (b) (v) (hσ))
    (emptyInputOriginalMonomialStalk_conjugacy K D hn jX ev)
  let eM := (schemeModuleStalkFunctor X (x)).mapIso eF
  pointTorSemilinearEulerTrace K B (β) hθ
    (eM.hom ≫ (g) ≫ (ModuleCat.restrictScalars (β).toRingHom).map eM.inv) N

omit [IsAlgClosed K] in
/-- The weighted Tor trace is unchanged by the actual graph sign isomorphism. -/
theorem emptyInputOriginalGraphPointSignEuler_eq_matching
    (F : X.Modules) (eF : F ≅ Y) (N : ℕ) :
    emptyInputOriginalGraphPointSignEuler K D hn m jX pW hW ev F eF N =
      emptyInputOriginalPointSignEuler K D hn m jX pW hW ev N := by
  let : Algebra K B := ((j).toRingHom.comp (algebraMap K S)).toAlgebra
  let : Algebra B K := (emptyInputDiagonalStalkEvaluation K D (j)).toAlgebra
  let hθ := emptyInputDiagonalStalkEvaluation_fixesPoint K D (j) (β) (σₚ)
    (emptyInputSameFerrersPairLocalScale_fixesPoint K D₀ (a) (b) (v) (hσ))
    (emptyInputOriginalMonomialStalk_conjugacy K D hn jX ev)
  let eM := (schemeModuleStalkFunctor X (x)).mapIso eF
  let T := ModuleCat.restrictScalars (β).toRingHom
  let Y₀ := (schemeModuleStalkFunctor X (x)).obj (Y)
  let γ : Y₀ ⟶ T.obj Y₀ := (g)
  let act := eM.hom ≫ γ ≫ T.map eM.inv
  have hAct : act ≫ T.map eM.hom = eM.hom ≫ γ := by
    simp only [act, Category.assoc, ← Functor.map_comp, eM.inv_hom_id]
    exact (congrArg (fun k : T.obj Y₀ ⟶ T.obj Y₀ ↦ eM.hom ≫ γ ≫ k) (T.map_id Y₀)).trans
      (congrArg (fun k ↦ eM.hom ≫ k) (Category.comp_id γ))
  change pointTorSemilinearEulerTrace K B (β) hθ act N = pointTorSemilinearEulerTrace K B (β) hθ γ N
  unfold pointTorSemilinearEulerTrace
  exact Finset.sum_congr rfl fun d _ ↦ congrArg (((-1 : K) ^ d) * ·)
    (trace_pointTorSemilinearAction_eq_of_intertwining (algebraMap K B) (β) hθ eM act γ hAct d)

end QtSelection.Geometry.Character
