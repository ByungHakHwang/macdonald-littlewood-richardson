import QtSelection.Geometry.Column.TanisakiOrbitFamily
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Rank of the finite orbit family

Over the parameter ring the orbit algebra is a finite free submodule of
the product of polynomial rings. The fibre at one contains every orbit
function by interpolation, giving the rank and the dimension at zero.
-/

universe u

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas

variable (K : Type u) [Field K] (μ : YoungDiagram) {H : ℕ} (z : Fin H → K)

local notation "P" => Polynomial K
private abbrev familyOrbit (μ : YoungDiagram) (H : ℕ) := TanisakiOrbit.{u} μ H

local notation "O" => familyOrbit μ H
private abbrev familyRing (z : Fin H → K) := tanisakiOrbitFamily.{u, u} K μ z

local notation "A" => familyRing K μ z

instance tanisakiOrbitFamily_finite : Module.Finite P A :=
  Module.Finite.of_injective (tanisakiOrbitFamilySubalgebra.{u, u} K μ z).val.toLinearMap
    Subtype.val_injective

instance tanisakiOrbitFamily_free : Module.Free P A := by
  let i := (tanisakiOrbitFamilySubalgebra.{u, u} K μ z).val.toLinearMap
  have : Module.IsTorsionFree P A :=
    (show Function.Injective i from Subtype.val_injective).moduleIsTorsionFree i (by simp)
  infer_instance

/-- The ideal of the fibre at a chosen parameter. -/
def tanisakiOrbitParameterIdeal (t : K) : Ideal A :=
  (Ideal.span ({Polynomial.X - Polynomial.C t} : Set P)).map (algebraMap P A)

theorem tanisakiOrbitParameterIdeal_eq_span (t : K) :
    tanisakiOrbitParameterIdeal K μ z t =
      Ideal.span ({algebraMap P A (Polynomial.X - Polynomial.C t)} : Set A) := by
  rw [tanisakiOrbitParameterIdeal, Ideal.map_span, Set.image_singleton]

private def parameterFiberBasis (t : K) :
    Module.Basis (Unit × Module.Free.ChooseBasisIndex P A) K (A ⧸ tanisakiOrbitParameterIdeal K μ z t) := by
  let I := Ideal.span ({Polynomial.X - Polynomial.C t} : Set P)
  let B := P ⧸ I
  let e₁ := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I).restrictScalars K
  let e₂ := (Algebra.TensorProduct.comm P A B).restrictScalars K
  let e := e₁.trans e₂
  let bB : Module.Basis Unit K B :=
    (Module.Basis.singleton Unit K).map (Polynomial.quotientSpanXSubCAlgEquiv t).symm.toLinearEquiv
  let bA := Module.Free.chooseBasis P A
  exact (bB.smulTower (bA.baseChange B)).map e.symm.toLinearEquiv

private theorem finrank_parameterFiber (t : K) :
    Module.finrank K (A ⧸ tanisakiOrbitParameterIdeal K μ z t) = Module.finrank P A := by
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex P A)
  rw [Module.finrank_eq_card_basis (parameterFiberBasis K μ z t),
    Module.finrank_eq_card_basis (Module.Free.chooseBasis P A), Fintype.card_prod,
    Fintype.card_unit, one_mul]

private def familyEvaluation (t : K) : A →ₐ[K] (O → K) :=
  (AlgHom.pi (fun a : O ↦ (Polynomial.aeval t).comp (Pi.evalAlgHom K (fun _ : O ↦ P) a))).comp
    ((tanisakiOrbitFamilySubalgebra.{u, u} K μ z).val.restrictScalars K)

private theorem familyEvaluation_one_surjective (hz : Function.Injective z) :
    Function.Surjective (familyEvaluation K μ z 1) := by
  let f := MvPolynomial.aeval (R := K) (tanisakiOrbitFamilyCoordinate.{u, u} K μ z)
  have h : (familyEvaluation K μ z 1).comp f = tanisakiOrbitEval K μ z := by
    apply MvPolynomial.algHom_ext
    intro i
    funext a
    simp only [f, AlgHom.comp_apply, tanisakiOrbitEval_apply, MvPolynomial.aeval_X, Function.comp_apply]
    change (Polynomial.X * Polynomial.C (z (a.val i))).eval 1 = z (a.val i)
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, one_mul]
  intro g
  obtain ⟨p, hp⟩ := tanisakiOrbitEval_surjective K μ z hz g
  exact ⟨f p, (DFunLike.congr_fun h p).trans hp⟩

/-- Evaluate an element of the parameter fibre on the scaled assignments. -/
def tanisakiOrbitFiberEval (t : K) :
    (A ⧸ tanisakiOrbitParameterIdeal K μ z t) →ₐ[K] (O → K) :=
  Ideal.Quotient.liftₐ (tanisakiOrbitParameterIdeal K μ z t) (familyEvaluation K μ z t) <| by
    have h : tanisakiOrbitParameterIdeal K μ z t ≤ RingHom.ker (familyEvaluation K μ z t).toRingHom := by
      rw [tanisakiOrbitParameterIdeal_eq_span, Ideal.span_singleton_le_iff_mem]
      change familyEvaluation K μ z t (algebraMap P A (Polynomial.X - Polynomial.C t)) = 0
      funext a
      change (Polynomial.X - Polynomial.C t).eval t = 0
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
    exact fun p hp ↦ h hp

theorem tanisakiOrbitFiberEval_one_surjective (hz : Function.Injective z) :
    Function.Surjective (tanisakiOrbitFiberEval K μ z 1) := by
  intro g
  obtain ⟨p, hp⟩ := familyEvaluation_one_surjective K μ z hz g
  exact ⟨Ideal.Quotient.mk (tanisakiOrbitParameterIdeal K μ z 1) p, hp⟩

/-- The orbit family has rank equal to the number of labelled assignments. -/
theorem finrank_tanisakiOrbitFamily (hz : Function.Injective z) :
    Module.finrank P A = Fintype.card (TanisakiOrbit.{u} μ H) := by
  apply le_antisymm
  · rw [← Module.finrank_pi (R := P) (ι := TanisakiOrbit.{u} μ H)]
    exact LinearMap.finrank_le_finrank_of_injective
      (f := (tanisakiOrbitFamilySubalgebra.{u, u} K μ z).val.toLinearMap) Subtype.val_injective
  · have : Module.Finite K (A ⧸ tanisakiOrbitParameterIdeal K μ z 1) :=
      Module.Finite.of_basis (parameterFiberBasis K μ z 1)
    rw [← finrank_tanisakiOrbitFunctions K μ H, ← finrank_parameterFiber K μ z 1]
    exact LinearMap.finrank_le_finrank_of_surjective
      (f := (tanisakiOrbitFiberEval K μ z 1).toLinearMap)
      (tanisakiOrbitFiberEval_one_surjective K μ z hz)

/-- The parameter-one fibre is the full function algebra of the orbit. -/
def tanisakiOrbitFiberEvalOneEquiv (hz : Function.Injective z) :
    (A ⧸ tanisakiOrbitParameterIdeal K μ z 1) ≃ₐ[K] (O → K) := by
  have : FiniteDimensional K (A ⧸ tanisakiOrbitParameterIdeal K μ z 1) :=
    Module.Finite.of_basis (parameterFiberBasis K μ z 1)
  have hdim : Module.finrank K (A ⧸ tanisakiOrbitParameterIdeal K μ z 1) =
      Module.finrank K (O → K) := by
    rw [finrank_parameterFiber K μ z, finrank_tanisakiOrbitFamily K μ z hz,
      finrank_tanisakiOrbitFunctions K μ H]
  refine AlgEquiv.ofBijective (tanisakiOrbitFiberEval K μ z 1) ⟨?_, ?_⟩
  · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (tanisakiOrbitFiberEval K μ z 1).toLinearMap)).mpr
      (tanisakiOrbitFiberEval_one_surjective K μ z hz)
  · exact tanisakiOrbitFiberEval_one_surjective K μ z hz

@[simp]
theorem tanisakiOrbitFiberEval_mk_apply (t : K) (p : A) (a : O) :
    tanisakiOrbitFiberEval K μ z t (Ideal.Quotient.mk (tanisakiOrbitParameterIdeal K μ z t) p) a =
      (p.val a).eval t :=
  rfl

@[simp]
theorem tanisakiOrbitFiberEvalOneEquiv_mk_apply (hz : Function.Injective z) (p : A) (a : O) :
    tanisakiOrbitFiberEvalOneEquiv K μ z hz
      (Ideal.Quotient.mk (tanisakiOrbitParameterIdeal K μ z 1) p) a = (p.val a).eval 1 :=
  rfl

theorem tanisakiOrbitParameterIdeal_zero :
    tanisakiOrbitParameterIdeal K μ z 0 = tanisakiOrbitSpecialFiberIdeal.{u, u} K μ z := by
  rw [tanisakiOrbitParameterIdeal_eq_span, Polynomial.C_0, sub_zero, tanisakiOrbitSpecialFiberIdeal]

/-- The parameter-zero fibre has dimension equal to the orbit cardinality. -/
theorem finrank_tanisakiOrbitSpecialFiber (hz : Function.Injective z) :
    Module.finrank K (tanisakiOrbitSpecialFiber.{u, u} K μ z) = Fintype.card (TanisakiOrbit.{u} μ H) := by
  rw [← finrank_tanisakiOrbitFamily K μ z hz]
  change Module.finrank K (A ⧸ tanisakiOrbitSpecialFiberIdeal.{u, u} K μ z) = Module.finrank P A
  rw [← tanisakiOrbitParameterIdeal_zero K μ z]
  exact finrank_parameterFiber K μ z 0

end QtSelection.Geometry.Column
