import QtSelection.Geometry.Column.ShiftedVariableRegular
import QtSelection.Geometry.Character.KoszulScalarResolution
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# A polynomial-ring resolution of an evaluation algebra
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory RingTheory.Sequence
open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

open Column MvPolynomial

universe u


variable (K B : Type u) [CommRing K] [CommRing B] [Algebra K B] {n : ℕ}

local notation "P" => MvPolynomial (Fin n) K
local notation "D" => P ⊗[K] B

/-- An evaluation algebra as a module over the polynomial ring. -/
abbrev polynomialEvaluationModule (b : Fin n → B) : ModuleCat.{u} P :=
  let : Algebra P B := (aeval b : P →ₐ[K] B).toRingHom.toAlgebra
  ModuleCat.of P B

/-- The shifted coordinate equations in the polynomial extension of the
coefficient algebra. -/
def polynomialShiftEquations (b : Fin n → B) (i : Fin n) : D :=
  (X i : P) ⊗ₜ[K] (1 : B) - (1 : P) ⊗ₜ[K] b i

/-- The extension of the polynomial ring to the coefficient algebra. -/
def polynomialShiftTensorEquiv : D ≃ₐ[K] MvPolynomial (Fin n) B :=
  (Algebra.TensorProduct.comm K P B).trans ((MvPolynomial.algebraTensorAlgEquiv K B).restrictScalars K)

@[simp]
theorem polynomialShiftTensorEquiv_tmul (p : P) (b : B) :
    polynomialShiftTensorEquiv K B (p ⊗ₜ[K] b) = b • MvPolynomial.map (algebraMap K B) p :=
  MvPolynomial.algebraTensorAlgEquiv_tmul K B b p

@[simp]
theorem polynomialShiftTensorEquiv_equation (b : Fin n → B) (i : Fin n) :
    polynomialShiftTensorEquiv K B (polynomialShiftEquations K B b i) = X i - C (b i) := by
  rw [polynomialShiftEquations, map_sub, polynomialShiftTensorEquiv_tmul, polynomialShiftTensorEquiv_tmul]
  simp [Algebra.smul_def]

/-- The shifted coordinates in the polynomial coefficient algebra are a
weakly regular sequence. -/
theorem polynomialShiftEquations_isWeaklyRegular (b : Fin n → B) :
    IsWeaklyRegular D (List.ofFn (polynomialShiftEquations K B b)) := by
  let e := (polynomialShiftTensorEquiv (n := n) K B).toRingEquiv
  let a := polynomialShiftEquations K B b
  have h := e.toAddEquiv.isWeaklyRegular_congr (as := List.ofFn a) (bs := (List.ofFn a).map e)
    (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ x ↦ e.map_mul r x))
  have hm : (List.ofFn a).map e = List.ofFn (fun i ↦ X i - C (b i)) :=
    (List.ofFn_comp' a e).symm.trans (congrArg List.ofFn (funext (polynomialShiftTensorEquiv_equation K B b)))
  exact h.mpr (hm.symm ▸ shiftedVariables_isWeaklyRegular b)

private theorem polynomialShiftIdeal_map (b : Fin n → B) :
    (Ideal.span (Set.range (finEquations (polynomialShiftEquations K B b)))).map
        (polynomialShiftTensorEquiv K B).toRingHom =
      Ideal.span (Set.range fun i : Fin n ↦ X i - C (b i)) := by
  rw [Ideal.map_span]
  apply congrArg Ideal.span
  ext p
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i.down, (polynomialShiftTensorEquiv_equation K B b i.down).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨polynomialShiftEquations K B b i, ⟨ULift.up i, rfl⟩,
      polynomialShiftTensorEquiv_equation K B b i⟩

/-- The quotient of the shifted coordinate equations is the actual module
whose polynomial action is defined by evaluation. -/
def polynomialShiftQuotientIso (b : Fin n → B) :
    restrictedQuotient P (polynomialShiftEquations K B b) ≅ polynomialEvaluationModule K B b := by
  let I : Ideal D := Ideal.span (Set.range (finEquations (polynomialShiftEquations K B b)))
  let J : Ideal (MvPolynomial (Fin n) B) := Ideal.span (Set.range fun i : Fin n ↦ X i - C (b i))
  let e := polynomialShiftTensorEquiv (n := n) K B
  let m := MvPolynomial.mapAlgHom (σ := Fin n) (Algebra.ofId K B)
  let eval : P →ₐ[K] B := aeval b
  let : Algebra P B := eval.toRingHom.toAlgebra
  have heval : ((aeval b : MvPolynomial (Fin n) B →ₐ[B] B).restrictScalars K).comp m = eval := by
    apply MvPolynomial.algHom_ext
    intro i
    change (aeval b : MvPolynomial (Fin n) B →ₐ[B] B) (MvPolynomial.map (algebraMap K B) (X i)) =
      (aeval b : P →ₐ[K] B) (X i)
    rw [MvPolynomial.map_X, aeval_X, aeval_X]
  let q := Ideal.quotientEquiv I J e.toRingEquiv (polynomialShiftIdeal_map K B b).symm
  let f : (D ⧸ I) ≃ₐ[P] B :=
    { q.trans (shiftedVariableQuotientEquiv b).toRingEquiv with
      commutes' := fun p ↦ by
        change shiftedVariableQuotientEquiv b (q (Ideal.Quotient.mk I (p ⊗ₜ[K] (1 : B)))) = eval p
        rw [show q (Ideal.Quotient.mk I (p ⊗ₜ[K] (1 : B))) = Ideal.Quotient.mk J (e (p ⊗ₜ[K] (1 : B))) from rfl,
          shiftedVariableQuotientEquiv_mk]
        have ht : e (p ⊗ₜ[K] (1 : B)) = m p := by
          rw [polynomialShiftTensorEquiv_tmul, one_smul]
          rfl
        rw [ht]
        exact DFunLike.congr_fun heval p }
  let f' : restrictedQuotient P (polynomialShiftEquations K B b) ≃ₗ[P] polynomialEvaluationModule K B b :=
    { f.toAddEquiv with
      map_smul' := fun p z ↦ by
        change f ((algebraMap P D p) • (show D ⧸ I from z)) = p • f z
        rw [IsScalarTower.algebraMap_smul D]
        exact f.toLinearEquiv.map_smul p z }
  exact f'.toModuleIso

/-- A coefficient algebra projective over the ground ring is resolved by
the shifted-variable Koszul complex over the polynomial ring. -/
def torPolynomialEvaluationIsoScalarTensorHomology [Module.Projective K B] (b : Fin n → B)
    (M : ModuleCat.{u} P) (d : ℕ) :
    ((Tor (ModuleCat.{u} P) d).obj M).obj (polynomialEvaluationModule K B b) ≅
      (scalarTensorComplex P (polynomialShiftEquations K B b) M).homology d := by
  let : Module.Projective P D := Module.Projective.tensorProduct
  exact ((Tor (ModuleCat.{u} P) d).obj M).mapIso (polynomialShiftQuotientIso K B b).symm ≪≫
    torIsoScalarTensorComplexHomology P (polynomialShiftEquations K B b)
      (polynomialShiftEquations_isWeaklyRegular K B b) M d

end QtSelection.Geometry.Koszul
