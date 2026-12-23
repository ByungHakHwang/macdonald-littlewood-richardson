import QtSelection.Algebra.SplitComplexDeterminant
import QtSelection.Geometry.Canonical.SmoothClosedImmersionCotangent

/-!
# Determinant adjunction for the cotangent sequence of a closed immersion
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Algebra

variable {R C T Q : Type*} [CommRing R]
  [AddCommGroup C] [Module R C] [AddCommGroup T] [Module R T] [AddCommGroup Q] [Module R Q]
  {r s : ℕ}

/-- In a split exact sequence, the quotient determinant is the ambient
determinant tensored with the dual of the submodule determinant. -/
def splitCotangentAdjunction (b : Module.Basis (Fin r) R C) (c : Module.Basis (Fin s) R Q)
    (e : T ≃ₗ[R] C × Q) :
    (⋀[R]^s Q) ≃ₗ[R] (⋀[R]^(r + s) T) ⊗[R] Module.Dual R (⋀[R]^r C) :=
  (TensorProduct.lid R (⋀[R]^s Q)).symm ≪≫ₗ
    (determinantDualEvaluation b).symm.rTensor (⋀[R]^s Q) ≪≫ₗ
    TensorProduct.assoc R _ _ _ ≪≫ₗ
    (splitDeterminantLineEquiv b c e).lTensor (⋀[R]^r (Module.Dual R C)) ≪≫ₗ
    (exteriorDualEquivOfBasis b r).rTensor (⋀[R]^(r + s) T) ≪≫ₗ
    TensorProduct.comm R _ _

/-- Determinant adjunction depends only on the exact sequence. -/
theorem splitCotangentAdjunction_eq (b b' : Module.Basis (Fin r) R C)
    (c c' : Module.Basis (Fin s) R Q) (e e' : T ≃ₗ[R] C × Q)
    (hi : ∀ z, e.symm (z, 0) = e'.symm (z, 0)) (hp : ∀ z, (e z).2 = (e' z).2) :
    splitCotangentAdjunction b c e = splitCotangentAdjunction b' c' e' := by
  unfold splitCotangentAdjunction
  rw [determinantDualEvaluation_eq b b', splitDeterminantLineEquiv_eq b b' c c' e e' hi hp,
    exteriorDualEquivOfBasis_eq b b']

/-- Adjunction wedges an ordered submodule frame before the quotient frame
and uses the dual determinant of the submodule frame. -/
theorem splitCotangentAdjunction_apply (b : Module.Basis (Fin r) R C)
    (c : Module.Basis (Fin s) R Q) (e : T ≃ₗ[R] C × Q) (w : ⋀[R]^s Q) :
    splitCotangentAdjunction b c e w =
      splitDeterminantLineEquiv b c e ((topExteriorBasis b) () ⊗ₜ[R] w) ⊗ₜ[R]
        exteriorDualEquivOfBasis b r ((topExteriorBasis b.dualBasis) ()) := by
  have hInv : (determinantDualEvaluation b).symm (1 : R) =
      (topExteriorBasis b.dualBasis) () ⊗ₜ[R] (topExteriorBasis b) () :=
    (LinearEquiv.symm_apply_eq _).mpr (determinantDualEvaluation_basis_tmul b).symm
  simp only [splitCotangentAdjunction, LinearEquiv.trans_apply, TensorProduct.lid_symm_apply,
    LinearEquiv.rTensor_tmul, hInv, TensorProduct.assoc_tmul, LinearEquiv.lTensor_tmul,
    TensorProduct.comm_tmul]

/-- The wedge formula for adjunction holds for every family of lifts of the
quotient frame through the given exact sequence. -/
theorem splitCotangentAdjunction_ιMulti (b : Module.Basis (Fin r) R C)
    (c : Module.Basis (Fin s) R Q) (e : T ≃ₗ[R] C × Q)
    (f : C →ₗ[R] T) (g : T →ₗ[R] Q)
    (hi : ∀ z, e.symm (z, 0) = f z) (hp : ∀ z, g z = (e z).2)
    (lift : Fin s → T) (hlift : ∀ i, g (lift i) = c i) :
    splitCotangentAdjunction b c e (exteriorPower.ιMulti R s c) =
      exteriorPower.ιMulti R (r + s) (Fin.append (f ∘ b) lift) ⊗ₜ[R]
        exteriorDualEquivOfBasis b r ((topExteriorBasis b.dualBasis) ()) := by
  have hI : Function.Injective f := by
    intro z w hzw
    exact congrArg Prod.fst (e.symm.injective ((hi z).trans (hzw.trans (hi w).symm)))
  have hExact : Function.Exact f g := by
    intro y
    constructor
    · intro hy
      refine ⟨(e y).1, ?_⟩
      rw [← hi]
      apply e.injective
      rw [e.apply_symm_apply]
      exact Prod.ext rfl ((hp y).symm.trans hy).symm
    · rintro ⟨z, rfl⟩
      rw [← hi, hp, e.apply_symm_apply]
  let l := c.constr R lift
  have hl : g.comp l = LinearMap.id := by
    apply c.ext
    intro i
    rw [LinearMap.comp_apply, Module.Basis.constr_basis, LinearMap.id_apply]
    exact hlift i
  let e' := (hExact.splitSurjectiveEquiv hI) ⟨l, hl⟩
  have hLeft (w : C) : e'.val.symm (w, 0) = f w :=
    (LinearMap.congr_fun e'.property.1 w).symm
  have hRight (w : Q) : e'.val.symm (0, w) = l w := by
    change f 0 + l w = l w
    rw [map_zero, zero_add]
  rw [splitCotangentAdjunction_eq b b c c e e'.val (fun z ↦ (hi z).trans (hLeft z).symm)
      (fun z ↦ (hp z).symm.trans (LinearMap.congr_fun e'.property.2 z)),
    splitCotangentAdjunction_apply, topExteriorBasis_apply]
  change splitDeterminantLineMap r s e'.val
    (exteriorPower.ιMulti R r b ⊗ₜ[R] exteriorPower.ιMulti R s c) ⊗ₜ[R] _ = _
  rw [splitDeterminantLineMap_ιMulti_tmul]
  apply congrArg (fun z ↦ z ⊗ₜ[R] exteriorDualEquivOfBasis b r ((topExteriorBasis b.dualBasis) ()))
  apply congrArg (exteriorPower.ιMulti R (r + s))
  funext i
  refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) i
  · simp only [Function.comp_apply, Fin.append_left, LinearMap.inl_apply, hLeft]
  · simp only [Function.comp_apply, Fin.append_right, LinearMap.inr_apply, hRight]
    exact c.constr_basis R lift k

end QtSelection.Algebra

namespace QtSelection.Geometry

open AlgebraicGeometry CategoryTheory KaehlerDifferential
open QtSelection.Algebra

universe u

end QtSelection.Geometry
