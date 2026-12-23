import QtSelection.Algebra.SplitComplexBaseChange
import QtSelection.Geometry.Canonical.SmoothClosedImmersionAdjunction

/-!
# Coefficient extension of determinant adjunction
-/

noncomputable section

open Module
open scoped TensorProduct

namespace QtSelection.Algebra

section Exterior

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- Exterior powers of a scalar-extension map are scalar-extension maps. -/
theorem exteriorCoefficientMap_isBaseChange {u : M →ₗ[R] N} (h : IsBaseChange A u) (n : ℕ) :
    IsBaseChange A (exteriorCoefficientMap (A := A) n u) := by
  refine IsBaseChange.of_equiv ((exteriorPowerBaseChange R A M n).trans (exteriorMapEquiv n h.equiv)) ?_
  intro z
  have hu : (h.equiv.toLinearMap.restrictScalars R).comp (TensorProduct.mk R A M 1) = u := by
    ext m
    change h.equiv ((1 : A) ⊗ₜ[R] m) = u m
    rw [h.equiv_tmul, one_smul]
  simpa only [LinearEquiv.trans_apply, hu] using (exteriorCoefficientMap_of_equiv n h.equiv z).symm

private theorem topExteriorBasis_coefficient {u : M →ₗ[R] N} (h : IsBaseChange A u) {r : ℕ}
    (b : Basis (Fin r) R M) :
    exteriorCoefficientMap (A := A) r u (topExteriorBasis b ()) = topExteriorBasis (h.basis b) () := by
  rw [topExteriorBasis_apply, topExteriorBasis_apply, exteriorCoefficientMap_ιMulti]
  apply congrArg (exteriorPower.ιMulti A r)
  funext i
  exact (h.basis_apply b i).symm

private theorem dualTopExteriorBasis_coefficient {u : M →ₗ[R] N} (h : IsBaseChange A u) {r : ℕ}
    (b : Basis (Fin r) R M) :
    (exteriorCoefficientMap_isBaseChange h r).toDual
        (exteriorDualEquivOfBasis b r (topExteriorBasis b.dualBasis ())) =
      exteriorDualEquivOfBasis (h.basis b) r (topExteriorBasis (h.basis b).dualBasis ()) := by
  apply (topExteriorBasis (h.basis b)).ext
  rintro ⟨⟩
  rw [← topExteriorBasis_coefficient h b, IsBaseChange.toDual_comp_apply, topExteriorBasis_coefficient]
  change algebraMap R A (determinantDualEvaluation b
      (topExteriorBasis b.dualBasis () ⊗ₜ[R] topExteriorBasis b ())) =
    determinantDualEvaluation (h.basis b)
      (topExteriorBasis (h.basis b).dualBasis () ⊗ₜ[A] topExteriorBasis (h.basis b) ())
  rw [determinantDualEvaluation_basis_tmul, determinantDualEvaluation_basis_tmul, map_one]

end Exterior

section Exact

variable {R A C T Q C' T' Q' : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup C] [Module R C] [AddCommGroup T] [Module R T] [AddCommGroup Q] [Module R Q]
  [AddCommGroup C'] [Module R C'] [Module A C'] [IsScalarTower R A C']
  [AddCommGroup T'] [Module R T'] [Module A T'] [IsScalarTower R A T']
  [AddCommGroup Q'] [Module R Q'] [Module A Q'] [IsScalarTower R A Q']
  {r s : ℕ}

local notation "extMap" => exteriorCoefficientMap (A := A)

/-- Adjunction commutes with coefficient extension of the exact sequence.
The two splittings can be chosen independently. -/
theorem splitCotangentAdjunction_coefficient_of_exact
    (b : Basis (Fin r) R C) (c : Basis (Fin s) R Q) (e : T ≃ₗ[R] C × Q)
    (e' : T' ≃ₗ[A] C' × Q')
    {u : C →ₗ[R] C'} (hu : IsBaseChange A u) (f : T →ₗ[R] T')
    {v : Q →ₗ[R] Q'} (hv : IsBaseChange A v)
    (hi : ∀ x, f (e.symm (x, 0)) = e'.symm (u x, 0))
    (hp : ∀ x, (e' (f x)).2 = v (e x).2) (w : ⋀[R]^s Q) :
    splitCotangentAdjunction (hu.basis b) (hv.basis c) e' (extMap s v w) =
      tensorCoefficientMap (A := A) (extMap (r + s) f) (exteriorCoefficientMap_isBaseChange hu r).toDual
        (splitCotangentAdjunction b c e w) := by
  let b' := hu.basis b
  let c' := hv.basis c
  let d := (exteriorCoefficientMap_isBaseChange hu r).toDual
  let left := ((splitCotangentAdjunction b' c' e').toLinearMap.restrictScalars R).comp (extMap s v)
  let right := (tensorCoefficientMap (A := A) (extMap (r + s) f) d).comp
    (splitCotangentAdjunction b c e).toLinearMap
  have hcomm : left = right := by
    apply (topExteriorBasis c).ext
    rintro ⟨⟩
    change splitCotangentAdjunction b' c' e' (extMap s v (topExteriorBasis c ())) =
      tensorCoefficientMap (A := A) (extMap (r + s) f) d
        (splitCotangentAdjunction b c e (topExteriorBasis c ()))
    rw [topExteriorBasis_coefficient hv c, topExteriorBasis_apply, topExteriorBasis_apply]
    let i := e.symm.toLinearMap.comp (LinearMap.inl R C Q)
    let p := (LinearMap.snd R C Q).comp e.toLinearMap
    let i' := e'.symm.toLinearMap.comp (LinearMap.inl A C' Q')
    let p' := (LinearMap.snd A C' Q').comp e'.toLinearMap
    let ℓ : Fin s → T := fun j ↦ e.symm (0, c j)
    have hpℓ (j : Fin s) : p (ℓ j) = c j := by
      change (e (e.symm (0, c j))).2 = c j
      rw [e.apply_symm_apply]
    have hpℓ' (j : Fin s) : p' ((f ∘ ℓ) j) = c' j := by
      change (e' (f (ℓ j))).2 = c' j
      rw [hp, show (e (ℓ j)).2 = c j from hpℓ j]
      exact (hv.basis_apply c j).symm
    rw [splitCotangentAdjunction_ιMulti b c e i p (fun _ ↦ rfl) (fun _ ↦ rfl) ℓ hpℓ,
      splitCotangentAdjunction_ιMulti b' c' e' i' p' (fun _ ↦ rfl) (fun _ ↦ rfl) (f ∘ ℓ) hpℓ',
      tensorCoefficientMap_tmul, exteriorCoefficientMap_ιMulti, dualTopExteriorBasis_coefficient hu b]
    apply congrArg (fun y ↦ y ⊗ₜ[A] exteriorDualEquivOfBasis b' r (topExteriorBasis b'.dualBasis ()))
    apply congrArg (exteriorPower.ιMulti A (r + s))
    funext j
    refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
    · simp only [Function.comp_apply, Fin.append_left]
      rw [show b' k = u (b k) from hu.basis_apply b k]
      exact (hi (b k)).symm
    · simp only [Function.comp_apply, Fin.append_right]
  exact LinearMap.congr_fun hcomm w

end Exact

end QtSelection.Algebra
