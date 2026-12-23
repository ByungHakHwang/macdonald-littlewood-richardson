import QtSelection.Geometry.Column.SplittingPairingBaseChange
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Base change of perfect pairings on finite projective algebras

The natural base-change map on the dual of a finite projective module is
an isomorphism. A splitting into a finite free module reduces the dual
comparison to the finite free case. This identifies the transported perfect
pairing with multiplication followed by the extended functional.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Column

variable {R : Type*} [CommRing R]
variable (S : Type*) [CommRing S] [Algebra R S]

/-- The canonical map from the scalar extension of the dual to the dual
of the scalar extension. -/
def dualBaseChangeMap (M : Type*) [AddCommGroup M] [Module R M] :
    S ⊗[R] Module.Dual R M →ₗ[S] Module.Dual S (S ⊗[R] M) :=
  (Module.Dual.baseChange S).liftBaseChange S

private theorem dualBaseChangeMap_natural {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) :
    (f.baseChange S).dualMap.comp (dualBaseChangeMap (R := R) S N) =
      (dualBaseChangeMap (R := R) S M).comp (f.dualMap.baseChange S) := by
  apply (TensorProduct.isBaseChange R (Module.Dual R N) S).algHom_ext
  intro φ
  apply (TensorProduct.isBaseChange R M S).algHom_ext
  intro x
  simp [dualBaseChangeMap, LinearMap.dualMap_apply]

private theorem dualBaseChangeMap_bijective_free (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] :
    Function.Bijective (dualBaseChangeMap (R := R) S M) := by
  let e := (TensorProduct.isBaseChange R M S).toDualBaseChange
  have hMap : e.toLinearMap = dualBaseChangeMap (R := R) S M := by
    apply (TensorProduct.isBaseChange R (Module.Dual R M) S).algHom_ext
    intro φ
    apply (TensorProduct.isBaseChange R M S).algHom_ext
    intro x
    change (TensorProduct.isBaseChange R M S).toDualBaseChange ((1 : S) ⊗ₜ[R] φ)
      (TensorProduct.mk R S M 1 x) = _
    rw [IsBaseChange.toDualBaseChange_tmul]
    simp [dualBaseChangeMap, Algebra.smul_def]
  rw [← hMap]
  exact e.bijective

/-- The canonical map from a finite projective module's base-changed dual
to the dual of its base change is an isomorphism. -/
theorem dualBaseChangeMap_bijective_projective (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Projective R M] [Module.Finite R M] :
    Function.Bijective (dualBaseChangeMap (R := R) S M) := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  have hLeft : g.dualMap.comp f.dualMap = LinearMap.id := by
    rw [LinearMap.dualMap_comp_dualMap g f, hfg, LinearMap.dualMap_id]
  have hLeftBC : (g.dualMap.baseChange S).comp (f.dualMap.baseChange S) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hLeft, LinearMap.baseChange_id]
  have hRightBC : (g.baseChange S).dualMap.comp (f.baseChange S).dualMap = LinearMap.id := by
    rw [LinearMap.dualMap_comp_dualMap, ← LinearMap.baseChange_comp, hfg,
      LinearMap.baseChange_id, LinearMap.dualMap_id]
  have hFree := dualBaseChangeMap_bijective_free (R := R) S (Fin n → R)
  constructor
  · intro x y hxy
    apply LinearMap.injective_of_comp_eq_id _ _ hLeftBC
    apply hFree.1
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← dualBaseChangeMap_natural,
      LinearMap.comp_apply, LinearMap.comp_apply, hxy]
  · intro φ
    obtain ⟨y, hy⟩ := hFree.2 ((f.baseChange S).dualMap φ)
    refine ⟨g.dualMap.baseChange S y, ?_⟩
    rw [← LinearMap.comp_apply, ← dualBaseChangeMap_natural, LinearMap.comp_apply, hy,
      ← LinearMap.comp_apply, hRightBC, LinearMap.id_apply]

variable {A : Type*} [CommRing A] [Algebra R A] [Module.Projective R A] [Module.Finite R A]

/-- A perfect multiplication pairing on a finite projective algebra is
preserved by arbitrary change of coefficients. -/
theorem splittingProductPairing_bijective_baseChange_of_finite_projective
    (τ : A →ₗ[R] R) (hτ : Function.Bijective (splittingProductPairing τ)) :
    Function.Bijective (splittingProductPairing (Module.Dual.baseChange S τ)) := by
  let e : A ≃ₗ[R] Module.Dual R A := LinearEquiv.ofBijective (splittingProductPairing τ) hτ
  let d := LinearEquiv.ofBijective (dualBaseChangeMap (R := R) S A)
    (dualBaseChangeMap_bijective_projective (R := R) S A)
  let p := (e.baseChange R S A (Module.Dual R A)).trans d
  have hPairing : p.toLinearMap = splittingProductPairing (Module.Dual.baseChange S τ) := by
    apply (TensorProduct.isBaseChange R A S).algHom_ext
    intro x
    apply (TensorProduct.isBaseChange R A S).algHom_ext
    intro y
    simp [p, e, d, dualBaseChangeMap, LinearEquiv.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  rw [← hPairing]
  exact p.bijective

omit [Module.Projective R A] in
/-- Over a Noetherian base, a perfect pairing on a finite flat algebra
remains perfect after every extension of the coefficient ring. -/
theorem splittingProductPairing_bijective_baseChange_of_finite_flat
    [IsNoetherianRing R] [Module.Flat R A]
    (τ : A →ₗ[R] R) (hτ : Function.Bijective (splittingProductPairing τ)) :
    Function.Bijective (splittingProductPairing (Module.Dual.baseChange S τ)) := by
  let : Module.FinitePresentation R A := Module.finitePresentation_of_finite R A
  let : Module.Projective R A := Module.Flat.projective_of_finitePresentation
  exact splittingProductPairing_bijective_baseChange_of_finite_projective S τ hτ

end QtSelection.Geometry.Character
