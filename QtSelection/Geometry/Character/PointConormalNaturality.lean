import QtSelection.Geometry.Character.PointConormalCotangent

/-!
# Functoriality of the conormal fiber comparison

An algebra map preserving the chosen points and defining ideals acts
covariantly on conormal fibers. This map is the dual of the pullback on
normal tangent quotients under the pointwise conormal comparison.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Character

open TraceBridge

variable {K A B A' B' : Type*} [Field K] [CommRing A] [CommRing B]
  [CommRing A'] [CommRing B'] [Algebra K A] [Algebra K B] [Algebra K A'] [Algebra K B']

/-- Pull a point derivation back along a map that carries the given point to
the specified point in the target. -/
def pullbackPointDerivation {p : A →ₐ[K] K} {p' : A' →ₐ[K] K}
    (a : A →ₐ[K] A') (hp : p'.comp a = p) :
    PointDerivation p' →ₗ[K] PointDerivation p := by
  letI : Algebra A K := p.toRingHom.toAlgebra
  refine
    { toFun := fun D ↦ dualPointDerivation p ((dualPointOfDerivation p' D).comp a) (by
        rw [← AlgHom.comp_assoc, dualPointOfDerivation_reduces, hp])
      map_add' := fun D E ↦ Derivation.ext (fun _ ↦ rfl)
      map_smul' := fun c D ↦ Derivation.ext (fun _ ↦ rfl) }

@[simp] theorem pullbackPointDerivation_apply {p : A →ₐ[K] K} {p' : A' →ₐ[K] K}
    (a : A →ₐ[K] A') (hp : p'.comp a = p) (D : PointDerivation p') (x : A) :
    pullbackPointDerivation a hp D x = D (a x) :=
  rfl

variable {f : A →ₐ[K] B} {e : B →ₐ[K] K} {f' : A' →ₐ[K] B'} {e' : B' →ₐ[K] K}
variable (a : A →ₐ[K] A') (hp : (e'.comp f').comp a = e.comp f)
  (hi : ∀ x : RingHom.ker f.toRingHom, f' (a x) = 0)

/-- A pointed map sending one defining ideal into the other induces a
linear map on their conormal fibers. -/
def mapPointConormalFiber : PointConormalFiber f e →ₗ[K] PointConormalFiber f' e' := by
  letI : Algebra A K := (e.comp f).toRingHom.toAlgebra
  letI : Algebra A' K := (e'.comp f').toRingHom.toAlgebra
  letI m : Module A (PointConormalFiber f' e') := Module.compHom _ (algebraMap A K)
  letI t : IsScalarTower A K (PointConormalFiber f' e') := by
    constructor
    intro r c x
    change (e (f r) * c) • x = e (f r) • c • x
    exact mul_smul _ _ _
  let j (x : RingHom.ker f.toRingHom) : RingHom.ker f'.toRingHom := ⟨a x, hi x⟩
  refine @LinearMap.liftBaseChange A (RingHom.ker f.toRingHom)
    (PointConormalFiber f' e') K _ _ _ _ _ _ m _ t
    { toFun := fun x ↦ 1 ⊗ₜ[A'] j x
      map_add' := ?_
      map_smul' := ?_ }
  · intro x y
    have h : j (x + y) = j x + j y := Subtype.ext (map_add a _ _)
    rw [h, TensorProduct.tmul_add]
  · intro r x
    have h : j (r • x) = a r • j x := Subtype.ext (map_mul a _ _)
    rw [h, TensorProduct.tmul_smul]
    change (e' (f' (a r)) * 1) ⊗ₜ[A'] j x = (e (f r) * 1) ⊗ₜ[A'] j x
    rw [show e' (f' (a r)) = e (f r) from AlgHom.congr_fun hp r]

@[simp] theorem mapPointConormalFiber_tmul (c : K) (x : RingHom.ker f.toRingHom) :
    let : Algebra A K := (e.comp f).toRingHom.toAlgebra
    let : Algebra A' K := (e'.comp f').toRingHom.toAlgebra
    mapPointConormalFiber a hp hi (c ⊗ₜ[A] x) =
      c ⊗ₜ[A'] (⟨a x, hi x⟩ : RingHom.ker f'.toRingHom) := by
  let : Algebra A K := (e.comp f).toRingHom.toAlgebra
  let : Algebra A' K := (e'.comp f').toRingHom.toAlgebra
  change c • ((1 : K) ⊗ₜ[A'] (⟨a x, hi x⟩ : RingHom.ker f'.toRingHom)) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Pairing with a pulled-back derivation is pairing after applying the
map on conormal fibers. -/
theorem pointConormalPairing_pullback (D : PointDerivation (e'.comp f')) :
    pointConormalPairing f e (pullbackPointDerivation a hp D) =
      (mapPointConormalFiber a hp hi).dualMap (pointConormalPairing f' e' D) := by
  let : Algebra A K := (e.comp f).toRingHom.toAlgebra
  let : Algebra A' K := (e'.comp f').toRingHom.toAlgebra
  apply TensorProduct.AlgebraTensorModule.ext
  intro c x
  rw [LinearMap.dualMap_apply, mapPointConormalFiber_tmul,
    pointConormalPairing_tmul, pointConormalPairing_tmul, pullbackPointDerivation_apply]

/-- Pullback of derivations descends to a map on normal tangent quotients
when the ambient map respects the two defining ideals. -/
def pullbackNormalTangent (hf : Function.Surjective f) (hf' : Function.Surjective f') :
    (PointDerivation (e'.comp f') ⧸ (restrictPointDerivation e' f').range) →ₗ[K]
      (PointDerivation (e.comp f) ⧸ (restrictPointDerivation e f).range) :=
  Submodule.mapQ _ _ (pullbackPointDerivation a hp) <| by
    rw [← ker_pointConormalPairing f hf e, ← ker_pointConormalPairing f' hf' e']
    intro D hD
    change pointConormalPairing f e (pullbackPointDerivation a hp D) = 0
    rw [pointConormalPairing_pullback a hp hi, LinearMap.mem_ker.mp hD, map_zero]

@[simp] theorem pullbackNormalTangent_mk (hf : Function.Surjective f)
    (hf' : Function.Surjective f') (D : PointDerivation (e'.comp f')) :
    pullbackNormalTangent a hp hi hf hf' ((restrictPointDerivation e' f').range.mkQ D) =
      (restrictPointDerivation e f).range.mkQ (pullbackPointDerivation a hp D) :=
  rfl

/-- The conormal-fiber comparison intertwines the map on ideals with the
dual of the pullback on normal tangent spaces. -/
theorem conormalFiberEquivNormalTangentDual_natural
    (hf : Function.Surjective f) (hf' : Function.Surjective f')
    [Algebra.FormallySmooth K A] [Algebra.FormallySmooth K B]
    [Algebra.FormallySmooth K A'] [Algebra.FormallySmooth K B']
    [FiniteDimensional K (PointConormalFiber f e)]
    [FiniteDimensional K (PointConormalFiber f' e')] :
    (conormalFiberEquivNormalTangentDual f' hf' e').toLinearMap ∘ₗ mapPointConormalFiber a hp hi =
      (pullbackNormalTangent a hp hi hf hf').dualMap ∘ₗ
        (conormalFiberEquivNormalTangentDual f hf e).toLinearMap := by
  let : Algebra A K := (e.comp f).toRingHom.toAlgebra
  let : Algebra A' K := (e'.comp f').toRingHom.toAlgebra
  apply TensorProduct.AlgebraTensorModule.ext
  intro c x
  apply LinearMap.ext
  intro q
  obtain ⟨D, rfl⟩ := (restrictPointDerivation e' f').range.mkQ_surjective q
  change conormalFiberEquivNormalTangentDual f' hf' e'
    (mapPointConormalFiber a hp hi (c ⊗ₜ[A] x)) ((restrictPointDerivation e' f').range.mkQ D) =
    conormalFiberEquivNormalTangentDual f hf e (c ⊗ₜ[A] x)
      (pullbackNormalTangent a hp hi hf hf' ((restrictPointDerivation e' f').range.mkQ D))
  rw [mapPointConormalFiber_tmul, pullbackNormalTangent_mk,
    conormalFiberEquivNormalTangentDual_tmul_mk, conormalFiberEquivNormalTangentDual_tmul_mk,
    pullbackPointDerivation_apply]

section Automorphism

variable (σ : A ≃ₐ[K] A) (hpoint : (e.comp f).comp σ.toAlgHom = e.comp f)
  (hideal : ∀ x : A, f (σ x) = 0 ↔ f x = 0)

include hpoint in
private theorem inverse_fixes_point :
    (e.comp f).comp σ.symm.toAlgHom = e.comp f := by
  ext x
  have h := (AlgHom.congr_fun hpoint (σ.symm x)).symm
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using h

include hideal in
private theorem automorphism_preserves_ideal (x : RingHom.ker f.toRingHom) :
    f (σ.toAlgHom x) = 0 :=
  (hideal x).mpr ((RingHom.mem_ker (f := f.toRingHom)).mp x.property)

include hideal in
private theorem inverse_preserves_ideal (x : RingHom.ker f.toRingHom) :
    f (σ.symm.toAlgHom x) = 0 := by
  change f (σ.symm x) = 0
  apply (hideal (σ.symm x)).mp
  rw [AlgEquiv.apply_symm_apply]
  exact (RingHom.mem_ker (f := f.toRingHom)).mp x.property

/-- The linear automorphism induced on the conormal fiber by a pointed
ambient algebra automorphism preserving the defining ideal. -/
def pointConormalAutomorphism : PointConormalFiber f e ≃ₗ[K] PointConormalFiber f e :=
  LinearEquiv.ofLinearMap
    (mapPointConormalFiber σ.toAlgHom hpoint (automorphism_preserves_ideal σ hideal))
    (mapPointConormalFiber σ.symm.toAlgHom (inverse_fixes_point σ hpoint)
      (inverse_preserves_ideal σ hideal))
    (by
      let : Algebra A K := (e.comp f).toRingHom.toAlgebra
      apply TensorProduct.AlgebraTensorModule.ext
      intro c x
      rw [LinearMap.comp_apply, mapPointConormalFiber_tmul, mapPointConormalFiber_tmul,
        LinearMap.id_apply]
      apply congrArg (fun z : RingHom.ker f.toRingHom ↦ c ⊗ₜ[A] z)
      exact Subtype.ext (σ.apply_symm_apply x))
    (by
      let : Algebra A K := (e.comp f).toRingHom.toAlgebra
      apply TensorProduct.AlgebraTensorModule.ext
      intro c x
      rw [LinearMap.comp_apply, mapPointConormalFiber_tmul, mapPointConormalFiber_tmul,
        LinearMap.id_apply]
      apply congrArg (fun z : RingHom.ker f.toRingHom ↦ c ⊗ₜ[A] z)
      exact Subtype.ext (σ.symm_apply_apply x))

@[simp] theorem pointConormalAutomorphism_toLinearMap :
    (pointConormalAutomorphism σ hpoint hideal).toLinearMap =
      mapPointConormalFiber σ.toAlgHom hpoint (automorphism_preserves_ideal σ hideal) :=
  rfl

@[simp] theorem pointConormalAutomorphism_tmul (c : K) (x : RingHom.ker f.toRingHom) :
    let : Algebra A K := (e.comp f).toRingHom.toAlgebra
    pointConormalAutomorphism σ hpoint hideal (c ⊗ₜ[A] x) =
      c ⊗ₜ[A] (⟨σ x, automorphism_preserves_ideal σ hideal x⟩ :
        RingHom.ker f.toRingHom) := by
  let : Algebra A K := (e.comp f).toRingHom.toAlgebra
  change mapPointConormalFiber σ.toAlgHom hpoint (automorphism_preserves_ideal σ hideal)
    (c ⊗ₜ[A] x) = _
  exact mapPointConormalFiber_tmul _ _ _ _ _

end Automorphism

end QtSelection.Geometry.Character
