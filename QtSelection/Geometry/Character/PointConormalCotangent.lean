import QtSelection.Geometry.MonomialTangent.TraceBridge.TensorPointDerivation
import Mathlib.RingTheory.Smooth.Basic

/-!
# The conormal fiber and point derivations

For a surjection of formally smooth algebras, evaluating derivations on the
defining ideal identifies the normal tangent quotient with the dual of the
conormal fiber. The evaluation on an element of the ideal also determines the
comparison under changes of coordinates.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Character

open TraceBridge

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B]

/-- The conormal fiber of the closed immersion at the point pulled back to the
ambient algebra. -/
abbrev PointConormalFiber (f : A →ₐ[K] B) (e : B →ₐ[K] K) :=
  letI : Algebra A K := (e.comp f).toRingHom.toAlgebra
  K ⊗[A] RingHom.ker f.toRingHom

private def pointConormalDifferential (f : A →ₐ[K] B) (e : B →ₐ[K] K) :
    letI : Algebra A K := (e.comp f).toRingHom.toAlgebra
    PointConormalFiber f e →ₗ[K] K ⊗[A] KaehlerDifferential K A := by
  letI : Algebra A K := (e.comp f).toRingHom.toAlgebra
  exact (KaehlerDifferential.kerToTensor K A K ∘ₗ Submodule.inclusion
    (show RingHom.ker f.toRingHom ≤ RingHom.ker (algebraMap A K) from
      fun x hx ↦ show e (f x) = 0 by rw [show f x = 0 from hx, map_zero])).liftBaseChange K

private def pointDerivationEquivCotangentDual (g : A →ₐ[K] K) :
    letI : Algebra A K := g.toRingHom.toAlgebra
    PointDerivation g ≃ₗ[K] Module.Dual K (K ⊗[A] KaehlerDifferential K A) := by
  letI : Algebra A K := g.toRingHom.toAlgebra
  letI : IsScalarTower K A K := IsScalarTower.of_algebraMap_eq fun c ↦ (g.commutes c).symm
  exact ((KaehlerDifferential.linearMapEquivDerivation K A).symm.restrictScalars K).trans
    (LinearMap.liftBaseChangeEquiv K)

/-- The linear functional on the conormal fiber induced by a point derivation. -/
def pointConormalPairing (f : A →ₐ[K] B) (e : B →ₐ[K] K) :
    PointDerivation (e.comp f) →ₗ[K] Module.Dual K (PointConormalFiber f e) :=
  (pointConormalDifferential f e).dualMap ∘ₗ
    (pointDerivationEquivCotangentDual (e.comp f)).toLinearMap

@[simp] theorem pointConormalPairing_tmul (f : A →ₐ[K] B) (e : B →ₐ[K] K)
    (D : PointDerivation (e.comp f)) (c : K) (x : RingHom.ker f.toRingHom) :
    let : Algebra A K := (e.comp f).toRingHom.toAlgebra
    pointConormalPairing f e D (c ⊗ₜ[A] x) = c * D x := by
  let : Algebra A K := (e.comp f).toRingHom.toAlgebra
  have h : pointConormalDifferential f e (c ⊗ₜ[A] x) =
      c • (1 ⊗ₜ[A] KaehlerDifferential.D K A x) := rfl
  change pointDerivationEquivCotangentDual (e.comp f) D
    (pointConormalDifferential f e (c ⊗ₜ[A] x)) = c * D x
  rw [h, map_smul]
  change c * (D.liftKaehlerDifferential.liftBaseChange K
    (1 ⊗ₜ[A] KaehlerDifferential.D K A x)) = c * D x
  rw [LinearMap.liftBaseChange_one_tmul, Derivation.liftKaehlerDifferential_comp_D]

/-- A point derivation on the ambient algebra vanishes on the ideal precisely
when it is the restriction of a point derivation on the quotient algebra. -/
theorem ker_pointConormalPairing (f : A →ₐ[K] B) (hf : Function.Surjective f)
    (e : B →ₐ[K] K) :
    (pointConormalPairing f e).ker = (restrictPointDerivation e f).range := by
  let : Algebra A K := (e.comp f).toRingHom.toAlgebra
  ext D
  constructor
  · intro hD
    let d := dualPointOfDerivation (e.comp f) D
    have hker : RingHom.ker f.toRingHom ≤ RingHom.ker d.toRingHom := by
      intro x hx
      have hx' : f x = 0 := hx
      have hdx := DFunLike.congr_fun (LinearMap.mem_ker.mp hD)
        (1 ⊗ₜ[A] (⟨x, hx⟩ : RingHom.ker f.toRingHom))
      simp only [pointConormalPairing_tmul, one_mul, LinearMap.zero_apply] at hdx
      apply TrivSqZeroExt.ext
      · change e (f x) = 0
        rw [hx', map_zero]
      · exact hdx
    let q := f.liftOfSurjective hf d hker
    have hq : (TrivSqZeroExt.fstHom K K K).comp q = e := by
      ext b
      obtain ⟨a, rfl⟩ := hf b
      change (q (f a)).fst = e (f a)
      rw [AlgHom.liftOfSurjective_apply]
      rfl
    refine ⟨dualPointDerivation e q hq, ?_⟩
    apply Derivation.ext
    intro a
    rw [restrictPointDerivation_apply]
    change (q (f a)).snd = D a
    rw [AlgHom.liftOfSurjective_apply]
    rfl
  · rintro ⟨D', rfl⟩
    apply LinearMap.mem_ker.mpr
    ext x
    change pointConormalPairing f e (restrictPointDerivation e f D') (1 ⊗ₜ[A] x) = 0
    let : Algebra B K := e.toRingHom.toAlgebra
    have hx : f x = 0 := x.property
    rw [pointConormalPairing_tmul, restrictPointDerivation_apply, hx, map_zero, mul_zero]

private theorem injective_cotangentComplexBaseChange_of_formallySmooth
    (P : Algebra.Extension K B) [Algebra.FormallySmooth K P.Ring] [Algebra.FormallySmooth K B]
    [Algebra P.Ring K] [Algebra B K] [IsScalarTower P.Ring B K] :
    Function.Injective (KaehlerDifferential.cotangentComplexBaseChange K B P.Ring K) := by
  obtain ⟨l, hl⟩ := P.formallySmooth_iff_split_injection.mp inferInstance
  have h : l.baseChange K ∘ₗ P.cotangentComplex.baseChange K = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hl, LinearMap.baseChange_id]
  have hleft : Function.LeftInverse (l.baseChange K) (P.cotangentComplex.baseChange K) :=
    fun x ↦ DFunLike.congr_fun h x
  have hinj := hleft.injective
  rw [Algebra.Extension.cotangentComplexBaseChange_eq_lTensor_cotangentComplex P K]
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange P.Ring B K K
    (KaehlerDifferential K P.Ring)).injective.comp
      (hinj.comp ((TensorProduct.AlgebraTensorModule.cancelBaseChange P.Ring B K K P.ker).symm.trans
        (P.cotangentEquiv.baseChange (A := K))).injective)

/-- Smoothness of the ambient and quotient algebras ensures that every
linear functional on the conormal fiber extends to a point derivation. -/
theorem pointConormalPairing_surjective
    (f : A →ₐ[K] B) (hf : Function.Surjective f) (e : B →ₐ[K] K)
    [Algebra.FormallySmooth K A] [Algebra.FormallySmooth K B] :
    Function.Surjective (pointConormalPairing f e) := by
  let : Algebra A K := (e.comp f).toRingHom.toAlgebra
  let P := Algebra.Extension.ofSurjective f hf
  let : Algebra B K := e.toRingHom.toAlgebra
  let : Algebra P.Ring K := (e.comp f).toRingHom.toAlgebra
  let : IsScalarTower P.Ring B K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.FormallySmooth K P.Ring := ‹Algebra.FormallySmooth K A›
  have hF : Function.Injective (pointConormalDifferential f e) :=
    injective_cotangentComplexBaseChange_of_formallySmooth P
  exact (LinearMap.dualMap_surjective_of_injective hF).comp
    (pointDerivationEquivCotangentDual (e.comp f)).surjective

/-- The normal tangent space is the dual of the conormal fiber. -/
def normalTangentEquivConormalDual
    (f : A →ₐ[K] B) (hf : Function.Surjective f) (e : B →ₐ[K] K)
    [Algebra.FormallySmooth K A] [Algebra.FormallySmooth K B] :
    (PointDerivation (e.comp f) ⧸ (restrictPointDerivation e f).range) ≃ₗ[K]
      Module.Dual K (PointConormalFiber f e) :=
  (Submodule.quotEquivOfEq _ _ (ker_pointConormalPairing f hf e).symm).trans
    ((pointConormalPairing f e).quotKerEquivOfSurjective (pointConormalPairing_surjective f hf e))

@[simp] theorem normalTangentEquivConormalDual_mk
    (f : A →ₐ[K] B) (hf : Function.Surjective f) (e : B →ₐ[K] K)
    [Algebra.FormallySmooth K A] [Algebra.FormallySmooth K B]
    (D : PointDerivation (e.comp f)) :
    normalTangentEquivConormalDual f hf e ((restrictPointDerivation e f).range.mkQ D) =
      pointConormalPairing f e D := rfl

/-- For a finite conormal fiber the same evaluation identifies it with the
dual of the normal tangent quotient. -/
def conormalFiberEquivNormalTangentDual
    (f : A →ₐ[K] B) (hf : Function.Surjective f) (e : B →ₐ[K] K)
    [Algebra.FormallySmooth K A] [Algebra.FormallySmooth K B]
    [FiniteDimensional K (PointConormalFiber f e)] :
    PointConormalFiber f e ≃ₗ[K]
      Module.Dual K (PointDerivation (e.comp f) ⧸ (restrictPointDerivation e f).range) :=
  (Module.evalEquiv K (PointConormalFiber f e)).trans
    (normalTangentEquivConormalDual f hf e).dualMap

@[simp] theorem conormalFiberEquivNormalTangentDual_tmul_mk
    (f : A →ₐ[K] B) (hf : Function.Surjective f) (e : B →ₐ[K] K)
    [Algebra.FormallySmooth K A] [Algebra.FormallySmooth K B]
    [FiniteDimensional K (PointConormalFiber f e)]
    (D : PointDerivation (e.comp f)) (c : K) (x : RingHom.ker f.toRingHom) :
    let : Algebra A K := (e.comp f).toRingHom.toAlgebra
    conormalFiberEquivNormalTangentDual f hf e (c ⊗ₜ[A] x)
      ((restrictPointDerivation e f).range.mkQ D) = c * D x := by
  let : Algebra A K := (e.comp f).toRingHom.toAlgebra
  change Module.Dual.eval K _ (c ⊗ₜ[A] x)
    (normalTangentEquivConormalDual f hf e ((restrictPointDerivation e f).range.mkQ D)) =
    c * D x
  rw [Module.Dual.eval_apply, normalTangentEquivConormalDual_mk, pointConormalPairing_tmul]

end QtSelection.Geometry.Character
