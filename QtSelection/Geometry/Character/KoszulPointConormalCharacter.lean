import QtSelection.Geometry.Character.KoszulPointConormalAction
import QtSelection.Geometry.Character.KoszulPointTorTrace
import QtSelection.Geometry.Character.PointConormalNaturality

/-!
# Euler character on the closed immersion's conormal fibre
-/

noncomputable section

open scoped TensorProduct

universe u

namespace QtSelection.Geometry.Koszul

open Character

variable {K R B : Type u} [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra K B]
variable {n : ℕ} {f : R →ₐ[K] B} {e : B →ₐ[K] K}

local notation "I(" a ")" => Ideal.span (Set.range (finEquations a))

/-- When the equations generate the kernel, preservation of the kernel
gives the required inclusion of equation ideals. -/
theorem equationIdeal_le_of_kernel_preserved (a : Fin n → R) (σ : R ≃ₐ[K] R)
    (hSpan : I(a) = RingHom.ker f.toRingHom)
    (hI : ∀ x, f (σ x) = 0 ↔ f x = 0) :
    I(σ.toRingEquiv ∘ a) ≤ I(a) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change σ (finEquations a i) ∈ I(a)
  rw [hSpan]
  apply (RingHom.mem_ker (f := f.toRingHom)).mpr
  apply (hI (finEquations a i)).mpr
  exact (RingHom.mem_ker (f := f.toRingHom)).mp
    (hSpan ▸ Ideal.subset_span ⟨i, rfl⟩)

/-- Identifying the equation ideal with the actual defining ideal identifies
their point conormal fibres. -/
def equationIdealPointConormalIso (a : Fin n → R)
    (hSpan : I(a) = RingHom.ker f.toRingHom) :
    let : Algebra R K := (e.comp f).toRingHom.toAlgebra
    (K ⊗[R] I(a)) ≃ₗ[K] PointConormalFiber f e := by
  let : Algebra R K := (e.comp f).toRingHom.toAlgebra
  exact (LinearEquiv.ofEq (I(a) : Submodule R R)
    (RingHom.ker f.toRingHom : Submodule R R) (congrArg (fun J : Ideal R ↦ (J : Submodule R R)) hSpan)).baseChange R K _ _

/-- The action obtained from the regular equations is the native action on
the closed immersion's conormal fibre. -/
theorem equationIdealPointConormalIso_intertwines (a : Fin n → R) (σ : R ≃ₐ[K] R)
    (hSpan : I(a) = RingHom.ker f.toRingHom) (hpoint : (e.comp f).comp σ.toAlgHom = e.comp f)
    (hI : ∀ x, f (σ x) = 0 ↔ f x = 0) :
    let : Algebra R K := (e.comp f).toRingHom.toAlgebra
    let hσ : ∀ r, algebraMap R K (σ.toRingEquiv r) = algebraMap R K r :=
      AlgHom.congr_fun hpoint
    let hi := equationIdeal_le_of_kernel_preserved a σ hSpan hI
    (equationIdealPointConormalIso (e := e) a hSpan).toLinearMap.comp
        (equationIdealPointAction K σ.toRingEquiv hσ a hi) =
      (pointConormalAutomorphism σ hpoint hI).toLinearMap.comp
        (equationIdealPointConormalIso (e := e) a hSpan).toLinearMap := by
  let : Algebra R K := (e.comp f).toRingHom.toAlgebra
  intro pointAlgebra hσ hi
  let q := LinearEquiv.ofEq (I(a) : Submodule R R)
    (RingHom.ker f.toRingHom : Submodule R R) (congrArg (fun J : Ideal R ↦ (J : Submodule R R)) hSpan)
  apply TensorProduct.AlgebraTensorModule.ext
  intro c x
  change q.baseChange R K _ _
      (equationIdealPointAction K σ.toRingEquiv hσ a hi (c ⊗ₜ[R] x)) =
    pointConormalAutomorphism σ hpoint hI (q.baseChange R K _ _ (c ⊗ₜ[R] x))
  rw [equationIdealPointAction_tmul, LinearEquiv.baseChange_tmul,
    LinearEquiv.baseChange_tmul, pointConormalAutomorphism_tmul]
  apply congrArg (fun z : RingHom.ker f.toRingHom ↦ c ⊗ₜ[R] z)
  exact Subtype.ext rfl

open QtSelection.Macdonald RingTheory.Sequence

end QtSelection.Geometry.Koszul
