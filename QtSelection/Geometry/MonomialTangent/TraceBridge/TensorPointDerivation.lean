import QtSelection.Geometry.MonomialTangent.TraceBridge.ChartDerivation

/-!
# Point derivations of a tensor product

At a point of a tensor product, a tangent direction is uniquely determined
by its restrictions to the two factors. The product of two dual-number
lifts supplies the inverse.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.TraceBridge

open Algebra.TensorProduct TrivSqZeroExt

section Algebras

variable {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B]

/-- A point derivation restricts by precomposition with an algebra map. -/
def restrictPointDerivation (e : B →ₐ[K] K) (f : A →ₐ[K] B) :
    PointDerivation e →ₗ[K] PointDerivation (e.comp f) where
  toFun D := dualPointDerivation (e.comp f) ((dualPointOfDerivation e D).comp f) <| by
    rw [← AlgHom.comp_assoc, dualPointOfDerivation_reduces]
  map_add' D D' := by
    let : Algebra A K := (e.comp f).toRingHom.toAlgebra
    apply Derivation.ext
    intro a
    rfl
  map_smul' t D := by
    let : Algebra A K := (e.comp f).toRingHom.toAlgebra
    apply Derivation.ext
    intro a
    rfl

@[simp] theorem restrictPointDerivation_apply (e : B →ₐ[K] K) (f : A →ₐ[K] B)
    (D : PointDerivation e) (a : A) :
    restrictPointDerivation e f D a = D (f a) :=
  rfl

/-- Point derivations of the tensor product agree linearly with pairs of
point derivations on the two factors. -/
def tensorPointDerivationEquiv (e : (A ⊗[K] B) →ₐ[K] K) :
    PointDerivation e ≃ₗ[K]
      PointDerivation (e.comp includeLeft) × PointDerivation (e.comp includeRight) := by
  let F := (restrictPointDerivation e includeLeft).prod (restrictPointDerivation e includeRight)
  apply LinearEquiv.ofBijective F
  constructor
  · intro D D' h
    apply (pointDerivationEquivDualLifts e).injective
    apply Subtype.ext
    change dualPointOfDerivation e D = dualPointOfDerivation e D'
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro a
      exact TrivSqZeroExt.ext rfl (congrArg (fun d ↦ d.1 a) h)
    · apply AlgHom.ext
      intro b
      exact TrivSqZeroExt.ext rfl (congrArg (fun d ↦ d.2 b) h)
  · rintro ⟨D, D'⟩
    let p := productMap (dualPointOfDerivation (e.comp includeLeft) D)
      (dualPointOfDerivation (e.comp includeRight) D')
    have hp : (fstHom K K K).comp p = e := by
      apply Algebra.TensorProduct.ext
      · rw [AlgHom.comp_assoc, productMap_left, dualPointOfDerivation_reduces]
      · change ((fstHom K K K).comp p).comp includeRight = e.comp includeRight
        rw [AlgHom.comp_assoc, productMap_right, dualPointOfDerivation_reduces]
    refine ⟨dualPointDerivation e p hp, Prod.ext ?_ ?_⟩
    · let : Algebra A K := (e.comp includeLeft).toRingHom.toAlgebra
      apply Derivation.ext
      intro a
      change (p (a ⊗ₜ[K] (1 : B))).snd = D a
      simp [p]
    · let : Algebra B K := (e.comp includeRight).toRingHom.toAlgebra
      apply Derivation.ext
      intro b
      change (p ((1 : A) ⊗ₜ[K] b)).snd = D' b
      simp [p]

@[simp] theorem tensorPointDerivationEquiv_apply (e : (A ⊗[K] B) →ₐ[K] K)
    (D : PointDerivation e) :
    tensorPointDerivationEquiv e D =
      (restrictPointDerivation e includeLeft D, restrictPointDerivation e includeRight D) :=
  rfl

end Algebras

section MonomialCharts

open MonomialChart.Representable

variable {K ι κ : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable [Fintype κ] [DecidableEq κ]
variable {E : ι → ℕ × ℕ} {F : κ → ℕ × ℕ}

local notation "C" => CoordinateRing K E
local notation "C'" => CoordinateRing K F

/-- The tangent dimension of a pair of monomial charts is twice the total
size of their two monomial bases. -/
theorem finrank_tensorChartPointDerivation
    (e : (CoordinateRing K E ⊗[K] CoordinateRing K F) →ₐ[K] K) :
    Module.finrank K (PointDerivation (S := K) (R := C ⊗[K] C') (K := K) e) = 2 * (Fintype.card ι + Fintype.card κ) := by
  let : FiniteDimensional K (PointDerivation (S := K) (R := C) (K := K) (e.comp includeLeft)) :=
    finiteDimensional_chartDerivation (e.comp includeLeft)
  let : FiniteDimensional K (PointDerivation (S := K) (R := C') (K := K) (e.comp includeRight)) :=
    finiteDimensional_chartDerivation (e.comp includeRight)
  let : Module.Free K (PointDerivation (S := K) (R := C) (K := K) (e.comp includeLeft)) :=
    Module.Free.of_divisionRing K
      (PointDerivation (S := K) (R := C) (K := K) (e.comp includeLeft))
  let : Module.Free K (PointDerivation (S := K) (R := C') (K := K) (e.comp includeRight)) :=
    Module.Free.of_divisionRing K
      (PointDerivation (S := K) (R := C') (K := K) (e.comp includeRight))
  calc
    Module.finrank K (PointDerivation (S := K) (R := C ⊗[K] C') (K := K) e) =
        Module.finrank K (PointDerivation (S := K) (R := C) (K := K) (e.comp includeLeft)) +
          Module.finrank K (PointDerivation (S := K) (R := C') (K := K) (e.comp includeRight)) :=
      (tensorPointDerivationEquiv (K := K) (A := C) (B := C') e).finrank_eq.trans (Module.finrank_prod (R := K))
    _ = _ := by
      rw [show Module.finrank K (PointDerivation (S := K) (R := C) (K := K) (e.comp includeLeft)) =
        2 * Fintype.card ι from finrank_chartDerivation (e.comp includeLeft)]
      rw [show Module.finrank K (PointDerivation (S := K) (R := C') (K := K) (e.comp includeRight)) =
        2 * Fintype.card κ from finrank_chartDerivation (e.comp includeRight)]
      exact (Nat.mul_add ..).symm

end MonomialCharts

end QtSelection.Geometry.TraceBridge
