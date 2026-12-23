import Mathlib.RingTheory.Etale.Kaehler

/-!
# Derivations along formally étale maps

Derivations with a target module over the larger algebra restrict
bijectively along a formally étale map. The construction of the inverse
uses the formally étale base-change isomorphism for Kähler differentials.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.HamiltonianFlow

variable {R A B M : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [AddCommGroup M] [Module R M] [Module A M] [Module B M]
    [IsScalarTower R A M] [IsScalarTower R B M] [IsScalarTower A B M]

omit [IsScalarTower R A M] in
/-- Restriction along a formally unramified map is injective on derivations. -/
theorem derivation_compAlgebraMap_injective [Algebra.FormallyUnramified A B] :
    Function.Injective (Derivation.compAlgebraMapL R A B M) := by
  apply LinearMap.ker_eq_bot.mp
  refine le_antisymm ?_ bot_le
  intro d hd
  have hzero (a : A) : d (algebraMap A B a) = 0 :=
    DFunLike.congr_fun (LinearMap.mem_ker.mp hd) a
  let D : Derivation A B M := Derivation.mk'
    { toFun := d
      map_add' := map_add d
      map_smul' := fun a b ↦ by
        rw [Algebra.smul_def, d.leibniz, hzero, smul_zero, add_zero, algebraMap_smul]
        rfl }
    d.leibniz
  have hSub : Subsingleton (Derivation A B M) :=
    (KaehlerDifferential.linearMapEquivDerivation A B).symm.injective.subsingleton
  change d = 0
  ext b
  exact DFunLike.congr_fun (hSub.elim D 0) b

/-- Restriction along a formally étale map, as a linear equivalence. -/
def derivationCompAlgebraMapEquiv [Algebra.FormallyEtale A B] :
    Derivation R B M ≃ₗ[B] Derivation R A M := by
  apply LinearEquiv.ofBijective (Derivation.compAlgebraMapL R A B M)
  refine ⟨derivation_compAlgebraMap_injective, ?_⟩
  intro d
  let F := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B
  let f := (d.liftKaehlerDifferential.liftBaseChange B).comp F.symm.toLinearMap
  let D := KaehlerDifferential.linearMapEquivDerivation R B f
  refine ⟨D, ?_⟩
  ext a
  change f (KaehlerDifferential.D R B (algebraMap A B a)) = d a
  simp [f, F, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

@[simp] theorem derivationCompAlgebraMapEquiv_apply [Algebra.FormallyEtale A B]
    (d : Derivation R B M) :
    derivationCompAlgebraMapEquiv d = d.compAlgebraMap A := rfl

end QtSelection.Geometry.HamiltonianFlow
