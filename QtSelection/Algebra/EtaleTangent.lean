import Mathlib.RingTheory.Etale.Kaehler

/-!
# Pointed derivations along a formally étale map

The linear tangent map of an étale coefficient change is an equivalence.
It is the dual of the canonical base change of relative Kähler differentials.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection

variable (K R T : Type*) [CommRing K] [CommRing R] [CommRing T]
variable [Algebra K R] [Algebra K T] [Algebra R T] [IsScalarTower K R T]
variable [Algebra R K] [Algebra T K]
variable [IsScalarTower K R K] [IsScalarTower K T K] [IsScalarTower R T K]
variable [Algebra.FormallyEtale R T]

/-- Restrict derivations along a formally étale map through which the point
factors. The inverse extends derivations uniquely. -/
def pointedDerivationEquivOfFormallyEtale :
    Derivation K T K ≃ₗ[K] Derivation K R K :=
  ((KaehlerDifferential.linearMapEquivDerivation K T).symm.restrictScalars K).trans
    (((LinearEquiv.congrLeft K T
        (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K R T).symm).trans
      (LinearMap.liftBaseChangeEquiv T).symm).restrictScalars K) |>.trans
        ((KaehlerDifferential.linearMapEquivDerivation K R).restrictScalars K)

@[simp] theorem pointedDerivationEquivOfFormallyEtale_apply
    (D : Derivation K T K) (x : R) :
    pointedDerivationEquivOfFormallyEtale K R T D x = D (algebraMap R T x) := by
  change D.liftKaehlerDifferential
    ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K R T)
      (1 ⊗ₜ[R] KaehlerDifferential.D K R x)) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D,
    Derivation.liftKaehlerDifferential_comp_D]

end QtSelection
