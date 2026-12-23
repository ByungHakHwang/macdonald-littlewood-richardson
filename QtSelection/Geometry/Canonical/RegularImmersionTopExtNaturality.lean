import QtSelection.Geometry.Canonical.ExtDualOfFiniteFreeQuotient
import QtSelection.Geometry.Canonical.RegularQuotientExtTransition

/-!
# Basis independence of the top Ext comparison for free quotient modules
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian RingTheory.Sequence
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "DetDual" => Module.Dual S (⋀[S]^(k + 1) (S ⊗[R] RingHom.ker (algebraMap R S)))
set_option hygiene true

variable {R S E : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup E] [Module R E] [Module S E] [IsScalarTower R S E] [SMulCommClass S R E]
  {k : ℕ} (a : Fin (k + 1) → R)
  (hGen : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap R S))
  (hS : Function.Surjective (algebraMap R S)) (hReg : IsWeaklyRegular R (List.ofFn a))

/-- The coordinate computation of top Ext agrees with the canonical
comparison that evaluates by pulling back to spans of quotient vectors. -/
theorem extFiniteFreeRegularQuotientTopEquiv_eq_span {ι : Type u} [Fintype ι]
    (b : Module.Basis ι S E) :
    extFiniteFreeRegularQuotientTopEquiv a hGen hS hReg b =
      extDualOfFiniteFreeQuotient (W := DetDual) hS (extRegularQuotientTopEquiv a hGen hS hReg) b := by
  let e := extRegularQuotientTopEquiv a hGen hS hReg
  let N := ModuleCat.of R R
  apply LinearEquiv.ext
  intro ξ
  apply b.ext
  intro i
  change (b.constr S : (ι → DetDual) ≃ₗ[S] E →ₗ[S] DetDual)
    (fun j ↦ e (extOfFiniteFreeAlgebraLinearEquiv b N (k + 1) ξ j)) (b i) =
      extDualOfFiniteFreeQuotient (W := DetDual) hS e b ξ (b i)
  rw [Module.Basis.constr_basis, extDualOfFiniteFreeQuotient_apply]
  exact congrArg e (extOfFiniteFreeAlgebraLinearEquiv_apply b N (k + 1) ξ i)

/-- The top dual of a finite free quotient module depends only on the
immersion and the module. -/
theorem extFiniteFreeRegularQuotientTopEquiv_independent
    (a' : Fin (k + 1) → R)
    (hGen' : Ideal.ofList (List.ofFn a') = RingHom.ker (algebraMap R S))
    (hReg' : IsWeaklyRegular R (List.ofFn a'))
    {ι κ : Type u} [Fintype ι] [Fintype κ] (b : Module.Basis ι S E) (b' : Module.Basis κ S E) :
    extFiniteFreeRegularQuotientTopEquiv a hGen hS hReg b =
      extFiniteFreeRegularQuotientTopEquiv a' hGen' hS hReg' b' := by
  rw [extFiniteFreeRegularQuotientTopEquiv_eq_span, extFiniteFreeRegularQuotientTopEquiv_eq_span,
    extRegularQuotientTopEquiv_eq a a' hGen hGen' hReg hReg' hS]
  exact extDualOfFiniteFreeQuotient_basis_independent hS
    (extRegularQuotientTopEquiv a' hGen' hS hReg') b b'

end QtSelection.Geometry.Canonical
