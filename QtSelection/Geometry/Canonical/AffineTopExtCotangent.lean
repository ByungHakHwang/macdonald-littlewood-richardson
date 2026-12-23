import QtSelection.Geometry.Canonical.RegularImmersionTopExtNaturality
import QtSelection.Geometry.Canonical.SmoothClosedImmersionAdjunction

/-!
# The top Ext coordinate in a cotangent determinant line

Top Ext for a finite free quotient module has values in the conormal
normal determinant. Granting an ambient canonical frame, cotangent
adjunction turns this into the quotient canonical module.
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian RingTheory.Sequence
open QtSelection.Algebra
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

section Frame

variable {S E W D Q : Type u} [CommRing S]
  [AddCommGroup E] [Module S E] [AddCommGroup W] [Module S W]
  [AddCommGroup D] [Module S D] [AddCommGroup Q] [Module S Q]
  (v : W ≃ₗ[S] S) (adj : Q ≃ₗ[S] W ⊗[S] D)

/-- A frame of the ambient line transports normal functionals by the
adjunction isomorphism. -/
def cotangentAdjunctionHomEquiv : (E →ₗ[S] D) ≃ₗ[S] (E →ₗ[S] Q) :=
  LinearEquiv.congrRight
    ((TensorProduct.lid S D).symm ≪≫ₗ v.symm.rTensor D ≪≫ₗ adj.symm)

@[simp] theorem cotangentAdjunctionHomEquiv_apply (f : E →ₗ[S] D) (x : E) :
    cotangentAdjunctionHomEquiv v adj f x = adj.symm (v.symm 1 ⊗ₜ[S] f x) := rfl

/-- Rescaling the normal functional and inversely rescaling the ambient
frame vector preserves its adjunction value. -/
theorem cotangentAdjunctionHomEquiv_frame
    (v' : W ≃ₗ[S] S) (a : Sˣ) (hv : v'.symm 1 = (↑a⁻¹ : S) • v.symm 1)
    (f : E →ₗ[S] D) :
    cotangentAdjunctionHomEquiv v' adj ((a : S) • f) = cotangentAdjunctionHomEquiv v adj f := by
  ext x
  rw [cotangentAdjunctionHomEquiv_apply, cotangentAdjunctionHomEquiv_apply, hv, LinearMap.smul_apply,
    TensorProduct.smul_tmul_smul, Units.inv_mul, one_smul]

end Frame

section Ext

variable {R S E T Q ι : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup E] [Module R E] [Module S E] [IsScalarTower R S E] [SMulCommClass S R E]
  [AddCommGroup T] [Module S T] [AddCommGroup Q] [Module S Q] [Fintype ι]
  {k s : ℕ} (a : Fin (k + 1) → R)
  (hGen : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap R S))
  (hS : Function.Surjective (algebraMap R S)) (hReg : IsWeaklyRegular R (List.ofFn a))
  (b : Module.Basis ι S E)

local notation "C" => S ⊗[R] RingHom.ker (algebraMap R S)
local notation "AmbientDet" => (⋀[S]^(k + 1 + s) T)
local notation "Qdet" => (⋀[S]^s Q)

local instance : Module R (⋀[S]^s Q) := Module.compHom _ (algebraMap R S)
local instance : IsScalarTower R S (⋀[S]^s Q) := IsScalarTower.of_compHom R S _
local instance : SMulCommClass S R (⋀[S]^s Q) where
  smul_comm x r w := by
    change x • (algebraMap R S r • w) = algebraMap R S r • (x • w)
    rw [← mul_smul, ← mul_smul, mul_comm]

/-- The quotient-linear functionals with values in the quotient determinant,
viewed as modules over the ambient affine ring. -/
def affineCotangentHomModule : ModuleCat.{u} R := ModuleCat.of R (E →ₗ[S] Qdet)

/-- Affine top Ext in the quotient's cotangent determinant line. -/
def extFiniteFreeRegularCotangentEquiv
    (v : AmbientDet ≃ₗ[S] S) (c : Module.Basis (Fin s) S Q) (e : T ≃ₗ[S] C × Q) :
    Ext (ModuleCat.of R E) (ModuleCat.of R R) (k + 1) ≃ₗ[R] (E →ₗ[S] Qdet) :=
  (extFiniteFreeRegularQuotientTopEquiv a hGen hS hReg b).trans
    ((cotangentAdjunctionHomEquiv v (splitCotangentAdjunction
      (regularQuotientConormalBasis a hGen hReg) c e)).restrictScalars R)

/-- The local top Ext line comparison is independent of the regular equations,
the free coefficient basis, and the splitting of the cotangent sequence. -/
theorem extFiniteFreeRegularCotangentEquiv_independent
    (a' : Fin (k + 1) → R)
    (hGen' : Ideal.ofList (List.ofFn a') = RingHom.ker (algebraMap R S))
    (hReg' : IsWeaklyRegular R (List.ofFn a'))
    {κ : Type u} [Fintype κ] (b' : Module.Basis κ S E)
    (v : AmbientDet ≃ₗ[S] S) (c c' : Module.Basis (Fin s) S Q) (e e' : T ≃ₗ[S] C × Q)
    (hi : ∀ z, e.symm (z, 0) = e'.symm (z, 0)) (hp : ∀ z, (e z).2 = (e' z).2) :
    extFiniteFreeRegularCotangentEquiv a hGen hS hReg b v c e =
      extFiniteFreeRegularCotangentEquiv a' hGen' hS hReg' b' v c' e' := by
  unfold extFiniteFreeRegularCotangentEquiv
  rw [extFiniteFreeRegularQuotientTopEquiv_independent a hGen hS hReg a' hGen' hReg' b b',
    splitCotangentAdjunction_eq (regularQuotientConormalBasis a hGen hReg)
      (regularQuotientConormalBasis a' hGen' hReg') c c' e e' hi hp]

end Ext

end QtSelection.Geometry.Canonical
