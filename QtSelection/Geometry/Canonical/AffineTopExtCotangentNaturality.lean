import QtSelection.Geometry.Canonical.AffineTopExtCotangent

/-!
# Precomposition in the local cotangent Ext line
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian RingTheory.Sequence
open QtSelection.Algebra
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

section Ext

set_option quotPrecheck false
set_option hygiene false
local notation "C" => S ⊗[R] RingHom.ker (algebraMap R S)
local notation "AmbientDet" => (⋀[S]^(k + 1 + s) T)
local notation "Qdet" => (⋀[S]^s Q)
set_option hygiene true

variable {R S E T Q ι : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup E] [Module R E] [Module S E] [IsScalarTower R S E] [SMulCommClass S R E]
  [AddCommGroup T] [Module S T] [AddCommGroup Q] [Module S Q] [Fintype ι]
  {k s : ℕ} (a : Fin (k + 1) → R)
  (hGen : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap R S))
  (hS : Function.Surjective (algebraMap R S)) (hReg : IsWeaklyRegular R (List.ofFn a))
  (b : Module.Basis ι S E)

local instance : Module R (⋀[S]^s Q) := Module.compHom _ (algebraMap R S)
local instance : IsScalarTower R S (⋀[S]^s Q) := IsScalarTower.of_compHom R S _
local instance : SMulCommClass S R (⋀[S]^s Q) where
  smul_comm x r w := by
    change x • (algebraMap R S r • w) = algebraMap R S r • (x • w)
    rw [← mul_smul, ← mul_smul, mul_comm]

/-- Multiplication or any other quotient-linear endomorphism acts by native
precomposition in the first Ext variable. -/
theorem extFiniteFreeRegularCotangentEquiv_precomp
    (v : AmbientDet ≃ₗ[S] S) (c : Module.Basis (Fin s) S Q) (e : T ≃ₗ[S] C × Q)
    (g : E →ₗ[S] E) (ξ : Ext (ModuleCat.of R E) (ModuleCat.of R R) (k + 1)) :
    extFiniteFreeRegularCotangentEquiv a hGen hS hReg b v c e
        ((Ext.mk₀ (ModuleCat.ofHom (g.restrictScalars R))).comp ξ (zero_add (k + 1))) =
      (extFiniteFreeRegularCotangentEquiv a hGen hS hReg b v c e ξ).comp g := by
  let V := Module.Dual S (⋀[S]^(k + 1) C)
  let G := extFiniteFreeRegularQuotientTopEquiv a hGen hS hReg b
  let F := extRegularQuotientTopEquiv a hGen hS hReg
  let ξ' := (Ext.mk₀ (ModuleCat.ofHom (g.restrictScalars R))).comp ξ (zero_add (k + 1))
  let adj := splitCotangentAdjunction (regularQuotientConormalBasis a hGen hReg) c e
  let J : (E →ₗ[S] V) ≃ₗ[S] (E →ₗ[S] Qdet) := cotangentAdjunctionHomEquiv v adj
  let L := extAlongQuotientSpan (R := R) (B := S) (W := V) (E := E) hS F
  have hGL (x : Ext (ModuleCat.of R E) (ModuleCat.of R R) (k + 1)) : G x = L x := by
    have h := extFiniteFreeRegularQuotientTopEquiv_eq_span a hGen hS hReg b
    exact DFunLike.congr_fun h x
  have h : L ξ' = (L ξ).comp g := extAlongQuotientSpan_precomp (R := R) (B := S) (W := V) hS F g ξ
  change J (G ξ') = (J (G ξ)).comp g
  apply LinearMap.ext
  intro x
  change J (G ξ') x = J (G ξ) (g x)
  rw [hGL ξ', hGL ξ]
  exact LinearMap.congr_fun (congrArg J h) x

end Ext

end QtSelection.Geometry.Canonical
