import QtSelection.Geometry.Canonical.SchemeModuleAffineRegularExt
import QtSelection.Geometry.Canonical.TildeAffinePushforward
import QtSelection.Geometry.Canonical.TildeInternalHom

/-!
# Pushforward expression for affine top Ext
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian RingTheory.Sequence
open CochainComplex HomologicalComplex Scheme.Modules QtSelection.Geometry.Cohomology
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "X" => Spec R
local notation "G" => moduleSpecΓFunctor (R := R)
set_option hygiene true

variable (R : CommRingCat.{u}) {S E T Q ι : Type u} [CommRing S] [Algebra R S]
  [AddCommGroup E] [Module R E] [Module S E] [IsScalarTower R S E] [SMulCommClass S R E]
  [AddCommGroup T] [Module S T] [AddCommGroup Q] [Module S Q] [Fintype ι]
  {k s : ℕ} (a : Fin (k + 1) → R)
  (hGen : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap R S))
  (hS : Function.Surjective (algebraMap R S)) (hReg : IsWeaklyRegular R (List.ofFn a))
  (b : Module.Basis ι S E)

private def affineCotangentHomRestrictScalarsIso :
    (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S (E →ₗ[S] (⋀[S]^s Q))) ≅
      affineCotangentHomModule (R := R) (S := S) (E := E) (Q := Q) (s := s) := eqToIso rfl

/-- Quotient-linear functionals in an affine determinant line give the
literal direct image of the internal Hom sheaf. -/
def affineCotangentHomPushforwardIso :
    (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj
        (schemeModuleInternalHom (tilde (ModuleCat.of S E)) (tilde (ModuleCat.of S (⋀[S]^s Q)))) ≅
      tilde (affineCotangentHomModule (R := R) (S := S) (E := E) (Q := Q) (s := s)) :=
  let f : R ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap R S)
  let L := ModuleCat.of S (E →ₗ[S] (⋀[S]^s Q))
  let _ : Module.Free S E := Module.Free.of_basis b
  let _ : Module.Finite S E := Module.Finite.of_basis b
  let _ : Module.FinitePresentation S E := Module.finitePresentation_of_projective S E
  let eHom := tildeInternalHomIso (R := CommRingCat.of S) (ModuleCat.of S E)
    (ModuleCat.of S (⋀[S]^s Q))
  let ePush := (Scheme.Modules.pushforward (Spec.map f)).mapIso eHom
  let eT := tildePushforwardAffineIso (R := R) (A := CommRingCat.of S) f L
  let eR : (ModuleCat.restrictScalars f.hom).obj L ≅
      affineCotangentHomModule (R := R) (S := S) (E := E) (Q := Q) (s := s) :=
    affineCotangentHomRestrictScalarsIso (S := S) (E := E) (Q := Q) (s := s) R
  ePush ≪≫ eT ≪≫ (tilde.functor R).mapIso eR

/-- The affine top Ext sheaf identifies with the actual closed-map pushforward
of internal Hom over the quotient spectrum. -/
def schemeModuleAffineTopExtPushforwardIso
    (K : CochainComplex (X).Modules ℤ) (A N : (X).Modules) (d : ℤ)
    (p : K ⟶ (CochainComplex.singleFunctor (X).Modules 0).obj A) [QuasiIso p]
    [K.IsStrictlyLE d] [∀ j : ℤ, Projective ((G).obj (K.X j))]
    (hK : ∀ j : ℤ, (K.X j).IsQuasicoherent)
    (hD : ∀ j : ℤ, ((schemeModuleReflectedInternalHom K N).X j).IsQuasicoherent)
    (eA : (G).obj A ≃ₗ[R] E) (v : (G).obj N ≃ₗ[R] R)
    (w : (⋀[S]^(k + 1 + s) T) ≃ₗ[S] S) (c : Module.Basis (Fin s) S Q)
    (e : T ≃ₗ[S] (S ⊗[R] RingHom.ker (algebraMap R S)) × Q) :
    (schemeModuleReflectedInternalHom K N).homology ((k + 1 : ℕ) : ℤ) ≅
      (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj
        (schemeModuleInternalHom (tilde (ModuleCat.of S E)) (tilde (ModuleCat.of S (⋀[S]^s Q)))) := by
  exact schemeModuleAffineTopExtIso R a hGen hS hReg b K A N d p hK hD eA v w c e ≪≫
    (affineCotangentHomPushforwardIso (Q := Q) (s := s) R b).symm

end QtSelection.Geometry.Canonical
