import QtSelection.Geometry.Canonical.AffineTopExtCotangent
import QtSelection.Geometry.Canonical.SchemeModuleAffineExt

/-!
# The top cohomology sheaf over an affine regular quotient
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

set_option maxHeartbeats 1500000 in
/-- The top cohomology sections of the actual internal-Hom complex have values
in the cotangent determinant of the quotient. -/
def schemeModuleAffineTopExtSectionsEquiv
    (K : CochainComplex (X).Modules ℤ) (A N : (X).Modules) (d : ℤ)
    (p : K ⟶ (CochainComplex.singleFunctor (X).Modules 0).obj A) [QuasiIso p]
    [K.IsStrictlyLE d] [∀ j : ℤ, Projective ((G).obj (K.X j))]
    (hK : ∀ j : ℤ, (K.X j).IsQuasicoherent)
    (hD : ∀ j : ℤ, ((schemeModuleReflectedInternalHom K N).X j).IsQuasicoherent)
    (eA : (G).obj A ≃ₗ[R] E) (v : (G).obj N ≃ₗ[R] R)
    (w : (⋀[S]^(k + 1 + s) T) ≃ₗ[S] S) (c : Module.Basis (Fin s) S Q)
    (e : T ≃ₗ[S] (S ⊗[R] RingHom.ker (algebraMap R S)) × Q) :
    (G).obj ((schemeModuleReflectedInternalHom K N).homology ((k + 1 : ℕ) : ℤ)) ≃ₗ[R]
      affineCotangentHomModule (R := R) (S := S) (E := E) (Q := Q) (s := s) := by
  let B := ModuleCat.of R R
  let F := (linearExtFunctor R (ModuleCat.{u} R) (k + 1)).flip.obj B
  let eExt := (F.mapIso eA.symm.toModuleIso.op).toLinearEquiv
  exact (schemeModuleAffineExtEquiv R K A N d p hK hD v (k + 1)).symm.trans
    (eExt.trans (extFiniteFreeRegularCotangentEquiv a hGen hS hReg b w c e))

/-- Over the affine spectrum the top cohomology sheaf is the associated
module of those quotient-linear functionals. -/
def schemeModuleAffineTopExtIso
    (K : CochainComplex (X).Modules ℤ) (A N : (X).Modules) (d : ℤ)
    (p : K ⟶ (CochainComplex.singleFunctor (X).Modules 0).obj A) [QuasiIso p]
    [K.IsStrictlyLE d] [∀ j : ℤ, Projective ((G).obj (K.X j))]
    (hK : ∀ j : ℤ, (K.X j).IsQuasicoherent)
    (hD : ∀ j : ℤ, ((schemeModuleReflectedInternalHom K N).X j).IsQuasicoherent)
    (eA : (G).obj A ≃ₗ[R] E) (v : (G).obj N ≃ₗ[R] R)
    (w : (⋀[S]^(k + 1 + s) T) ≃ₗ[S] S) (c : Module.Basis (Fin s) S Q)
    (e : T ≃ₗ[S] (S ⊗[R] RingHom.ker (algebraMap R S)) × Q) :
    (schemeModuleReflectedInternalHom K N).homology ((k + 1 : ℕ) : ℤ) ≅
      tilde (affineCotangentHomModule (R := R) (S := S) (E := E) (Q := Q) (s := s)) := by
  let H := (schemeModuleReflectedInternalHom K N).homology ((k + 1 : ℕ) : ℤ)
  let _ : H.IsQuasicoherent := schemeComplexHomology_isQuasicoherent _ _ hD
  exact (asIso H.fromTildeΓ).symm ≪≫ (tilde.functor R).mapIso
    (schemeModuleAffineTopExtSectionsEquiv R a hGen hS hReg b K A N d p hK hD eA v w c e).toModuleIso

end QtSelection.Geometry.Canonical
