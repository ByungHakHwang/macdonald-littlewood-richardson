import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Relative Kähler differentials on affine open refinements
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

/-- An open immersion between affine schemes gives a formally étale homomorphism. -/
theorem ringHomFormallyEtale_of_specMap_openImmersion {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) [IsOpenImmersion (Spec.map (CommRingCat.ofHom f))] : f.FormallyEtale := by
  have hm : Etale (Spec.map (CommRingCat.ofHom f)) := inferInstance
  have he : f.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp hm
  let _ : Algebra R T := f.toAlgebra
  let _ : Algebra.Etale R T := he
  exact inferInstanceAs (Algebra.FormallyEtale R T)

set_option quotPrecheck false
set_option hygiene false
local notation "ι" => Spec.algebraMap R T
set_option hygiene true

variable (S R T : Type u) [CommRing S] [CommRing R] [CommRing T]
  [Algebra S R] [Algebra S T] [Algebra R T] [IsScalarTower S R T]

private theorem coefficient_formallyEtale_of_openImmersion [IsOpenImmersion (ι)] :
    Algebra.FormallyEtale R T := by
  have heSpec : Etale (Spec.map (CommRingCat.ofHom (algebraMap R T))) := inferInstance
  have he : (algebraMap R T).Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp heSpec
  let A : Algebra R T := inferInstance
  have ha : (algebraMap R T).toAlgebra = A := @toAlgebra_algebraMap R T _ _ A
  have hRaw : @Algebra.Etale R T _ _ (algebraMap R T).toAlgebra := he
  have hA : Algebra.Etale R T := (congrArg (fun B ↦ @Algebra.Etale R T _ _ B) ha).mp hRaw
  let _ := hA
  infer_instance

/-- The scalar extension of relative Kähler differentials to an affine open
is the relative Kähler module of its own coordinate ring. -/
def affineOpenKaehlerEquiv [IsOpenImmersion (ι)] :
    T ⊗[R] KaehlerDifferential S R ≃ₗ[T] KaehlerDifferential S T :=
  let _ := coefficient_formallyEtale_of_openImmersion R T
  KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale S R T

include S in
@[simp]
theorem affineOpenKaehlerEquiv_tmul_d [IsOpenImmersion (ι)] (a : T) (r : R) :
    affineOpenKaehlerEquiv S R T (a ⊗ₜ[R] KaehlerDifferential.D S R r) =
      a • KaehlerDifferential.D S T (algebraMap R T r) := by
  rw [affineOpenKaehlerEquiv, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D]

end QtSelection.Geometry.Canonical
