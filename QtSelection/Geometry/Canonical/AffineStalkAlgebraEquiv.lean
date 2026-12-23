import QtSelection.Geometry.Canonical.KaehlerTransitivity
import QtSelection.Geometry.Canonical.SmoothClosedImmersionCotangent

/-!
# Affine calculations of the absolute differential module on a stalk
-/

noncomputable section

open AlgebraicGeometry CategoryTheory KaehlerDifferential
open scoped TensorProduct

namespace QtSelection.Geometry

universe u

set_option backward.isDefEq.respectTransparency false

/-- A ring isomorphism under `K` is linear for the two algebra structures from `K`. -/
private def ringEquivAlgEquiv {K S T : Type*} [CommRing K] [CommRing S] [CommRing T]
    {r : K →+* S} {s : K →+* T} (e : S ≃+* T) (h : e.toRingHom.comp r = s) :
    letI : Algebra K S := r.toAlgebra
    letI : Algebra K T := s.toAlgebra
    S ≃ₐ[K] T :=
  letI : Algebra K S := r.toAlgebra
  letI : Algebra K T := s.toAlgebra
  AlgEquiv.ofRingEquiv (f := e) (RingHom.congr_fun h)

section OverBase

variable {K : Type u} [CommRing K] {X Y : Scheme.{u}}
  (π : Y ⟶ Spec (CommRingCat.of K)) (p : X ⟶ Y) (x : X)
  [IsIso (p.stalkMap x)]

/-- A stalk isomorphism coming from a map over an affine base is linear
over that base. -/
def structureStalkAlgebraEquiv :
    letI : Algebra K (Y.presheaf.stalk (p x)) := (structureStalkMap π (p x)).hom.toAlgebra
    letI : Algebra K (X.presheaf.stalk x) := (structureStalkMap (p ≫ π) x).hom.toAlgebra
    (Y.presheaf.stalk (p x)) ≃ₐ[K] (X.presheaf.stalk x) := by
  letI : Algebra K (Y.presheaf.stalk (p x)) := (structureStalkMap π (p x)).hom.toAlgebra
  letI : Algebra K (X.presheaf.stalk x) := (structureStalkMap (p ≫ π) x).hom.toAlgebra
  exact ringEquivAlgEquiv (asIso (p.stalkMap x)).commRingCatIsoToRingEquiv
    (congrArg CommRingCat.Hom.hom (structureStalkMap_comp p π x))

end OverBase

variable {K A : Type u} [CommRing K] [CommRing A] [Algebra K A] {X : Scheme.{u}}
  (π : X ⟶ Spec (CommRingCat.of K))
  (f : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion f]
  (hf : f ≫ π = Spec.algebraMap K A) (x : PrimeSpectrum A)

private def specStalkAlgebraEquiv (x : PrimeSpectrum A) :
    let : Algebra K ((Spec (CommRingCat.of A)).presheaf.stalk x) :=
      (structureStalkMap (Spec.algebraMap K A) x).hom.toAlgebra
    ((Spec (CommRingCat.of A)).presheaf.stalk x) ≃ₐ[K] Localization.AtPrime x.asIdeal := by
  let B := (Spec (CommRingCat.of A)).presheaf.stalk x
  let C := Localization.AtPrime x.asIdeal
  let r := structureStalkMap (Spec.algebraMap K A) x
  let : Algebra K B := r.hom.toAlgebra
  let e := Spec.stalkIso (CommRingCat.of A) x
  have hh : (e.hom.hom.comp r.hom) = algebraMap K C := by
    have hh' := structureStalkMap_spec_stalkIso (CommRingCat.ofHom (algebraMap K A)) x
    exact (congrArg CommRingCat.Hom.hom hh').trans (IsScalarTower.algebraMap_eq K A C).symm
  exact AlgEquiv.ofRingEquiv (f := e.commRingCatIsoToRingEquiv) fun a ↦ DFunLike.congr_fun hh a

include hf in
/-- The affine stalk identification preserves the algebra over which the
scheme is defined. -/
def affineStalkAlgebraEquiv :
    letI : Algebra K (X.presheaf.stalk (f x)) :=
      (structureStalkMap π (f x)).hom.toAlgebra
    (X.presheaf.stalk (f x)) ≃ₐ[K] Localization.AtPrime x.asIdeal := by
  letI : Algebra K (X.presheaf.stalk (f x)) := (structureStalkMap π (f x)).hom.toAlgebra
  let B := (Spec (CommRingCat.of A)).presheaf.stalk x
  letI : Algebra K B := (structureStalkMap (f ≫ π) x).hom.toAlgebra
  let hAlg : (letI : Algebra K B := (structureStalkMap (f ≫ π) x).hom.toAlgebra
    B ≃ₐ[K] Localization.AtPrime x.asIdeal) := by
    rw [hf]
    exact specStalkAlgebraEquiv (K := K) x
  exact (structureStalkAlgebraEquiv π f x).trans hAlg

variable {S T : Type*} [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  [Nontrivial S] [Nontrivial T] [Module.Free S Ω[S⁄K]]

omit [IsOpenImmersion f] in
/-- The cotangent rank is unchanged by an affine algebra equivalence. -/
theorem finrank_kaehler_eq_of_algEquiv (e : S ≃ₐ[K] T) :
    Module.finrank S Ω[S⁄K] = Module.finrank T Ω[T⁄K] := by
  let : Algebra S T := e.toRingHom.toAlgebra
  let : IsScalarTower K S T := IsScalarTower.of_algebraMap_eq fun a ↦ (e.commutes a).symm
  let : Algebra.FormallyEtale S T := Algebra.FormallyEtale.of_equiv
    (AlgEquiv.ofBijective (Algebra.ofId S T) e.bijective)
  rw [← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K S T).finrank_eq, Module.finrank_baseChange]

include hf in
/-- The absolute cotangent rank at a point of a smooth affine chart is
the rank at the corresponding prime of its coordinate ring. -/
theorem structureStalk_affineKaehler_finrank [Algebra.FormallySmooth K A] [Algebra.EssFiniteType K A] :
    letI : Algebra K (X.presheaf.stalk (f x)) := (structureStalkMap π (f x)).hom.toAlgebra
    Module.finrank (X.presheaf.stalk (f x)) Ω[X.presheaf.stalk (f x)⁄K] =
      Module.rankAtStalk Ω[A⁄K] x := by
  let : Algebra K (X.presheaf.stalk (f x)) := (structureStalkMap π (f x)).hom.toAlgebra
  let B := Localization.AtPrime x.asIdeal
  let : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization x.asIdeal.primeCompl
  let : Algebra.FormallySmooth K B := Algebra.FormallySmooth.comp K A B
  let : Algebra.EssFiniteType A B := Algebra.EssFiniteType.of_isLocalization B x.asIdeal.primeCompl
  let : Algebra.EssFiniteType K B := Algebra.EssFiniteType.comp K A B
  let : Module.Flat B Ω[B⁄K] := Module.Flat.of_projective
  let : Module.Free B Ω[B⁄K] := Module.free_of_flat_of_isLocalRing
  let : Module.Flat A Ω[A⁄K] := Module.Flat.of_projective
  rw [← finrank_kaehler_eq_of_algEquiv (affineStalkAlgebraEquiv π f hf x).symm,
    ← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A B).finrank_eq,
    ← Module.rankAtStalk_eq_finrank_tensorProduct (M := Ω[A⁄K]) x]

end QtSelection.Geometry
