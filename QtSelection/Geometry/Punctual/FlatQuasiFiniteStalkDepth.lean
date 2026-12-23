import QtSelection.Algebra.FlatQuasiFiniteDepth
import QtSelection.Algebra.LocalizedScalarQuotient
import QtSelection.Algebra.LocalDepthAtPrimeQuotient
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Depth of stalks under flat quasi-finite morphisms
-/

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry

universe u

/-- Cohen–Macaulayness ascends along flat, locally quasi-finite morphisms of
locally Noetherian schemes. -/
theorem stalk_depth_eq_ringKrullDim_of_flat_locallyQuasiFinite {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (f : X ⟶ Y)
    [Flat f] [LocallyQuasiFinite f] (x : X)
    (hCM : (IsLocalRing.depth (ModuleCat.of (Y.presheaf.stalk (f x))
      (Y.presheaf.stalk (f x))) : WithBot ℕ∞) = ringKrullDim (Y.presheaf.stalk (f x))) :
    (IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)) : WithBot ℕ∞) =
      ringKrullDim (X.presheaf.stalk x) := by
  let R := Y.presheaf.stalk (f x)
  let S := X.presheaf.stalk x
  let φ := (f.stalkMap x).hom
  let : Algebra R S := φ.toAlgebra
  have : Module.Flat R S := Flat.stalkMap f x
  have : Algebra.QuasiFinite R S := f.quasiFiniteAt x
  have : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom φ)
  exact QtSelection.Algebra.localDepth_eq_ringKrullDim_of_flat_quasiFinite hCM

/-- A prime-local regular module has the same depth as the structure
stalk at the corresponding point of an open affine chart. -/
theorem atPrime_depth_eq_stalk_depth_of_openAffine {X : Scheme.{u}} [IsLocallyNoetherian X]
    {A : Type u} [CommRing A] [IsNoetherianRing A] (c : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion c] (p : PrimeSpectrum A) :
    IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p.asIdeal)
      (LocalizedModule.AtPrime p.asIdeal A)) =
    IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk (c p)) (X.presheaf.stalk (c p))) := by
  let x : (Spec (CommRingCat.of A) : Scheme) := p
  have : IsIso (c.stalkMap x) := (IsOpenImmersion.iff_isIso_stalkMap.mp ‹_›).2 x
  let e := ((asIso (c.stalkMap x)) ≪≫ Spec.stalkIso (CommRingCat.of A) x).commRingCatIsoToRingEquiv
  rw [IsLocalRing.depth_eq_of_iso (QtSelection.Algebra.localizedAtPrimeSelfLinearEquiv p.asIdeal).toModuleIso]
  exact QtSelection.Algebra.localDepth_eq_of_ringEquiv e

/-- The depth equality at the corresponding scheme stalk gives the depth
equality at any prime on an open affine chart. -/
theorem atPrime_depth_eq_ringKrullDim_of_openAffine {X : Scheme.{u}} [IsLocallyNoetherian X]
    {A : Type u} [CommRing A] [IsNoetherianRing A] (c : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion c] (P : Ideal A) [P.IsPrime]
    (hCM : (IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk (c ⟨P, inferInstance⟩))
      (X.presheaf.stalk (c ⟨P, inferInstance⟩))) : WithBot ℕ∞) =
      ringKrullDim (X.presheaf.stalk (c ⟨P, inferInstance⟩))) :
    (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime P) (Localization.AtPrime P)) : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime P) := by
  let x : (Spec (CommRingCat.of A) : Scheme) := ⟨P, ‹_›⟩
  have : IsIso (c.stalkMap x) := (IsOpenImmersion.iff_isIso_stalkMap.mp ‹_›).2 x
  let e := ((asIso (c.stalkMap x)) ≪≫ Spec.stalkIso (CommRingCat.of A) x).commRingCatIsoToRingEquiv
  exact QtSelection.Algebra.localDepth_eq_ringKrullDim_of_ringEquiv e hCM

end QtSelection.Geometry
