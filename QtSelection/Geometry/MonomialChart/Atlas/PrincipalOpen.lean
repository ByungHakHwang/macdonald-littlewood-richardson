import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Principal-open covers of an affine scheme

The pullback of two principal-open immersions is the spectrum of the
localization at their product, with the expected localization maps.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable {R : Type u} [CommRing R]

/-- The canonical morphism from the spectrum of a localization. -/
abbrev principalMap (r : R) : Spec (CommRingCat.of (Localization.Away r)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))

theorem principalMap_opensRange (r : R) : (principalMap r).opensRange = PrimeSpectrum.basicOpen r :=
  Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of R) r

private theorem principalOverlap_range_eq (r s : R) :
    Set.range (principalMap (r * s)) =
      Set.range (pullback.fst (principalMap r) (principalMap s) ≫ principalMap r) := by
  rw [IsOpenImmersion.range_pullback_to_base_of_left]
  simp only [← Scheme.Hom.coe_opensRange, principalMap_opensRange, PrimeSpectrum.basicOpen_mul]
  rfl

/-- The intersection of two basic opens is the basic open of their product. -/
def principalOverlapIso (r s : R) :
    Spec (CommRingCat.of (Localization.Away (r * s))) ≅ pullback (principalMap r) (principalMap s) :=
  IsOpenImmersion.isoOfRangeEq _ _ (principalOverlap_range_eq r s)

theorem principalOverlapIso_hom_comp (r s : R) :
    (principalOverlapIso r s).hom ≫ pullback.fst (principalMap r) (principalMap s) ≫ principalMap r =
      principalMap (r * s) :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- Restriction from the open for `r` to the open for `r * s` on coordinate rings. -/
abbrev firstPrincipalRestriction (r s : R) :
    Localization.Away r →+* Localization.Away (r * s) :=
  IsLocalization.Away.awayToAwayRight r s

/-- Restriction from the open for `s` to the open for `r * s` on coordinate rings. -/
abbrev secondPrincipalRestriction (r s : R) :
    Localization.Away s →+* Localization.Away (r * s) :=
  IsLocalization.Away.awayToAwayLeft s r

theorem firstPrincipalRestriction_comp (r s : R) :
    (firstPrincipalRestriction r s).comp (algebraMap R (Localization.Away r)) =
      algebraMap R (Localization.Away (r * s)) :=
  IsLocalization.Away.lift_comp _ _

theorem secondPrincipalRestriction_comp (r s : R) :
    (secondPrincipalRestriction r s).comp (algebraMap R (Localization.Away s)) =
      algebraMap R (Localization.Away (r * s)) :=
  IsLocalization.Away.lift_comp _ _

@[reassoc]
theorem principalOverlapIso_hom_fst (r s : R) :
    (principalOverlapIso r s).hom ≫ pullback.fst (principalMap r) (principalMap s) =
      Spec.map (CommRingCat.ofHom (firstPrincipalRestriction r s)) := by
  rw [← cancel_mono (principalMap r), Category.assoc, principalOverlapIso_hom_comp,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, firstPrincipalRestriction_comp]

@[reassoc]
theorem principalOverlapIso_hom_snd (r s : R) :
    (principalOverlapIso r s).hom ≫ pullback.snd (principalMap r) (principalMap s) =
      Spec.map (CommRingCat.ofHom (secondPrincipalRestriction r s)) := by
  rw [← cancel_mono (principalMap s), Category.assoc, ← pullback.condition,
    principalOverlapIso_hom_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    secondPrincipalRestriction_comp]

end QtSelection.Geometry.MonomialChart.Atlas

namespace QtSelection.Geometry

universe v

/-- `Spec` sends the algebra maps of a scalar tower to a commuting triangle. -/
theorem spec_algebraMap_comp (P Q T : Type v) [CommRing P] [CommRing Q] [CommRing T]
    [Algebra P Q] [Algebra Q T] [Algebra P T] [IsScalarTower P Q T] :
    Spec.algebraMap Q T ≫ Spec.algebraMap P Q = Spec.algebraMap P T := by
  simp only [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

/-- `Spec` sends a composite of algebra maps to the composite in the opposite order. -/
theorem spec_algHom_comp {S A B C : Type v} [CommRing S] [CommRing A] [CommRing B] [CommRing C]
    [Algebra S A] [Algebra S B] [Algebra S C] (f : B →ₐ[S] C) (g : A →ₐ[S] B) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map (CommRingCat.ofHom g.toRingHom) =
      Spec.map (CommRingCat.ofHom (f.comp g).toRingHom) :=
  (Spec.map_comp (CommRingCat.ofHom g.toRingHom) (CommRingCat.ofHom f.toRingHom)).symm

/-- `Spec` sends a map of `S`-algebras to a morphism over `Spec S`. -/
@[reassoc]
theorem spec_algHom_comp_algebraMap {S A B : Type v} [CommRing S] [CommRing A] [CommRing B]
    [Algebra S A] [Algebra S B] (f : A →ₐ[S] B) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.algebraMap S A = Spec.algebraMap S B :=
  (Spec.map_comp (CommRingCat.ofHom (algebraMap S A)) (CommRingCat.ofHom f.toRingHom)).symm.trans
    (congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) f.comp_algebraMap)

end QtSelection.Geometry
