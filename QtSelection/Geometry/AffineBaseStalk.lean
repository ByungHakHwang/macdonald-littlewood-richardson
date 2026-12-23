import QtSelection.Geometry.FixedPointStalkIso

/-!
# Structure and rational evaluation maps on the original scheme stalks
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace QtSelection.Geometry

variable {K : CommRingCat.{u}} {X Y : Scheme.{u}}

/-- The structural algebra map on a stalk over an affine base. -/
def structureStalkMap (π : X ⟶ Spec K) (x : X) : K ⟶ X.presheaf.stalk x :=
  (Scheme.ΓSpecIso K).inv ≫ (Spec K).presheaf.germ ⊤ (π x) trivial ≫ π.stalkMap x

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem structureStalkMap_comp (f : X ⟶ Y) (π : Y ⟶ Spec K) (x : X) :
    structureStalkMap π (f x) ≫ f.stalkMap x = structureStalkMap (f ≫ π) x := by
  rw [structureStalkMap, Category.assoc, Category.assoc, ← Scheme.Hom.stalkMap_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The usual affine stalk isomorphism respects the structure maps over
the base ring. -/
theorem structureStalkMap_spec_stalkIso {A : CommRingCat.{u}} (f : K ⟶ A)
    (p : PrimeSpectrum A) :
    structureStalkMap (Spec.map f) p ≫ (Spec.stalkIso A p).hom =
      CommRingCat.ofHom ((algebraMap A (Localization.AtPrime p.asIdeal)).comp f.hom) := by
  unfold structureStalkMap
  simp only [Category.assoc]
  change (Scheme.ΓSpecIso K).inv ≫ (Spec K).presheaf.germ ⊤ (p.comap f.hom) trivial ≫
    (Spec.map f).stalkMap p ≫ (Spec.stalkIso A p).hom = _
  rw [← Spec.algebraMap_stalkIso_inv_assoc]
  rw [← Scheme.localRingHom_comp_stalkIso f p]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro k
  exact Localization.localRingHom_to_map (p.comap f.hom).asIdeal p.asIdeal f.hom rfl k

set_option backward.isDefEq.respectTransparency false in
/-- The rational point induced on a stalk is a retraction of its structural
map whenever the original rational point is over the identity of the base. -/
theorem structureStalkMap_comp_stalkClosedPointTo [IsLocalRing K]
    (π : X ⟶ Spec K) (p : Spec K ⟶ X) (hp : p ≫ π = 𝟙 _) :
    structureStalkMap π (p (IsLocalRing.closedPoint K)) ≫ Scheme.stalkClosedPointTo p = 𝟙 K := by
  let x := IsLocalRing.closedPoint K
  have h : (Scheme.ΓSpecIso K).inv ≫ (Spec K).presheaf.germ ⊤ ((p ≫ π) x) trivial ≫
      Scheme.stalkClosedPointTo (p ≫ π) = 𝟙 K := by
    rw [hp]
    have hSpec : Spec.map (𝟙 K) = 𝟙 (Spec K) := by simp
    rw [← hSpec, Scheme.germ_stalkClosedPointTo_Spec, Iso.inv_hom_id_assoc]
  simp only [structureStalkMap, Category.assoc]
  change (Scheme.ΓSpecIso K).inv ≫ (Spec K).presheaf.germ ⊤ ((p ≫ π) x) trivial ≫
    π.stalkMap (p (IsLocalRing.closedPoint K)) ≫ Scheme.stalkClosedPointTo p = _
  simpa only [Scheme.stalkClosedPointTo_comp, Category.assoc] using h

set_option backward.isDefEq.respectTransparency false in
/-- An over-base automorphism fixes the structural algebra map into a
stalk at a fixed point. -/
theorem structureStalkMap_fixedPoint (π : X ⟶ Spec K) (e : X ≅ X)
    (he : e.hom ≫ π = π) (x : X) (hx : e.hom x = x) :
    structureStalkMap π x ≫ (fixedPointStalkIso e x hx).hom = structureStalkMap π x := by
  simp only [structureStalkMap, Category.assoc]
  rw [stalkMap_comp_fixedPointStalkIso π e he x hx]

set_option backward.isDefEq.respectTransparency false in
/-- The fixed-point stalk pullback represents the original scheme action. -/
theorem fixedPointStalkIso_fromSpecStalk (e : X ≅ X) (x : X) (hx : e.hom x = x) :
    Spec.map (fixedPointStalkIso e x hx).hom ≫ X.fromSpecStalk x =
      X.fromSpecStalk x ≫ e.hom := by
  rw [fixedPointStalkIso_hom, Spec.map_comp, Category.assoc, TopCat.Presheaf.stalkCongr_hom,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

end QtSelection.Geometry
