import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyAffine

/-!
# Restriction in the affine coordinates of the universal family
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (Plane PlaneVar)

universe u

section AffineOpenCoordinates

variable {X : Scheme.{u}} {R T : Type u} [CommRing R] [CommRing T]
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
  (k : Spec (CommRingCat.of T) ⟶ X) [IsOpenImmersion k]
  (v : CommRingCat.of R ⟶ CommRingCat.of T) (h : k = Spec.map v ≫ j)

include h in
/-- Factoring an affine open through another affine open gives containment of their images. -/
theorem affineSpecOpen_le_of_factor : k.opensRange ≤ j.opensRange := by
  change Set.range k ⊆ Set.range j
  rintro _ ⟨x, rfl⟩
  exact ⟨Spec.map v x, by rw [h, Scheme.Hom.comp_apply]⟩

/-- The restriction on sections of nested affine opens, in source coordinates. -/
theorem affineSpecOpenCoordinateIso_restrict :
    X.presheaf.map (homOfLE (affineSpecOpen_le_of_factor j k v h)).op ≫
      (affineSpecOpenCoordinateIso k).hom = (affineSpecOpenCoordinateIso j).hom ≫ v := by
  have e : k.opensRange ≤ (𝟙 X : X ⟶ X) ⁻¹ᵁ j.opensRange :=
    affineSpecOpen_le_of_factor j k v h
  have he := affineSpecOpenCoordinateIso_comp j k (𝟙 X) v (by simpa only [Category.comp_id] using h) e
  let r : Γ(X, j.opensRange) ⟶ Γ(X, k.opensRange) :=
    X.presheaf.map (homOfLE (affineSpecOpen_le_of_factor j k v h)).op
  change ((𝟙 X : X ⟶ X).app j.opensRange ≫ r) ≫ (affineSpecOpenCoordinateIso k).hom = _ at he
  have hr : (𝟙 X : X ⟶ X).app j.opensRange ≫ r = r := Category.id_comp r
  exact (congrArg (fun g ↦ g ≫ (affineSpecOpenCoordinateIso k).hom) hr).symm.trans he

end AffineOpenCoordinates

variable (S : Type u) [CommRing S] {X : Scheme.{u}} (a : X ⟶ Spec (CommRingCat.of S))
  {R T : Type u} [CommRing R] [CommRing T] [Algebra S R] [Algebra S T]
  (j : Spec (CommRingCat.of R) ⟶ X) (hj : j ≫ a = Spec.algebraMap S R)
  (k : Spec (CommRingCat.of T) ⟶ X) (hk : k ≫ a = Spec.algebraMap S T)
  (φ : R →ₐ[S] T) (h : k = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j)

local notation "PR" => Plane (R := R)
local notation "PT" => Plane (R := T)
local notation "φP" => MvPolynomial.map (σ := PlaneVar) φ.toRingHom
local notation "Ambient" => hilbertPlaneOver S a

include h in
/-- The smaller plane chart factors through the larger one by polynomial coefficient extension. -/
theorem hilbertPlaneAffineChart_restrict :
    hilbertPlaneAffineChart S a k hk =
      Spec.map (CommRingCat.ofHom φP) ≫ hilbertPlaneAffineChart S a j hj := by
  have hC : (φP).comp (algebraMap R PR) = (algebraMap T PT).comp φ.toRingHom := by
    apply RingHom.ext
    intro x
    simp [MvPolynomial.algebraMap_eq]
  have hS : φ.toRingHom.comp (algebraMap S R) = algebraMap S T := RingHom.ext φ.commutes
  have hP : (φP).comp (MvPolynomial.map (σ := PlaneVar) (algebraMap S R)) =
      MvPolynomial.map (σ := PlaneVar) (algebraMap S T) := by
    apply RingHom.ext
    intro x
    exact (MvPolynomial.map_map (algebraMap S R) φ.toRingHom x).trans
      (congrArg (fun g ↦ MvPolynomial.map g x) hS)
  apply pullback.hom_ext
  · rw [hilbertPlaneAffineChart_fst, Category.assoc, hilbertPlaneAffineChart_fst, h]
    rw [← Category.assoc, ← Category.assoc]
    change (Spec.map (CommRingCat.ofHom (algebraMap T PT)) ≫
        Spec.map (CommRingCat.ofHom φ.toRingHom)) ≫ j =
      (Spec.map (CommRingCat.ofHom φP) ≫ Spec.map (CommRingCat.ofHom (algebraMap R PR))) ≫ j
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hC]
  · rw [hilbertPlaneAffineChart_snd, Category.assoc, hilbertPlaneAffineChart_snd,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, hP]

variable [IsOpenImmersion j] [IsOpenImmersion k]

local notation "UR" => hilbertPlaneAffineOpen S a j hj
local notation "UT" => hilbertPlaneAffineOpen S a k hk

include h in
/-- The smaller base chart induces a smaller plane chart. -/
theorem hilbertPlaneAffineOpen_le : (UT).1 ≤ (UR).1 :=
  affineSpecOpen_le_of_factor (hilbertPlaneAffineChart S a j hj) (hilbertPlaneAffineChart S a k hk)
    (CommRingCat.ofHom φP) (hilbertPlaneAffineChart_restrict S a j hj k hk φ h)

/-- Restriction of plane sections is coefficient extension in the polynomial chart coordinates. -/
theorem hilbertPlaneAffineCoordinateIso_restrict :
    (Ambient).presheaf.map (homOfLE (hilbertPlaneAffineOpen_le S a j hj k hk φ h)).op ≫
        (hilbertPlaneAffineCoordinateIso S a k hk).hom =
      (hilbertPlaneAffineCoordinateIso S a j hj).hom ≫ CommRingCat.ofHom φP :=
  affineSpecOpenCoordinateIso_restrict (hilbertPlaneAffineChart S a j hj)
    (hilbertPlaneAffineChart S a k hk) (CommRingCat.ofHom φP)
    (hilbertPlaneAffineChart_restrict S a j hj k hk φ h)

variable {n : ℕ} (f : X ⟶ hilbertScheme S n)

local notation "Z" => hilbertUniversalFamilyScheme S a f
local notation "p" => hilbertUniversalFamilyToBase S a f
local notation "ιZ" => Scheme.IdealSheafData.subschemeι (hilbertUniversalFamilyIdeal S a f)
set_option quotPrecheck false in
local notation "WR" => (p ⁻¹ᵁ (Scheme.Hom.opensRange j))
set_option quotPrecheck false in
local notation "WT" => (p ⁻¹ᵁ (Scheme.Hom.opensRange k))
local notation "JR" => AffineFamily.ideal (familyOfAffineHilbertPoint S n (j ≫ f))
local notation "JT" => AffineFamily.ideal (familyOfAffineHilbertPoint S n (k ≫ f))

include h in
/-- The inverse images of the two base charts in the actual universal family are nested. -/
theorem hilbertUniversalFamilyAffineOpen_le : WT ≤ WR :=
  (p).preimage_mono (affineSpecOpen_le_of_factor j k (CommRingCat.ofHom φ.toRingHom) h)

/-- Pullback from the ambient plane to the universal family commutes with restriction. -/
theorem hilbertUniversalFamilyAffinePullback_restrict :
    hilbertUniversalFamilyAffinePullback S a j hj f ≫
        (Z).presheaf.map (homOfLE (hilbertUniversalFamilyAffineOpen_le S a j k φ h f)).op =
      (Ambient).presheaf.map (homOfLE (hilbertPlaneAffineOpen_le S a j hj k hk φ h)).op ≫
        hilbertUniversalFamilyAffinePullback S a k hk f := by
  let eR := hilbertUniversalFamilyAffine_preimage S a j hj f
  let eT := hilbertUniversalFamilyAffine_preimage S a k hk f
  change (ιZ).appLE (UR).1 WR eR.le ≫ (Z).presheaf.map _ =
    (Ambient).presheaf.map _ ≫ (ιZ).appLE (UT).1 WT eT.le
  rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

include h in
omit [IsOpenImmersion j] [IsOpenImmersion k] in
private theorem hilbertUniversalFamilyAffine_ideal_map : (JR).map φP = JT := by
  rw [h, Category.assoc, familyOfAffineHilbertPoint_baseChange, AffineFamily.baseChange_ideal]

include h in
omit [IsOpenImmersion j] [IsOpenImmersion k] in
/-- The coordinate map between the polynomial quotient rings of the two classified families. -/
def hilbertUniversalFamilyAffineQuotientMap : (PR ⧸ JR) →+* (PT ⧸ JT) :=
  Ideal.quotientMap JT φP (Ideal.map_le_iff_le_comap.mp
    (hilbertUniversalFamilyAffine_ideal_map S j k φ h f).le)

omit [IsOpenImmersion j] [IsOpenImmersion k] in
@[simp]
theorem hilbertUniversalFamilyAffineQuotientMap_mk (r : PR) :
    hilbertUniversalFamilyAffineQuotientMap S j k φ h f (Ideal.Quotient.mk JR r) =
      Ideal.Quotient.mk JT (φP r) := Ideal.quotientMap_mk

omit [IsOpenImmersion j] [IsOpenImmersion k] in
@[simp]
theorem hilbertUniversalFamilyAffineQuotientMap_algebraMap (r : R) :
    hilbertUniversalFamilyAffineQuotientMap S j k φ h f (algebraMap R (PR ⧸ JR) r) =
      algebraMap T (PT ⧸ JT) (φ r) := by
  change hilbertUniversalFamilyAffineQuotientMap S j k φ h f
      (Ideal.Quotient.mk JR (MvPolynomial.C r)) = Ideal.Quotient.mk JT (MvPolynomial.C (φ r))
  rw [hilbertUniversalFamilyAffineQuotientMap_mk, MvPolynomial.map_C]
  rfl

/-- Under the affine section isomorphisms, the actual restriction on universal-family
sections is the polynomial quotient map induced by the coefficient map. -/
theorem hilbertUniversalFamilyAffineSectionIso_restrict :
    (Z).presheaf.map (homOfLE (hilbertUniversalFamilyAffineOpen_le S a j k φ h f)).op ≫
        (hilbertUniversalFamilyAffineSectionIso S a k hk f).hom =
      (hilbertUniversalFamilyAffineSectionIso S a j hj f).hom ≫
        CommRingCat.ofHom (hilbertUniversalFamilyAffineQuotientMap S j k φ h f) := by
  let pR := hilbertUniversalFamilyAffinePullback S a j hj f
  let pT := hilbertUniversalFamilyAffinePullback S a k hk f
  let eR := (hilbertUniversalFamilyAffineSectionIso S a j hj f).hom
  let eT := (hilbertUniversalFamilyAffineSectionIso S a k hk f).hom
  let cR := (hilbertPlaneAffineCoordinateIso S a j hj).hom
  let cT := (hilbertPlaneAffineCoordinateIso S a k hk).hom
  let rZ := (Z).presheaf.map (homOfLE (hilbertUniversalFamilyAffineOpen_le S a j k φ h f)).op
  let rA := (Ambient).presheaf.map (homOfLE (hilbertPlaneAffineOpen_le S a j hj k hk φ h)).op
  let v := CommRingCat.ofHom φP
  let q := CommRingCat.ofHom (hilbertUniversalFamilyAffineQuotientMap S j k φ h f)
  let mkR := CommRingCat.ofHom (Ideal.Quotient.mk JR)
  let mkT := CommRingCat.ofHom (Ideal.Quotient.mk JT)
  have hQ : v ≫ mkT = mkR ≫ q := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (hilbertUniversalFamilyAffineQuotientMap_mk S j k φ h f x).symm
  let : Epi pR := ConcreteCategory.epi_of_surjective pR
    (hilbertUniversalFamilyAffinePullback_surjective S a j hj f)
  change rZ ≫ eT = eR ≫ q
  apply (cancel_epi pR).mp
  calc
    pR ≫ rZ ≫ eT = (rA ≫ pT) ≫ eT := by
      rw [← Category.assoc pR, hilbertUniversalFamilyAffinePullback_restrict S a j hj k hk φ h f]
    _ = (rA ≫ cT) ≫ mkT := by
      rw [Category.assoc, hilbertUniversalFamilyAffineSectionIso_pullback, ← Category.assoc]
    _ = cR ≫ mkR ≫ q := by
      rw [hilbertPlaneAffineCoordinateIso_restrict S a j hj k hk φ h, Category.assoc, hQ]
    _ = pR ≫ eR ≫ q := by
      rw [← Category.assoc cR, ← hilbertUniversalFamilyAffineSectionIso_pullback, Category.assoc]

/-- Evaluating a section after restriction gives the coefficient image of its
original coordinate class. -/
theorem hilbertUniversalFamilyAffineSectionIso_restrict_apply (x : Γ(Z, WR)) :
    (hilbertUniversalFamilyAffineSectionIso S a k hk f).hom
        ((Z).presheaf.map (homOfLE (hilbertUniversalFamilyAffineOpen_le S a j k φ h f)).op x) =
      hilbertUniversalFamilyAffineQuotientMap S j k φ h f
        ((hilbertUniversalFamilyAffineSectionIso S a j hj f).hom x) :=
  congrArg (fun g : Γ(Z, WR) ⟶ CommRingCat.of (PT ⧸ JT) ↦ g x)
    (hilbertUniversalFamilyAffineSectionIso_restrict S a j hj k hk φ h f)

end QtSelection.Geometry.MonomialChart.Atlas
