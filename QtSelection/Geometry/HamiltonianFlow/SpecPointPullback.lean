import Mathlib.AlgebraicGeometry.Limits

/-!
# Detecting scheme pullbacks on affine points

An inverse map defined on affine test schemes glues on the affine
cover. This supplies a pullback criterion using only affine test lifts.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.HamiltonianFlow

universe u

/-- A scheme map inducing bijections on all affine test points is an isomorphism. -/
theorem isIso_of_specPoints_bijective {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : ∀ (R : CommRingCat.{u}), Function.Bijective (fun a : Spec R ⟶ X ↦ a ≫ f)) :
    IsIso f := by
  have hAffine (U : Scheme.{u}) [IsAffine U] :
      Function.Bijective (fun a : U ⟶ X ↦ a ≫ f) := by
    constructor
    · intro a b hab
      rw [← cancel_epi U.isoSpec.inv]
      apply (h _).injective
      simp only [Category.assoc, hab]
    · intro b
      obtain ⟨a, ha⟩ := (h _).surjective (U.isoSpec.inv ≫ b)
      refine ⟨U.isoSpec.hom ≫ a, ?_⟩
      change a ≫ f = U.isoSpec.inv ≫ b at ha
      change (U.isoSpec.hom ≫ a) ≫ f = b
      rw [Category.assoc, ha, Iso.hom_inv_id_assoc]
  have hinj (U : Scheme.{u}) : Function.Injective (fun a : U ⟶ X ↦ a ≫ f) := by
    intro a b hab
    apply U.affineCover.hom_ext
    intro i
    apply (hAffine (U.affineCover.X i)).injective
    simp only [Category.assoc, hab]
  let 𝒰 := Y.affineCover
  choose g hg using fun i : 𝒰.I₀ ↦ (hAffine (𝒰.X i)).surjective (𝒰.f i)
  have hGlue (i j : 𝒰.I₀) :
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j := by
    apply hinj
    simp only [Category.assoc, hg, pullback.condition]
  let inv := 𝒰.glueMorphisms g hGlue
  have hRight : inv ≫ f = 𝟙 Y := by
    apply 𝒰.hom_ext
    intro i
    simp only [← Category.assoc, inv, Scheme.Cover.ι_glueMorphisms, hg, Category.comp_id]
  have hLeft : f ≫ inv = 𝟙 X := hinj X (by simp [Category.assoc, hRight])
  exact ⟨⟨inv, hLeft, hRight⟩⟩

/-- An affine-test factorization through a monomorphism glues to a
factorization of the original scheme map. -/
theorem exists_factor_of_specPoints {W X Y : Scheme.{u}} (a : X ⟶ Y) (f : W ⟶ Y) [Mono f]
    (h : ∀ (R : CommRingCat.{u}) (x : Spec R ⟶ X), ∃ z : Spec R ⟶ W, z ≫ f = x ≫ a) :
    ∃ z : X ⟶ W, z ≫ f = a := by
  let 𝒰 := X.affineCover
  have hLocal (i : 𝒰.I₀) : ∃ z : 𝒰.X i ⟶ W, z ≫ f = 𝒰.f i ≫ a := by
    let e := (𝒰.X i).isoSpec
    obtain ⟨z, hz⟩ := h _ (e.inv ≫ 𝒰.f i)
    refine ⟨e.hom ≫ z, ?_⟩
    rw [Category.assoc, hz, Category.assoc e.inv, Iso.hom_inv_id_assoc]
  choose z hz using hLocal
  have hGlue (i j : 𝒰.I₀) :
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ z i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ z j := by
    apply (cancel_mono f).mp
    rw [Category.assoc, Category.assoc, hz, hz, pullback.condition_assoc]
  refine ⟨𝒰.glueMorphisms z hGlue, ?_⟩
  apply 𝒰.hom_ext
  intro i
  rw [← Category.assoc, Scheme.Cover.ι_glueMorphisms, hz]

/-- A commutative square of schemes is a pullback if it admits unique
lifts from every affine test scheme. -/
theorem isPullback_of_specPoints {W X Y Z : Scheme.{u}}
    (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    (comm : a ≫ f = b ≫ g)
    (h : ∀ (R : CommRingCat.{u}) (x : Spec R ⟶ X) (y : Spec R ⟶ Y),
      x ≫ f = y ≫ g → ∃! w : Spec R ⟶ W, w ≫ a = x ∧ w ≫ b = y) :
    IsPullback a b f g := by
  let e := pullback.lift a b comm
  let : IsIso e := isIso_of_specPoints_bijective e (fun R ↦ by
    apply (Function.bijective_iff_existsUnique _).mpr
    intro z
    obtain ⟨w, hw, hu⟩ := h R (z ≫ pullback.fst f g) (z ≫ pullback.snd f g)
      (by simp only [Category.assoc, pullback.condition])
    refine ⟨w, ?_, ?_⟩
    · apply pullback.hom_ext
      · simpa only [Category.assoc, e, pullback.lift_fst] using hw.1
      · simpa only [Category.assoc, e, pullback.lift_snd] using hw.2
    · intro w' hw'
      apply hu w'
      constructor
      · simpa only [Category.assoc, e, pullback.lift_fst] using
          congrArg (· ≫ pullback.fst f g) hw'
      · simpa only [Category.assoc, e, pullback.lift_snd] using
          congrArg (· ≫ pullback.snd f g) hw')
  exact IsPullback.of_iso_pullback ⟨comm⟩ (asIso e) (pullback.lift_fst ..) (pullback.lift_snd ..)

end QtSelection.Geometry.HamiltonianFlow
