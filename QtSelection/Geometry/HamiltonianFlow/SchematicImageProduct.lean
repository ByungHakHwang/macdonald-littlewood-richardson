import QtSelection.Geometry.HamiltonianFlow.SeparatedGraphClosure

/-!
# Products of schematic images

Over a field, independent quasi-compact graph closures commute with
taking their product as closed subschemes of the product ambient scheme.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

variable {X Y X' Y' S : Scheme.{u}}

private theorem pullbackMapLeft_isPullback (a : X' ⟶ S) (b : Y ⟶ S)
    (x : X ⟶ S) (f : X ⟶ X') (h : x = f ≫ a) :
    IsPullback (pullback.fst x b) (pullback.map x b a b f (𝟙 Y) (𝟙 S) (by simpa) (by simp))
      f (pullback.fst a b) := by
  subst x
  apply IsPullback.flip
  exact (IsPullback.paste_horiz_iff (IsPullback.of_hasPullback a b).flip
    (by simp)).mp (by simpa using (IsPullback.of_hasPullback (f ≫ a) b).flip)

private theorem pullbackMapRight_isPullback (a : X ⟶ S) (b : Y' ⟶ S)
    (y : Y ⟶ S) (g : Y ⟶ Y') (h : y = g ≫ b) :
    IsPullback (pullback.snd a y) (pullback.map a y a b (𝟙 X) g (𝟙 S) (by simp) (by simpa))
      g (pullback.snd a b) := by
  subst y
  apply IsPullback.flip
  exact (IsPullback.paste_horiz_iff (IsPullback.of_hasPullback a b) (by simp)).mp
    (by simpa using IsPullback.of_hasPullback a (g ≫ b))

/-- Products of quasi-compact schematically dominant morphisms are
schematically dominant when the indicated structures over the base are flat. -/
theorem isSchemeTheoreticallyDominant_pullbackMap (x : X ⟶ S) (y : Y ⟶ S)
    (a : X' ⟶ S) (b : Y' ⟶ S) (f : X ⟶ X') (g : Y ⟶ Y')
    (hx : x = f ≫ a) (hy : y = g ≫ b)
    [Flat y] [Flat a] [IsSchemeTheoreticallyDominant f] [QuasiCompact f]
    [IsSchemeTheoreticallyDominant g] [QuasiCompact g] :
    IsSchemeTheoreticallyDominant
      (pullback.map x y a b f g (𝟙 S) (by simpa) (by simpa)) := by
  let l := pullback.map x y a y f (𝟙 Y) (𝟙 S) (by simpa) (by simp)
  let r := pullback.map a y a b (𝟙 X') g (𝟙 S) (by simp) (by simpa)
  let _ : IsSchemeTheoreticallyDominant l :=
    IsSchemeTheoreticallyDominant.of_isPullback (pullbackMapLeft_isPullback a y x f hx)
  let _ : IsSchemeTheoreticallyDominant r :=
    IsSchemeTheoreticallyDominant.of_isPullback (pullbackMapRight_isPullback a b y g hy)
  have h : l ≫ r = pullback.map x y a b f g (𝟙 S) (by simpa) (by simpa) := by
    apply pullback.hom_ext <;> simp [l, r]
  exact h ▸ inferInstance

/-- Morphism properties stable under composition and base change are preserved
by taking products over a fixed base. -/
theorem pullbackMap_mem_of_stable
    (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] [P.IsStableUnderComposition]
    (x : X ⟶ S) (y : Y ⟶ S) (a : X' ⟶ S) (b : Y' ⟶ S) (f : X ⟶ X') (g : Y ⟶ Y')
    (hx : x = f ≫ a) (hy : y = g ≫ b) (hf : P f) (hg : P g) :
    P (pullback.map x y a b f g (𝟙 S) (by simpa) (by simpa)) := by
  let l := pullback.map x y a y f (𝟙 Y) (𝟙 S) (by simpa) (by simp)
  let r := pullback.map a y a b (𝟙 X') g (𝟙 S) (by simp) (by simpa)
  have hl : P l := MorphismProperty.of_isPullback (pullbackMapLeft_isPullback a y x f hx) hf
  have hr : P r := MorphismProperty.of_isPullback (pullbackMapRight_isPullback a b y g hy) hg
  have h : l ≫ r = pullback.map x y a b f g (𝟙 S) (by simpa) (by simpa) := by
    apply pullback.hom_ext <;> simp [l, r]
  exact h ▸ P.comp_mem l r hl hr

/-- The product inclusion from the two schematic images into the product ambient scheme. -/
abbrev schematicImageProductι (a : X' ⟶ S) (b : Y' ⟶ S)
    (f : X ⟶ X') (g : Y ⟶ Y') :
    pullback (f.imageι ≫ a) (g.imageι ≫ b) ⟶ pullback a b :=
  pullback.map _ _ a b f.imageι g.imageι (𝟙 S) (by simp) (by simp)

instance (a : X' ⟶ S) (b : Y' ⟶ S) (f : X ⟶ X') (g : Y ⟶ Y') :
    IsClosedImmersion (schematicImageProductι a b f g) := by
  let _ : MorphismProperty.IsStableUnderComposition
      (@IsClosedImmersion : MorphismProperty Scheme.{u}) :=
    ⟨fun f g hf hg ↦ IsClosedImmersion.comp f g⟩
  exact pullbackMap_mem_of_stable @IsClosedImmersion _ _ _ _ _ _ rfl rfl
    inferInstance inferInstance

/-- Over a field, the image of the product is the product of the schematic images. -/
def schematicImageProductIso {K : Type u} [Field K]
    (a : X' ⟶ Spec (CommRingCat.of K)) (b : Y' ⟶ Spec (CommRingCat.of K))
    (f : X ⟶ X') (g : Y ⟶ Y') [QuasiCompact f] [QuasiCompact g] :
    (pullback.map (f ≫ a) (g ≫ b) a b f g (𝟙 _) (by simp) (by simp)).image ≅
      pullback (f.imageι ≫ a) (g.imageι ≫ b) := by
  let x := f ≫ a
  let y := g ≫ b
  let x' := f.imageι ≫ a
  let y' := g.imageι ≫ b
  have hx : x = f.toImage ≫ x' := by simp [x, x', ← Category.assoc]
  have hy : y = g.toImage ≫ y' := by simp [y, y', ← Category.assoc]
  let m := pullback.map x y x' y' f.toImage g.toImage (𝟙 _) (by simpa) (by simpa)
  let i := schematicImageProductι a b f g
  let k := pullback.map x y a b f g (𝟙 _) (by simp [x]) (by simp [y])
  let _ : IsSchemeTheoreticallyDominant f.toImage := isSchemeTheoreticallyDominant_toImage f
  let _ : IsSchemeTheoreticallyDominant g.toImage := isSchemeTheoreticallyDominant_toImage g
  let _ : IsSchemeTheoreticallyDominant m :=
    isSchemeTheoreticallyDominant_pullbackMap x y x' y' f.toImage g.toImage hx hy
  have hFac : m ≫ i = k := by
    apply pullback.hom_ext <;> simp [m, i, k, x', y']
  have hKer : i.ker = k.ker := by
    rw [← hFac, Scheme.Hom.ker_comp, m.ker_eq_bot, Scheme.IdealSheafData.map_bot]
  have hKer' : i.ker = k.imageι.ker :=
    hKer.trans (Scheme.IdealSheafData.ker_subschemeι k.ker).symm
  let _ : IsIso (IsClosedImmersion.lift i k.imageι hKer'.le) :=
    IsClosedImmersion.isIso_lift i k.imageι hKer'
  exact asIso (IsClosedImmersion.lift i k.imageι hKer'.le)

@[reassoc (attr := simp)]
theorem schematicImageProductIso_hom_comp {K : Type u} [Field K]
    (a : X' ⟶ Spec (CommRingCat.of K)) (b : Y' ⟶ Spec (CommRingCat.of K))
    (f : X ⟶ X') (g : Y ⟶ Y') [QuasiCompact f] [QuasiCompact g] :
    (schematicImageProductIso a b f g).hom ≫ schematicImageProductι a b f g =
      (pullback.map (f ≫ a) (g ≫ b) a b f g (𝟙 _) (by simp) (by simp)).imageι := by
  unfold schematicImageProductIso
  exact IsClosedImmersion.lift_fac _ _ _

end QtSelection.Geometry.HamiltonianFlow
