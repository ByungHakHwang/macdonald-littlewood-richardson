import QtSelection.Upstream.Stacks.FlatSchemeTheoreticImage
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Schematic closures of graphs under base change

Schematic images model the closures of the disjoint-union graphs.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace QtSelection.Geometry

/-- The schematic image of a flat pullback is the pullback of the original schematic image. -/
def schematicImagePullbackIso {X Y U : Scheme.{u}} (f : X ⟶ Y) (g : U ⟶ Y)
    [Flat f] [QuasiCompact g] :
    (pullback.snd g f).image ≅ pullback f g.imageι :=
  eqToIso (congrArg Scheme.IdealSheafData.subscheme (ker_pullback_snd_eq_comap f g)) ≪≫
    g.ker.comapIso f

/-- The image/pullback isomorphism intertwines the two closed embeddings. -/
@[reassoc (attr := simp)]
theorem schematicImagePullbackIso_hom_fst {X Y U : Scheme.{u}} (f : X ⟶ Y) (g : U ⟶ Y)
    [Flat f] [QuasiCompact g] :
    (schematicImagePullbackIso f g).hom ≫ pullback.fst f g.imageι =
      (pullback.snd g f).imageι := by
  have transport (I J : X.IdealSheafData) (h : I = J) :
      (eqToIso (congrArg Scheme.IdealSheafData.subscheme h)).hom ≫ J.subschemeι =
        I.subschemeι := by
    subst J
    simp
  simpa only [schematicImagePullbackIso, Iso.trans_hom, Category.assoc,
    Scheme.IdealSheafData.comapIso_hom_fst]
    using transport _ _ (ker_pullback_snd_eq_comap f g)

/-- Flat base change transports the image ideal through a chosen cartesian square. -/
theorem kernelOfFlatPullback {X Y U V : Scheme.{u}} {f : X ⟶ Y} {g : U ⟶ Y}
    {a : V ⟶ U} {b : V ⟶ X} (h : IsPullback a b g f) [Flat f] [QuasiCompact g] :
    b.ker = g.ker.comap f := by
  rw [← h.isoPullback_hom_snd, Scheme.Hom.ker_comp_of_isIso]
  exact ker_pullback_snd_eq_comap f g

/-- A pair of compatible automorphisms of a graph and its ambient space preserves its image
ideal. This applies over an infinitesimal base after the flat pullback. -/
theorem schematicImageInvariant {X U : Scheme.{u}} (g : U ⟶ X) [QuasiCompact g]
    (a : U ≅ U) (f : X ≅ X) (h : a.hom ≫ g = g ≫ f.hom) :
    g.ker.comap f.hom = g.ker :=
  (kernelOfFlatPullback (IsPullback.of_horiz_isIso ⟨h⟩)).symm

/-- Equality of two maps to a separated scheme on the graph extends to its
scheme-theoretic image. -/
theorem schematicImage_equalizes {U X Y : Scheme.{u}} [Y.IsSeparated]
    (f : U ⟶ X) (a b : X ⟶ Y) (h : f ≫ a = f ≫ b) :
    f.imageι ≫ a = f.imageι ≫ b := by
  let i := equalizer.ι a b
  let j := equalizer.lift f h
  have hKer : i.ker ≤ f.ker := by
    simpa only [i, j, equalizer.lift_ι] using j.le_ker_comp i
  have hInv : inv i.toImage ≫ i = i.imageι := by
    calc
      _ = inv i.toImage ≫ i.toImage ≫ i.imageι :=
        congrArg (fun a ↦ inv i.toImage ≫ a) i.toImage_imageι.symm
      _ = _ := IsIso.inv_hom_id_assoc _ _
  let g := Scheme.IdealSheafData.inclusion hKer ≫ inv i.toImage
  have hg : g ≫ i = f.imageι := by
    unfold g
    rw [Category.assoc, hInv, Scheme.IdealSheafData.inclusion_subschemeι]
  rw [← hg, Category.assoc, Category.assoc]
  exact congrArg (fun k ↦ g ≫ k) (equalizer.condition a b)

end QtSelection.Geometry
