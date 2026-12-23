import QtSelection.Geometry.Character.ClosedImmersionStalkComparison
import Mathlib.AlgebraicGeometry.Stalk

/-!
# The canonical affine germ and the ideal of a closed immersion
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace QtSelection.Geometry

set_option backward.isDefEq.respectTransparency false

variable {R : CommRingCat.{u}} {Y : Scheme.{u}}
variable (a : Spec R ⟶ Y) [IsOpenImmersion a]
variable (p : PrimeSpectrum R)

local notation "T" => CommRingCat.of (Localization.AtPrime p.asIdeal)
local notation "l" => CommRingCat.ofHom (algebraMap R (Localization.AtPrime p.asIdeal))

/-- The canonical comparison of a chart stalk and the base localization. -/
def affineChartStalkIso : Y.presheaf.stalk (a p) ≅ T :=
  letI : IsIso (a.stalkMap p) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion a›).2 p
  asIso (a.stalkMap p) ≪≫ Spec.stalkIso R p

/-- The inverse comparison sends the localization map to the intrinsic
germ map from the affine chart. -/
theorem affineChartStalkIso_inv_germ :
    Spec.map (l ≫ (affineChartStalkIso a p).inv) ≫ a = Y.fromSpecStalk (a p) := by
  let e := affineChartStalkIso a p
  have he : l ≫ e.inv ≫ e.hom = l := by rw [Iso.inv_hom_id, Category.comp_id]
  have hl : l ≫ (Spec.stalkIso R p).inv = StructureSheaf.toStalk R p := by
    apply (cancel_mono (Spec.stalkIso R p).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply CommRingCat.hom_ext
    ext r
    exact ((StructureSheaf.stalkIso R p).symm.commutes r).symm
  have hc : Spec.map (a.stalkMap p) ≫ Y.fromSpecStalk (a p) =
      (Spec R).fromSpecStalk p ≫ a := Scheme.SpecMap_stalkMap_fromSpecStalk a
  apply (cancel_epi (Spec.map e.hom)).mp
  change Spec.map e.hom ≫ Spec.map (l ≫ e.inv) ≫ a = _
  rw [← Spec.map_comp_assoc, Category.assoc, he]
  change Spec.map l ≫ a = Spec.map (a.stalkMap p ≫ (Spec.stalkIso R p).hom) ≫ _
  rw [Spec.map_comp_assoc, hc, Spec.fromSpecStalk_eq', ← Spec.map_comp_assoc,
    ← hl, Category.assoc, Iso.inv_hom_id, Category.comp_id]

section Closed

variable (I : Ideal R)
variable {X : Scheme.{u}} (j : X ⟶ Y)
variable (b : Spec (CommRingCat.of (R ⧸ I)) ⟶ X) [IsOpenImmersion b]
variable (hb : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ a = b ≫ j)
variable (q : PrimeSpectrum (R ⧸ I))

local notation "f" => Ideal.Quotient.mkₐ R I
local notation "p₀" => PrimeSpectrum.comap (Ideal.Quotient.mk I) q
local notation "T₀" => Localization.AtPrime (PrimeSpectrum.asIdeal p₀)

omit [IsOpenImmersion a] [IsOpenImmersion b] in
include hb in
private theorem closedChart_point : a p₀ = j (b q) :=
  congrArg (fun g : Spec (CommRingCat.of (R ⧸ I)) ⟶ Y ↦ g q) hb

include hb in
/-- The actual ambient stalk, written in an affine chart of a closed
immersion. The equality of chart points comes from the immersion square. -/
def closedChartAmbientStalkIso :
    Y.presheaf.stalk (j (b q)) ≅ CommRingCat.of T₀ :=
  Y.presheaf.stalkCongr (.of_eq (closedChart_point a I j b hb q).symm) ≪≫
    affineChartStalkIso a p₀

omit [IsOpenImmersion b] in
/-- The affine germ obtained from a chart of the closed subscheme is
the original ambient germ. -/
theorem closedChartAmbientStalkIso_inv_germ :
    Spec.map (CommRingCat.ofHom (algebraMap R T₀) ≫
      (closedChartAmbientStalkIso a I j b hb q).inv) ≫ a = Y.fromSpecStalk (j (b q)) := by
  let u := Y.presheaf.stalkCongr (.of_eq (closedChart_point a I j b hb q).symm)
  let e := affineChartStalkIso a p₀
  change Spec.map (CommRingCat.ofHom (algebraMap R T₀) ≫ e.inv ≫ u.inv) ≫ a = _
  rw [← Category.assoc, Spec.map_comp_assoc, affineChartStalkIso_inv_germ]
  change Spec.map (Y.presheaf.stalkSpecializes (.of_eq (closedChart_point a I j b hb q).symm)) ≫
    Y.fromSpecStalk (a p₀) = _
  exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk _

/-- Under the canonical localization comparison, the actual stalk kernel
is the extension of the actual affine graph ideal. -/
theorem closedChartAmbientStalkIso_map_ker :
    (RingHom.ker (j.stalkMap (b q)).hom).map
      (closedChartAmbientStalkIso a I j b hb q).hom.hom =
      I.map (algebraMap R T₀) := by
  let s := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let u := Y.presheaf.stalkCongr (.of_eq (closedChart_point a I j b hb q).symm)
  let eY := closedChartAmbientStalkIso a I j b hb q
  let : IsIso (b.stalkMap q) := (IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion b›).2 q
  let eX := asIso (b.stalkMap q) ≪≫ Spec.stalkIso (CommRingCat.of (R ⧸ I)) q
  let m := closedImmersionLocalAlgHom (f) q.asIdeal
  have hl : (Spec.stalkIso R p₀).hom ≫ CommRingCat.ofHom m.toRingHom =
      (Spec.map s).stalkMap q ≫ (Spec.stalkIso (CommRingCat.of (R ⧸ I)) q).hom := by
    have hl' : (Spec.stalkIso R p₀).hom ≫ CommRingCat.ofHom m.toRingHom ≫
        (Spec.stalkIso (CommRingCat.of (R ⧸ I)) q).inv = (Spec.map s).stalkMap q :=
      Scheme.localRingHom_comp_stalkIso s q
    rw [← hl']
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hsq : u.hom ≫ (Spec.map s ≫ a).stalkMap q = (b ≫ j).stalkMap q := by
    rw [Scheme.Hom.stalkMap_congr_hom _ _ hb, ← Category.assoc]
    have hcomp : u.hom ≫ (Y.presheaf.stalkCongr (.of_eq (closedChart_point a I j b hb q))).hom =
        𝟙 (Y.presheaf.stalk (j (b q))) := by
      simp only [u, TopCat.Presheaf.stalkCongr_hom,
        TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl]
    rw [hcomp, Category.id_comp]
  have hMap : eY.hom ≫ CommRingCat.ofHom m.toRingHom = j.stalkMap (b q) ≫ eX.hom := by
    simp only [eY, eX, closedChartAmbientStalkIso, affineChartStalkIso, Iso.trans_hom, asIso_hom,
      Category.assoc, hl]
    change u.hom ≫ a.stalkMap ((Spec.map s) q) ≫ (Spec.map s).stalkMap q ≫
      (Spec.stalkIso (CommRingCat.of (R ⧸ I)) q).hom = _
    simpa only [Scheme.Hom.stalkMap_comp, Category.assoc] using
      congrArg (· ≫ (Spec.stalkIso (CommRingCat.of (R ⧸ I)) q).hom) hsq
  have hKer := closedImmersionLocalAlgHom_ker (f) q.asIdeal Ideal.Quotient.mk_surjective
  change RingHom.ker m.toRingHom = (RingHom.ker (Ideal.Quotient.mk I)).map (algebraMap R T₀) at hKer
  rw [Ideal.mk_ker] at hKer
  have hConj : m.toRingHom.comp eY.hom.hom = eX.hom.hom.comp (j.stalkMap (b q)).hom :=
    congrArg CommRingCat.Hom.hom hMap
  have hk : (RingHom.ker m.toRingHom).comap eY.hom.hom = RingHom.ker (j.stalkMap (b q)).hom := by
    rw [RingHom.comap_ker, hConj]
    exact RingHom.ker_equiv_comp _ eX.commRingCatIsoToRingEquiv
  change (RingHom.ker (j.stalkMap (b q)).hom).map eY.hom.hom = _
  have hs : Function.Surjective eY.hom.hom := eY.commRingCatIsoToRingEquiv.surjective
  calc
    _ = ((RingHom.ker m.toRingHom).comap eY.hom.hom).map eY.hom.hom := by rw [hk]
    _ = _ := (Ideal.map_comap_of_surjective eY.hom.hom hs _).trans hKer

end Closed

end QtSelection.Geometry
