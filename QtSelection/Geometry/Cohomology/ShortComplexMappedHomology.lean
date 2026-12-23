import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Homology comparisons for functors on short complexes
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Cohomology

section Naturality

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

set_option backward.isDefEq.respectTransparency false in
/-- Homology comparison commutes with a natural transformation between
functors preserving the chosen left homology. -/
@[reassoc]
theorem shortComplexMapHomologyIso_natTrans (S : ShortComplex C) (η : F ⟶ G)
    [F.PreservesLeftHomologyOf S] [G.PreservesLeftHomologyOf S] :
    ShortComplex.homologyMap (S.mapNatTrans η) ≫ (S.mapHomologyIso G).hom =
      (S.mapHomologyIso F).hom ≫ η.app S.homology := by
  let z := S.homologyData.left
  let γ : ShortComplex.LeftHomologyMapData (S.mapNatTrans η) (z.map F) (z.map G) :=
    { φK := η.app z.K
      φH := η.app z.H
      commi := (η.naturality z.i).symm
      commf' := by
        rw [ShortComplex.LeftHomologyData.map_f', ShortComplex.LeftHomologyData.map_f']
        exact η.naturality z.f'
      commπ := η.naturality z.π }
  exact γ.homologyMap_comm

end Naturality

section Composition

variable {C D E : Type*} [Category C] [Category D] [Category E]
  [Abelian C] [Abelian D] [Abelian E]
  (F : C ⥤ D) (G : D ⥤ E) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem mappedHomology_π (S : ShortComplex C) [F.PreservesLeftHomologyOf S] :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  let L := S.homologyData.left
  have hId : L.homologyIso.inv = 𝟙 L.H := by
    change ShortComplex.leftHomologyMap' (𝟙 S) L S.leftHomologyData ≫
      ShortComplex.leftHomologyMap' (𝟙 S) S.leftHomologyData L = _
    rw [← ShortComplex.leftHomologyMap'_comp, Category.id_comp, ShortComplex.leftHomologyMap'_id]
  have hπ : L.cyclesIso.inv ≫ S.homologyπ = L.π := by
    rw [← L.π_comp_homologyIso_inv, hId, Category.comp_id]
  rw [L.mapCyclesIso_eq F]
  change (S.map F).homologyπ ≫ (L.map F).homologyIso.hom =
    ((L.map F).cyclesIso.hom ≫ F.map L.cyclesIso.inv) ≫ F.map S.homologyπ
  rw [(L.map F).homologyπ_comp_homologyIso_hom, Category.assoc, ← F.map_comp, hπ]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The homology comparison for a composite is the composition of the
homology comparisons for its two functors. -/
theorem shortComplexMapHomologyIso_comp (S : ShortComplex C)
    [F.PreservesLeftHomologyOf S] [G.PreservesLeftHomologyOf (S.map F)]
    [(F ⋙ G).PreservesLeftHomologyOf S] :
    S.mapHomologyIso (F ⋙ G) = (S.map F).mapHomologyIso G ≪≫ G.mapIso (S.mapHomologyIso F) := by
  let a := S.mapCyclesIso (F ⋙ G)
  let b := (S.map F).mapCyclesIso G
  let c := S.mapCyclesIso F
  have ha : a.hom ≫ G.map (F.map S.iCycles) = ((S.map F).map G).iCycles :=
    S.mapCyclesIso_hom_iCycles (F ⋙ G)
  have ha' : G.map (F.map S.iCycles) = a.inv ≫ ((S.map F).map G).iCycles := by
    rw [← ha, a.inv_hom_id_assoc]
  have : Mono (G.map (F.map S.iCycles)) := ha'.symm ▸ inferInstance
  have hb : b.hom ≫ G.map c.hom = a.hom := by
    apply (cancel_mono (G.map (F.map S.iCycles))).mp
    rw [ha, Category.assoc, ← G.map_comp, S.mapCyclesIso_hom_iCycles, (S.map F).mapCyclesIso_hom_iCycles]
  apply Iso.ext
  apply (cancel_epi (((S.map F).map G).homologyπ)).mp
  change ((S.map F).map G).homologyπ ≫ (S.mapHomologyIso (F ⋙ G)).hom =
    ((S.map F).map G).homologyπ ≫ ((S.map F).mapHomologyIso G).hom ≫ G.map (S.mapHomologyIso F).hom
  rw [mappedHomology_π_assoc, ← G.map_comp, mappedHomology_π, G.map_comp, ← Category.assoc]
  change ((S.map F).map G).homologyπ ≫ (S.mapHomologyIso (F ⋙ G)).hom =
    (b.hom ≫ G.map c.hom) ≫ G.map (F.map S.homologyπ)
  rw [hb]
  exact mappedHomology_π (F ⋙ G) S

end Composition

end QtSelection.Geometry.Cohomology
