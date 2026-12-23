import QtSelection.Geometry.Canonical.CochainLinearDualExtBaseChange

/-!
# Resolution independence of flat base change for Ext
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian HomologicalComplex CochainComplex

namespace QtSelection.Geometry.Canonical

universe u v

/-- A map on degree-zero homology lifts to a cochain map from a
bounded-above projective complex when both complexes are concentrated. -/
theorem exists_boundedProjectiveCochainMap_of_homologyZero
    {C : Type u} [Category.{v} C] [Abelian C] (K L : CochainComplex C ℤ) (d : ℤ)
    [K.IsStrictlyLE d] [∀ i, Projective (K.X i)]
    [K.IsGE 0] [K.IsLE 0] [L.IsGE 0] [L.IsLE 0]
    (g : K.homology 0 ⟶ L.homology 0) :
    ∃ f : K ⟶ L, homologyMap f 0 = g := by
  let _ : HasDerivedCategory C := HasDerivedCategory.standard C
  let _ : K.IsKProjective := CochainComplex.isKProjective_of_projective K d
  let QF := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let D := DerivedCategory.Q (C := C)
  let J := DerivedCategory.Qh (C := C)
  let τ := DerivedCategory.quotientCompQhIso C
  let S := DerivedCategory.singleFunctor C 0
  let eK := derivedIsoSingleOfConcentrated K 0
  let eL := derivedIsoSingleOfConcentrated L 0
  let δ : D.obj K ⟶ D.obj L := eK.hom ≫ S.map g ≫ eL.inv
  obtain ⟨fH, hfH⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K (QF.obj L)).surjective
    (τ.hom.app K ≫ δ ≫ τ.inv.app L)
  obtain ⟨f, hf⟩ := QF.map_surjective fH
  have hfD : D.map f = δ := by
    apply (cancel_epi (τ.hom.app K)).mp
    have hτ : J.map (QF.map f) ≫ τ.hom.app L = τ.hom.app K ≫ D.map f := τ.hom.naturality f
    rw [← hτ, hf, hfH]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    exact congrArg (fun h : D.obj K ⟶ D.obj L ↦ τ.hom.app K ≫ h) (Category.comp_id δ)
  refine ⟨f, S.map_injective ?_⟩
  apply (cancel_epi eK.hom).mp
  rw [← derivedIsoSingleOfConcentrated_naturality K L 0 f, hfD]
  simp only [δ, Category.assoc]
  change eK.hom ≫ S.map g ≫ eL.inv ≫ eL.hom = eK.hom ≫ S.map g
  rw [eL.inv_hom_id]
  exact congrArg (fun h ↦ eK.hom ≫ h) (Category.comp_id (S.map g))

section BaseChange

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]

/-- The flat extension of Ext is independent of the finite projective
cochain resolution and its homology identification. -/
theorem extDualFlatBaseChangeIso_independent
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) (dK dL : ℤ)
    [K.IsStrictlyLE dK] [K.IsGE 0] [K.IsLE 0]
    [L.IsStrictlyLE dL] [L.IsGE 0] [L.IsLE 0]
    [∀ i : ℤ, Module.Finite R (K.X i)] [∀ i : ℤ, Module.Projective R (K.X i)]
    [∀ i : ℤ, Module.Finite R (L.X i)] [∀ i : ℤ, Module.Projective R (L.X i)]
    (M : ModuleCat.{u} R) (n : ℕ) (hK : K.homology 0 ≅ M) (hL : L.homology 0 ≅ M) :
    extDualFlatBaseChangeIso R S K dK M n hK = extDualFlatBaseChangeIso R S L dL M n hL := by
  let _ (i : ℤ) : Projective (K.X i) := ModuleCat.projective_of_categoryTheory_projective _
  obtain ⟨f, hf⟩ := exists_boundedProjectiveCochainMap_of_homologyZero K L dK (hK.hom ≫ hL.inv)
  have h₀ : homologyMap f 0 ≫ hL.hom = hK.hom ≫ 𝟙 M := by
    rw [hf, Category.assoc, hL.inv_hom_id]
  let E := ModuleCat.extendScalars (algebraMap R S)
  let fR := ModuleCat.ofHom (Ext.precompOfLinear (Ext.mk₀ (𝟙 M)) R (ModuleCat.of R R) (zero_add n))
  let fS := ModuleCat.ofHom (Ext.precompOfLinear (Ext.mk₀ (E.map (𝟙 M))) S (ModuleCat.of S S) (zero_add n))
  have hR : fR = 𝟙 _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Ext.mk₀_id_comp x
  have hS : fS = 𝟙 _ := by
    dsimp only [fS]
    rw [E.map_id]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Ext.mk₀_id_comp x
  apply Iso.ext
  have h := extDualFlatBaseChangeIso_naturality R S K L dK dL M M n hK hL f (𝟙 M) h₀
  change E.map fR ≫ _ = _ ≫ fS at h
  rw [hR, hS, E.map_id, Category.id_comp, Category.comp_id] at h
  exact h

end BaseChange

end QtSelection.Geometry.Canonical
