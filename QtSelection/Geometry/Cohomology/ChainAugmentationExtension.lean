module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# An augmented chain resolution in nonpositive integral cochain degrees
-/

noncomputable section

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace QtSelection.Geometry.Cohomology

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

local notation "e" => ComplexShape.embeddingUpIntLE 0
local notation "sourceSingle" => ChainComplex.single₀ C
local notation "targetSingle" => single C (ComplexShape.up ℤ) 0

theorem embeddingUpIntLEZero_at_zero : (e).f 0 = 0 := by simp

/-- The single complex in degree zero remains a single complex after
embedding the chain degrees as nonpositive cochain degrees. -/
def extendedNonpositiveSingleIso (F : C) :
    ((sourceSingle).obj F).extend e ≅ (targetSingle).obj F :=
  extendSingleIso e F (0 : ℕ) (0 : ℤ) embeddingUpIntLEZero_at_zero

private theorem extendedNonpositiveSingleIso_naturality {F F' : C} (m : F ⟶ F') :
    extendMap ((sourceSingle).map m) e ≫ (extendedNonpositiveSingleIso F').hom =
      (extendedNonpositiveSingleIso F).hom ≫ (targetSingle).map m := by
  apply to_single_hom_ext
  simp only [comp_f, extendedNonpositiveSingleIso,
    extendMap_f _ _ embeddingUpIntLEZero_at_zero, extendSingleIso_hom_f,
    single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]

variable {K K' : ChainComplex C ℕ} {F F' : C}

/-- The extension of an augmented chain complex sends its augmentation to
the target object in integral degree zero. -/
def extendNonpositiveCochainAugmentation (a : K ⟶ (sourceSingle).obj F) :
    K.extend e ⟶ (targetSingle).obj F :=
  extendMap a e ≫ (extendedNonpositiveSingleIso F).hom

@[reassoc]
theorem extendNonpositiveCochainAugmentation_f_zero (a : K ⟶ (sourceSingle).obj F) :
    (extendNonpositiveCochainAugmentation a).f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 F).hom =
      (K.extendXIso e (i := 0) embeddingUpIntLEZero_at_zero).hom ≫ a.f 0 ≫
        (singleObjXSelf (ComplexShape.down ℕ) 0 F).hom := by
  simp only [extendNonpositiveCochainAugmentation, extendedNonpositiveSingleIso, comp_f,
    extendMap_f a e embeddingUpIntLEZero_at_zero, extendSingleIso_hom_f, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

instance extendNonpositiveCochainAugmentation_quasiIso (a : K ⟶ (sourceSingle).obj F) [QuasiIso a] :
    QuasiIso (extendNonpositiveCochainAugmentation a) := by
  have : QuasiIso (extendMap a e) := (quasiIso_extendMap_iff a e).mpr inferInstance
  unfold extendNonpositiveCochainAugmentation
  infer_instance

/-- An augmentation square extends to the corresponding square of
integral cochain complexes. -/
theorem extendNonpositiveCochainAugmentation_naturality
    (a : K ⟶ (sourceSingle).obj F) (a' : K' ⟶ (sourceSingle).obj F')
    (f : K ⟶ K') (m : F ⟶ F') (h : f ≫ a' = a ≫ (sourceSingle).map m) :
    extendMap f e ≫ extendNonpositiveCochainAugmentation a' =
      extendNonpositiveCochainAugmentation a ≫ (targetSingle).map m := by
  simp only [extendNonpositiveCochainAugmentation, ← Category.assoc, ← extendMap_comp, h]
  rw [extendMap_comp, Category.assoc, extendedNonpositiveSingleIso_naturality, Category.assoc]

/-- The degree-zero cohomology identification is induced by the extended
augmentation itself. -/
def extendNonpositiveAugmentationHomologyZeroIso (a : K ⟶ (sourceSingle).obj F) [QuasiIso a] :
    (K.extend e).homology 0 ≅ F :=
  asIso (homologyMap (extendNonpositiveCochainAugmentation a) 0) ≪≫
    singleObjHomologySelfIso (ComplexShape.up ℤ) 0 F

/-- All other cohomology objects vanish for the extended resolution. -/
theorem isZero_extendNonpositiveAugmentationHomology (a : K ⟶ (sourceSingle).obj F) [QuasiIso a]
    (p : ℤ) (hp : p ≠ 0) : IsZero ((K.extend e).homology p) :=
  (isZero_single_obj_homology (ComplexShape.up ℤ) 0 F p hp).of_iso
    (asIso (homologyMap (extendNonpositiveCochainAugmentation a) p))

@[reassoc]
theorem extendNonpositiveAugmentationHomologyZeroIso_naturality
    (a : K ⟶ (sourceSingle).obj F) (a' : K' ⟶ (sourceSingle).obj F') [QuasiIso a] [QuasiIso a']
    (f : K ⟶ K') (m : F ⟶ F') (h : f ≫ a' = a ≫ (sourceSingle).map m) :
    homologyMap (extendMap f e) 0 ≫ (extendNonpositiveAugmentationHomologyZeroIso a').hom =
      (extendNonpositiveAugmentationHomologyZeroIso a).hom ≫ m := by
  simp only [extendNonpositiveAugmentationHomologyZeroIso, Iso.trans_hom, asIso_hom, Category.assoc]
  rw [← homologyMap_comp_assoc, extendNonpositiveCochainAugmentation_naturality a a' f m h,
    homologyMap_comp_assoc, singleObjHomologySelfIso_hom_naturality]

end QtSelection.Geometry.Cohomology
