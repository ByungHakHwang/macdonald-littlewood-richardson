import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# Lower cohomological bounds for bounded-below derived functors

An object with cohomology zero below `m` has an injective resolution
starting in degree `m`. Its right derived image has the same lower bound.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Cohomology

universe v u w t

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{t} D]
  [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- Right deriving an additive functor preserves lower cohomological
bounds. -/
theorem rightDerivedFunctorPlus_isGE (F : C ⥤ D) [F.Additive]
    (K : DerivedCategory.Plus C) (m : ℤ) [K.IsGE m] :
    (F.rightDerivedFunctorPlus.obj K).IsGE m := by
  obtain ⟨L, hL, ⟨e⟩⟩ := K.exists_injective_nonempty_iso m
  let L' := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  let M := F.mapCochainComplexPlus.obj L'
  have e' : DerivedCategory.Plus.Q.obj M ≅ F.rightDerivedFunctorPlus.obj K :=
    asIso (F.rightDerivedFunctorPlusUnit.app L') ≪≫ F.rightDerivedFunctorPlus.mapIso e
  have : M.obj.IsStrictlyGE m := by
    constructor
    intro i hi
    change IsZero (F.obj ((InjectiveObject.ι C).obj (L.obj.X i)))
    exact F.map_isZero ((InjectiveObject.ι C).map_isZero (hL.isZero i hi))
  apply (DerivedCategory.Plus.isGE_ι_obj_iff _ m).1
  have : (DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj M)).IsGE m := by
    change (DerivedCategory.Q.obj M.obj).IsGE m
    infer_instance
  exact DerivedCategory.TStructure.t.isGE_of_iso (DerivedCategory.Plus.ι.mapIso e') m

end QtSelection.Geometry.Cohomology
