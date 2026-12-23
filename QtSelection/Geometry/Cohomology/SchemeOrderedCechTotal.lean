import QtSelection.Geometry.Cohomology.SchemeLinearCechDerived
import QtSelection.Geometry.Cohomology.BoundedBicomplexComparison
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# Ordered Čech totals of complexes of scheme modules

A finite ordered cover gives a bounded vertical Čech cochain complex.
Applying this functor to an actual complex of sheaves gives its Čech
bicomplex and its total over the affine base ring.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open QtSelection.Geometry.Cohomology.IncreasingCech

namespace QtSelection.Geometry.Cohomology

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
  {ι : Type u} [LinearOrder ι] (U : ι → X.Opens)

local notation "c" => ComplexShape.up ℤ
local notation "e" => ComplexShape.embeddingUpIntGE 0

/-- A sheaf's Čech cochains over the actual affine base. -/
def orderedSchemeCechFunctor : X.Modules ⥤ CochainComplex (ModuleCat.{u} R) ℕ :=
  schemeModuleSectionFunctor f ⋙ IncreasingCech.complexFunctor U

instance orderedSchemeCechFunctor_additive : (orderedSchemeCechFunctor f U).Additive := by
  unfold orderedSchemeCechFunctor
  infer_instance

/-- View the nonnegative ordered Čech cochains as an integer-indexed complex. -/
def orderedSchemeCechIntFunctor : X.Modules ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  orderedSchemeCechFunctor f U ⋙ (e).extendFunctor _

instance orderedSchemeCechIntFunctor_additive : (orderedSchemeCechIntFunctor f U).Additive := by
  unfold orderedSchemeCechIntFunctor
  infer_instance

/-- The bicomplex of Čech cochains of a complex of actual sheaves. -/
def orderedSchemeCechBicomplex (K : CochainComplex X.Modules ℤ) :
    HomologicalComplex₂ (ModuleCat.{u} R) c c :=
  ((orderedSchemeCechIntFunctor f U).mapHomologicalComplex c).obj K

/-- The total Čech complex over the affine base. -/
def orderedSchemeCechTotal (K : CochainComplex X.Modules ℤ) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  (orderedSchemeCechBicomplex f U K).total c

/-- A zero term of the original complex gives a zero column in its Čech bicomplex. -/
theorem orderedSchemeCechBicomplex_isZero_of_isZero (K : CochainComplex X.Modules ℤ)
    (p q : ℤ) (h : IsZero (K.X p)) :
    IsZero (((orderedSchemeCechBicomplex f U K).X p).X q) :=
  ((orderedSchemeCechIntFunctor f U) ⋙ HomologicalComplex.eval _ c q).map_isZero h

/-- Extension by zero preserves the actual ordered Čech cohomology. -/
def orderedSchemeCechIntHomologyIso (M : X.Modules) (q : ℕ) :
    ((orderedSchemeCechIntFunctor f U).obj M).homology (q : ℤ) ≅
      ((orderedSchemeCechFunctor f U).obj M).homology q := by
  exact ((orderedSchemeCechFunctor f U).obj M).extendHomologyIso (e)
    (by simp [ComplexShape.embeddingUpIntGE])

/-- A finite cover has no strictly increasing Čech terms beyond its last
intersection. -/
theorem orderedSchemeCechFunctor_isZero_X [Fintype ι] (M : X.Modules)
    (q : ℕ) (hq : Fintype.card ι ≤ q) :
    IsZero (((orderedSchemeCechFunctor f U).obj M).X q) := by
  rw [IsZero.iff_id_eq_zero]
  apply Limits.Pi.hom_ext
  intro s
  have hh := Fintype.card_le_of_injective s.val s.property.injective
  rw [Fintype.card_fin] at hh
  omega

end QtSelection.Geometry.Cohomology
