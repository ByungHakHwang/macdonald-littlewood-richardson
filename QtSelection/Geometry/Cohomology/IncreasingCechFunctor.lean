import QtSelection.Geometry.Cohomology.IncreasingCech
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Functoriality of Čech cochains indexed by increasing tuples

A morphism of presheaves induces a map on increasing Čech cochains. Its
component on each intersection is the given presheaf morphism there.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.CategoryTheory.CechComplex

namespace QtSelection.Geometry.Cohomology.IncreasingCech

universe u v a w t

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  {A : Type a} [Category.{w} A] [HasProducts.{t} A]
  {ι : Type t} [Preorder ι] (U : ι → C)

section Functoriality

variable [Preadditive A] {P Q : Cᵒᵖ ⥤ A}

/-- A presheaf morphism acts separately on the increasing intersections. -/
def mapDegree (f : P ⟶ Q) (n : ℕ) : term U P n ⟶ term U Q n :=
  Limits.Pi.map fun x : Index ι n ↦ f.app (op (inter U x.val))

omit [Preadditive A] in
@[reassoc (attr := simp)]
theorem mapDegree_projection (f : P ⟶ Q) (n : ℕ) (x : Index ι n) :
    mapDegree U f n ≫ projection U Q x = projection U P x ≫ f.app (op (inter U x.val)) :=
  Pi.map_π _ _

/-- Naturality of the face restrictions makes the degreewise map a cochain map. -/
theorem mapDegree_comm (f : P ⟶ Q) (n : ℕ) :
    mapDegree U f n ≫ differential U Q n = differential U P n ≫ mapDegree U f (n + 1) := by
  apply Pi.hom_ext
  intro x
  change (mapDegree U f n ≫ differential U Q n) ≫ projection U Q x =
    (differential U P n ≫ mapDegree U f (n + 1)) ≫ projection U Q x
  simp only [Category.assoc, differential_projection, Preadditive.comp_sum,
    Preadditive.comp_zsmul, mapDegree_projection, differential_projection_assoc,
    Preadditive.sum_comp, Preadditive.zsmul_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [mapDegree_projection_assoc]
  let g : op (inter U (omitAt x i).val) ⟶ op (inter U x.val) :=
    (interMap U x.val i.succAbove).op
  change ((-1 : ℤ) ^ (i : ℕ)) • (projection U P (omitAt x i) ≫
      f.app _ ≫ Q.map g) =
    ((-1 : ℤ) ^ (i : ℕ)) • (projection U P (omitAt x i) ≫ P.map g ≫ f.app _)
  rw [f.naturality]

/-- A morphism of presheaves induces a morphism of increasing Čech complexes. -/
def map (f : P ⟶ Q) : complex U P ⟶ complex U Q :=
  CochainComplex.ofHom (mapDegree U f) fun n ↦ by
    simpa only [complex, CochainComplex.of_d] using mapDegree_comm U f n

@[simp]
theorem map_f (f : P ⟶ Q) (n : ℕ) : (map U f).f n = mapDegree U f n := rfl

/-- The increasing Čech complex, functorially in its section presheaf. -/
def complexFunctor : (Cᵒᵖ ⥤ A) ⥤ CochainComplex A ℕ where
  obj P := complex U P
  map f := map U f
  map_id P := by
    ext n : 1
    apply Pi.hom_ext
    intro x
    change mapDegree U (𝟙 P) n ≫ projection U P x = 𝟙 _ ≫ projection U P x
    simp
  map_comp {P Q T} f g := by
    ext n : 1
    apply Pi.hom_ext
    intro x
    change mapDegree U (f ≫ g) n ≫ projection U T x =
      (mapDegree U f n ≫ mapDegree U g n) ≫ projection U T x
    simp

instance complexFunctor_additive : (complexFunctor (A := A) U).Additive where
  map_add {P Q f g} := by
    ext n : 1
    apply Pi.hom_ext
    intro x
    change mapDegree U (f + g) n ≫ projection U Q x =
      (mapDegree U f n + mapDegree U g n) ≫ projection U Q x
    simp only [mapDegree_projection, Preadditive.add_comp, NatTrans.app_add,
      Preadditive.comp_add]

end Functoriality

section ShortExact

omit [HasProducts A] in
private theorem functor_shortExact_of_app {J : Type*} [Category* J] [Abelian A]
    (S : ShortComplex (J ⥤ A))
    (hS : ∀ i, (S.map ((evaluation J A).obj i)).ShortExact) : S.ShortExact where
  mono_f := (NatTrans.mono_iff_mono_app S.f).2 fun i ↦ (hS i).mono_f
  epi_g := (NatTrans.epi_iff_epi_app S.g).2 fun i ↦ (hS i).epi_g
  exact := by
    rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
    apply NatTrans.ext
    funext i
    have hzero : IsZero ((S.map ((evaluation J A).obj i)).homology) :=
      (ShortComplex.exact_iff_isZero_homology _).mp (hS i).exact
    exact (hzero.of_iso (S.mapHomologyIso ((evaluation J A).obj i)).symm).eq_of_src _ _

/-- Evaluate a presheaf at the increasing intersections in one cochain degree. -/
private def intersectionEvaluation (n : ℕ) : (Cᵒᵖ ⥤ A) ⥤ (Discrete (Index ι n) ⥤ A) :=
  (Functor.whiskeringLeft (Discrete (Index ι n)) Cᵒᵖ A).obj
    (Discrete.functor fun x : Index ι n ↦ op (inter U x.val))

private instance intersectionEvaluation_additive [Preadditive A] (n : ℕ) :
    (intersectionEvaluation (A := A) U n).Additive where
  map_add := rfl

variable [Abelian A] [AB4StarOfSize.{t} A]

/-- Short exactness on each increasing intersection gives a short exact sequence of Čech
complexes in a category with exact products. -/
theorem shortExact_map_complexFunctor (S : ShortComplex (Cᵒᵖ ⥤ A))
    (hS : ∀ (n : ℕ) (x : Index ι n),
      (S.map ((evaluation Cᵒᵖ A).obj (op (inter U x.val)))).ShortExact) :
    (S.map (complexFunctor U)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let E := intersectionEvaluation (A := A) U n
  have hE : (S.map E).ShortExact :=
    functor_shortExact_of_app _ fun x ↦ hS n x.as
  let L : (Discrete (Index ι n) ⥤ A) ⥤ A := lim
  let d (P : Cᵒᵖ ⥤ A) :
      Discrete.functor (fun x : Index ι n ↦ P.obj (op (inter U x.val))) ≅ E.obj P :=
    Discrete.natIso fun _ ↦ Iso.refl _
  let I (P : Cᵒᵖ ⥤ A) : term U P n ≅ limit (E.obj P) := HasLimit.isoOfNatIso (d P)
  have hI (P : Cᵒᵖ ⥤ A) (x : Index ι n) :
      (I P).hom ≫ limit.π (E.obj P) (.mk x) = projection U P x := by
    change (HasLimit.isoOfNatIso (d P)).hom ≫ limit.π _ (.mk x) = _
    rw [HasLimit.isoOfNatIso_hom_π]
    change projection U P x ≫ 𝟙 _ = _
    simp
  have e : complexFunctor U ⋙ HomologicalComplex.eval A (.up ℕ) n ≅ E ⋙ L :=
    NatIso.ofComponents I fun {P Q} f ↦ by
      apply limit.hom_ext
      rintro ⟨x⟩
      change (mapDegree U f n ≫ (I Q).hom) ≫ limit.π (E.obj Q) (.mk x) =
        ((I P).hom ≫ limMap (E.map f)) ≫ limit.π (E.obj Q) (.mk x)
      simp only [Category.assoc, hI, limMap_π]
      rw [← Category.assoc, hI]
      exact mapDegree_projection U f n x
  exact ShortComplex.shortExact_of_iso (S.mapNatIso e.symm) (hE.map_of_exact L)

end ShortExact

end QtSelection.Geometry.Cohomology.IncreasingCech
