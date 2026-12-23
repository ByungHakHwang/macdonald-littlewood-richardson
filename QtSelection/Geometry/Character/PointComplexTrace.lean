import QtSelection.Geometry.Character.ChainComplexEulerTrace
import QtSelection.Geometry.Character.KoszulRestriction

/-!
# Recovering point-field traces from a restricted chain complex
-/

noncomputable section

open CategoryTheory

namespace QtSelection.Geometry.Character

set_option quotPrecheck false
set_option hygiene false
local notation "res" => ModuleCat.restrictScalars (algebraMap R K)
local notation "ext" => ModuleCat.restrictScalars (algebraMap K R)
local notation "shape" => ComplexShape.down ℕ
set_option hygiene true

variable (R K : Type) [CommRing R] [Field K] [Algebra R K] [Algebra K R] [IsScalarTower K R K]

private def restrictPointRoundTrip : res ⋙ ext ≅ 𝟭 (ModuleCat K) :=
  (ModuleCat.restrictScalarsComp' (algebraMap K R) (algebraMap R K) (RingHom.id K)
    (RingHom.ext fun k ↦ by
      change k = algebraMap R K (algebraMap K R k)
      rw [← IsScalarTower.algebraMap_apply K R K, Algebra.algebraMap_self_apply])).symm ≪≫
        ModuleCat.restrictScalarsId' _ rfl

variable {C : ChainComplex (ModuleCat R) ℕ} {D : ChainComplex (ModuleCat K) ℕ}
variable (e : C ≅ ((ModuleCat.restrictScalars (algebraMap R K)).mapHomologicalComplex
  (ComplexShape.down ℕ)).obj D)

/-- A complex computing a point fibre over its ambient ring has the same
homology, viewed over the field, as the specialised chain complex. -/
def pointComplexHomologyIso (p : ℕ) : (ext).obj (C.homology p) ≅ D.homology p :=
  (ext).mapIso (HomologicalComplex.homologyMapIso e p) ≪≫
  (ext).mapIso (Koszul.restrictedHomologyIso R K D p) ≪≫
  (restrictPointRoundTrip R K).app (D.homology p)

theorem pointComplexHomologyIso_naturality (f : C ⟶ C) (g : D ⟶ D)
    (h : f ≫ e.hom = e.hom ≫ ((res).mapHomologicalComplex shape).map g) (p : ℕ) :
    (ext).map (HomologicalComplex.homologyMap f p) ≫ (pointComplexHomologyIso R K e p).hom =
      (pointComplexHomologyIso R K e p).hom ≫ HomologicalComplex.homologyMap g p := by
  let F := HomologicalComplex.homologyFunctor (ModuleCat R) shape p
  let r : F.obj (((res).mapHomologicalComplex shape).obj D) ≅ (res).obj (D.homology p) :=
    Koszul.restrictedHomologyIso R K D p
  let s := restrictPointRoundTrip R K
  let g' := HomologicalComplex.homologyMap g p
  have he : F.map f ≫ F.map e.hom = F.map e.hom ≫ F.map (((res).mapHomologicalComplex shape).map g) := by
    rw [← F.map_comp, ← F.map_comp, h]
  have hr : F.map (((res).mapHomologicalComplex shape).map g) ≫ r.hom = r.hom ≫ (res).map g' :=
    Koszul.restrictedHomologyIso_naturality R K g p
  have hs : (ext).map ((res).map g') ≫ s.hom.app (D.homology p) = s.hom.app (D.homology p) ≫ g' :=
    s.hom.naturality g'
  change (ext).map (F.map f) ≫ (ext).map (F.map e.hom) ≫ (ext).map r.hom ≫ s.hom.app _ =
    ((ext).map (F.map e.hom) ≫ (ext).map r.hom ≫ s.hom.app _) ≫ g'
  rw [← Category.assoc ((ext).map (F.map f)) ((ext).map (F.map e.hom)), ← Functor.map_comp, he,
    Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((ext).map (F.map (((res).mapHomologicalComplex shape).map g))) ((ext).map r.hom),
    ← Functor.map_comp, hr, Functor.map_comp, Category.assoc, hs]
  simp only [Category.assoc]

variable (M : ModuleCat R) (p : ℕ) (i : M ≅ C.homology p)

include e i in
theorem pointComplexHomology_finite [FiniteDimensional K (D.X p)] :
    FiniteDimensional K ((ext).obj M) := by
  let : FiniteDimensional K (D.cycles p) := Module.Finite.of_injective (D.iCycles p).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
  let : FiniteDimensional K (D.homology p) := Module.Finite.of_surjective (D.homologyπ p).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  let q := ((ext).mapIso i ≪≫ pointComplexHomologyIso R K e p).toLinearEquiv
  exact Module.Finite.of_injective q.toLinearMap q.injective

/-- Equivariant comparisons with specialised homology preserve the trace
of the original point operator over the residue field. -/
theorem pointComplexHomology_trace (t : M ⟶ M) (f : C ⟶ C) (g : D ⟶ D)
    (ht : t ≫ i.hom = i.hom ≫ HomologicalComplex.homologyMap f p)
    (h : f ≫ e.hom = e.hom ≫ ((res).mapHomologicalComplex shape).map g) :
    LinearMap.trace K ((ext).obj M) ((ext).map t).hom =
      LinearMap.trace K (D.homology p) (HomologicalComplex.homologyMap g p).hom := by
  let j := (ext).mapIso i ≪≫ pointComplexHomologyIso R K e p
  let q := j.toLinearEquiv
  let T := ((ext).map t).hom
  let S := (HomologicalComplex.homologyMap g p).hom
  have hSquare : (ext).map t ≫ j.hom = j.hom ≫ HomologicalComplex.homologyMap g p := by
    change (ext).map t ≫ (ext).map i.hom ≫ (pointComplexHomologyIso R K e p).hom =
      ((ext).map i.hom ≫ (pointComplexHomologyIso R K e p).hom) ≫ HomologicalComplex.homologyMap g p
    rw [← Category.assoc, ← Functor.map_comp, ht, Functor.map_comp, Category.assoc,
      pointComplexHomologyIso_naturality R K e f g h p, Category.assoc]
  have hConj : q.conj T = S := by
    have hLinear : q.toLinearMap.comp T = S.comp q.toLinearMap :=
      ModuleCat.hom_ext_iff.mp hSquare
    apply LinearMap.ext
    intro x
    change q (T (q.symm x)) = S x
    have hx : q (T (q.symm x)) = S (q (q.symm x)) := DFunLike.congr_fun hLinear (q.symm x)
    exact hx.trans (congrArg S (q.apply_symm_apply x))
  rw [← LinearMap.trace_conj' T q, hConj]

end QtSelection.Geometry.Character
