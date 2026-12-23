import QtSelection.Upstream.Stacks.Cohomology.CechBasisDegreeOne
import QtSelection.Geometry.Cohomology.IncreasingCechFunctor

/-!
# Degree-zero ordered Čech cohomology

Degree-zero cocycles are the sections on the members of a cover satisfying
pairwise compatibility. Increasing pairs give all the necessary relations.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.CategoryTheory.CechComplex
open Stacks.Cohomology.Basis

namespace QtSelection.Geometry.Cohomology.IncreasingCech

universe u v t

variable {X : Type u} [TopologicalSpace X] {ι : Type t} [LinearOrder ι]
  (U : ι → Opens X) (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v})

private def singleton (i : ι) : Index ι 0 :=
  ⟨fun _ ↦ i, fun a b h ↦ False.elim ((not_lt_of_ge (Fin.zero_le a)) ((Fin.eq_zero b) ▸ h))⟩

private theorem singleton_val_zero (x : Index ι 0) : singleton (x.val 0) = x := by
  apply Subtype.ext
  funext i
  exact congrArg x.val (Fin.eq_zero i).symm

private abbrev vertex (i : ι) : Opens X := inter U (singleton i).val

private theorem vertex_eq (i : ι) : vertex U i = U i := inter_eq_single U _

private theorem vertex_le (i : ι) : vertex U i ≤ ⨆ j, U j :=
  (vertex_eq U i).le.trans (le_iSup U i)

private theorem vertex_iSup : (⨆ i, vertex U i) = ⨆ i, U i := iSup_congr (vertex_eq U)

variable [HasProducts.{t} AddCommGrpCat.{v}]

private theorem extendDegree_π_singleton (i : ι) :
    extendDegree U P 0 ≫ π U P 0 (fun _ ↦ i) = projection U P (singleton i) := by
  classical
  simp only [extendDegree, lift_comp_π]
  rfl

private theorem differential_zero_projection (x : Index ι 1) :
    differential U P 0 ≫ projection U P x =
      projection U P (singleton (x.val 1)) ≫
        P.map (interMap U x.val (fun _ ↦ (1 : Fin 2))).op -
      projection U P (singleton (x.val 0)) ≫
        P.map (interMap U x.val (fun _ ↦ (0 : Fin 2))).op := by
  calc
    _ = (extendDegree U P 0 ≫ restrictDegree U P 0) ≫ differential U P 0 ≫
        projection U P x := by simp only [extendDegree_restrictDegree, Category.id_comp]
    _ = extendDegree U P 0 ≫ (((cechComplexFunctor U).obj P).d 0 1 ≫ π U P 1 x.val) := by
      rw [Category.assoc, ← Category.assoc (restrictDegree U P 0), restrictDegree_comm]
      simp only [Category.assoc, restrictDegree_projection]
    _ = _ := by
      rw [d_zero_comp_π, Preadditive.comp_sub, ← Category.assoc, ← Category.assoc,
        extendDegree_π_singleton, extendDegree_π_singleton]
      rfl

private def cochainComponent (c : ToType (term U P 0)) (i : ι) : ToType (P.obj (op (vertex U i))) :=
  projection U P (singleton i) c

private theorem cochain_ext_zero {c d : ToType (term U P 0)}
    (h : ∀ i, cochainComponent U P c i = cochainComponent U P d i) : c = d := by
  apply eq_of_ofElt
  apply Pi.hom_ext
  intro x
  change ofElt c ≫ projection U P x = ofElt d ≫ projection U P x
  rw [ofElt_comp, ofElt_comp]
  have h' (y : Index ι 0) (i : ι) (hy : y = singleton i) :
      ofElt (projection U P y c) = ofElt (projection U P y d) := by
    subst y
    exact congrArg ofElt (h i)
  exact h' x (x.val 0) (singleton_val_zero x).symm

private theorem cocycle_compatible {c : ToType (term U P 0)} (hc : differential U P 0 c = 0)
    (i j : ι) (Z : Opens X) (hi : Z ≤ vertex U i) (hj : Z ≤ vertex U j) :
    res P hi (cochainComponent U P c i) = res P hj (cochainComponent U P c j) := by
  have hordered (i j : ι) (hij : i < j) (hi : Z ≤ vertex U i) (hj : Z ≤ vertex U j) :
      res P hi (cochainComponent U P c i) = res P hj (cochainComponent U P c j) := by
    let x : Index ι 1 := ⟨![i, j], by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all⟩
    have hZ : Z ≤ inter U x.val := by
      rw [inter_eq_inf]
      exact le_inf (hi.trans (vertex_eq U i).le) (hj.trans (vertex_eq U j).le)
    have hx := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (differential_zero_projection U P x)) c
    change projection U P x (differential U P 0 c) =
      res P (leOfHom (interMap U x.val fun _ ↦ (1 : Fin 2))) (cochainComponent U P c j) -
      res P (leOfHom (interMap U x.val fun _ ↦ (0 : Fin 2))) (cochainComponent U P c i) at hx
    rw [hc, map_zero] at hx
    have hres := sub_eq_zero.mp hx.symm
    let a : inter U x.val ≤ vertex U i := leOfHom (interMap U x.val fun _ ↦ (0 : Fin 2))
    let b : inter U x.val ≤ vertex U j := leOfHom (interMap U x.val fun _ ↦ (1 : Fin 2))
    exact (res_res P hZ a _).symm.trans
      ((congrArg (res P hZ) hres.symm).trans (res_res P hZ b _))
  rcases lt_trichotomy i j with h | rfl | h
  · exact hordered i j h hi hj
  · rfl
  · exact (hordered j i h hj hi).symm

/-- Simultaneous restriction of a section over the union to the cover members. -/
def sectionAugmentation : P.obj (op (⨆ i, U i)) ⟶ term U P 0 :=
  Pi.lift fun x : Index ι 0 ↦
    P.map (homOfLE (leOfHom (interπ U x.val 0) |>.trans (le_iSup U (x.val 0)))).op

private theorem sectionAugmentation_projection (x : Index ι 0) :
    sectionAugmentation U P ≫ projection U P x =
      P.map (homOfLE (leOfHom (interπ U x.val 0) |>.trans (le_iSup U (x.val 0)))).op :=
  Pi.lift_comp_π _ _

private theorem sectionAugmentation_differential :
    sectionAugmentation U P ≫ differential U P 0 = 0 := by
  apply Pi.hom_ext
  intro x
  change (sectionAugmentation U P ≫ differential U P 0) ≫ projection U P x =
    (0 : _ ⟶ term U P 1) ≫ projection U P x
  rw [Category.assoc, differential_zero_projection, Preadditive.comp_sub,
    ← Category.assoc, sectionAugmentation_projection,
    ← Category.assoc, sectionAugmentation_projection, zero_comp]
  let a (j : Fin 2) : op (⨆ i, U i) ⟶ op (vertex U (x.val j)) :=
    (homOfLE (vertex_le U (x.val j))).op
  let b (j : Fin 2) : op (vertex U (x.val j)) ⟶ op (inter U x.val) :=
    (interMap U x.val fun _ ↦ j).op
  change P.map (a 1) ≫ P.map (b 1) - P.map (a 0) ≫ P.map (b 0) = 0
  rw [← P.map_comp, ← P.map_comp, Subsingleton.elim (a 1 ≫ b 1) (a 0 ≫ b 0), sub_self]

/-- The simultaneous restrictions of a section form a degree-zero cocycle. -/
def sectionToCycles : P.obj (op (⨆ i, U i)) ⟶ (complex U P).cycles 0 :=
  (complex U P).liftCycles (sectionAugmentation U P) (0 + 1) (by simp)
    (by
      change sectionAugmentation U P ≫ CochainComplex.of.d _ _ 0 (0 + 1) = 0
      rw [CochainComplex.of_d]
      exact sectionAugmentation_differential U P)

@[reassoc (attr := simp)]
theorem sectionToCycles_comp_iCycles :
    sectionToCycles U P ≫ (complex U P).iCycles 0 = sectionAugmentation U P :=
  HomologicalComplex.liftCycles_i ..

private theorem sectionAugmentation_component (s : P.obj (op (⨆ i, U i))) (i : ι) :
    cochainComponent U P (sectionAugmentation U P s) i = res P (vertex_le U i) s := by
  exact congrArg (fun f : P.obj (op (⨆ i, U i)) ⟶ P.obj (op (vertex U i)) ↦ f s)
    (sectionAugmentation_projection U P (singleton i))

variable (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{v})

private theorem sectionCycles_bijective : Function.Bijective (sectionToCycles U F.obj) := by
  constructor
  · intro s t hst
    refine eq_of_res_eq F (vertex U) (vertex_le U) (by rw [vertex_iSup]) s t fun i ↦ ?_
    rw [← sectionAugmentation_component, ← sectionAugmentation_component]
    have h := congrArg (fun z ↦ (complex U F.obj).iCycles 0 z) hst
    change ((sectionToCycles U F.obj ≫ (complex U F.obj).iCycles 0) s) =
      ((sectionToCycles U F.obj ≫ (complex U F.obj).iCycles 0) t) at h
    rw [sectionToCycles_comp_iCycles] at h
    exact congrArg (fun c ↦ cochainComponent U F.obj c i) h
  · intro z
    let c := (complex U F.obj).iCycles 0 z
    have hc := congrArg (fun f : (complex U F.obj).cycles 0 ⟶
      (complex U F.obj).X (0 + 1) ↦ f z) ((complex U F.obj).iCycles_d 0 (0 + 1))
    change (complex U F.obj).d 0 (0 + 1) c = 0 at hc
    have hclosed : differential U F.obj 0 c = 0 := by
      change CochainComplex.of.d (term U F.obj) (differential U F.obj) 0 (0 + 1) c = 0 at hc
      rw [CochainComplex.of_d] at hc
      exact hc
    obtain ⟨s, hs⟩ := exists_res_eq_of_compatible F (vertex U) (vertex_le U)
      (by rw [vertex_iSup]) (cochainComponent U F.obj c)
      (cocycle_compatible U F.obj hclosed)
    refine ⟨s, (AddCommGrpCat.mono_iff_injective ((complex U F.obj).iCycles 0)).mp
      inferInstance ?_⟩
    change (sectionToCycles U F.obj ≫ (complex U F.obj).iCycles 0) s = c
    rw [sectionToCycles_comp_iCycles]
    exact cochain_ext_zero U F.obj fun i ↦ (sectionAugmentation_component U F.obj s i).trans (hs i)

/-- For a sheaf of abelian groups, the increasing Čech cohomology in degree zero is
its sections over the cover union. -/
def homologyZeroIsoSections :
    (complex U F.obj).homology 0 ≅ F.obj.obj (op (⨆ i, U i)) :=
  (complex U F.obj).isoHomologyπ₀.symm ≪≫
    (AddEquiv.ofBijective (sectionToCycles U F.obj).hom (sectionCycles_bijective U F)).toAddCommGrpIso.symm

/-- The inverse is induced by simultaneous restriction to the cover members. -/
theorem homologyZeroIsoSections_inv :
    (homologyZeroIsoSections U F).inv = sectionToCycles U F.obj ≫ (complex U F.obj).homologyπ 0 :=
  rfl

end QtSelection.Geometry.Cohomology.IncreasingCech


namespace QtSelection.Geometry.Cohomology.IncreasingCech

universe u v t

variable {X : Type u} [TopologicalSpace X] {ι : Type t} [LinearOrder ι]
  [HasProducts.{t} AddCommGrpCat.{v}] (U : ι → Opens X)
  {P Q : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v}}

/-- Simultaneous restrictions are natural in the section presheaf. -/
theorem sectionAugmentation_naturality (f : P ⟶ Q) :
    sectionAugmentation U P ≫ mapDegree U f 0 = f.app (op (⨆ i, U i)) ≫ sectionAugmentation U Q := by
  apply Pi.hom_ext
  intro x
  change (sectionAugmentation U P ≫ mapDegree U f 0) ≫ projection U Q x =
    (f.app (op (⨆ i, U i)) ≫ sectionAugmentation U Q) ≫ projection U Q x
  simp only [Category.assoc, mapDegree_projection, sectionAugmentation_projection,
    ← Category.assoc (sectionAugmentation U P)]
  exact f.naturality _

/-- Simultaneous restrictions to degree-zero cycles are natural. -/
theorem sectionToCycles_naturality (f : P ⟶ Q) :
    sectionToCycles U P ≫ HomologicalComplex.cyclesMap (map U f) 0 =
      f.app (op (⨆ i, U i)) ≫ sectionToCycles U Q := by
  apply (cancel_mono ((complex U Q).iCycles 0)).1
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i, sectionToCycles_comp_iCycles]
  rw [← Category.assoc, sectionToCycles_comp_iCycles]
  exact sectionAugmentation_naturality U f

/-- The isomorphism from sections to degree-zero ordered Čech cohomology commutes with sheaf maps. -/
theorem homologyZeroIsoSections_inv_naturality
    {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{v}} (f : F.obj ⟶ G.obj) :
    (homologyZeroIsoSections U F).inv ≫ HomologicalComplex.homologyMap (map U f) 0 =
      f.app (op (⨆ i, U i)) ≫ (homologyZeroIsoSections U G).inv := by
  simp only [homologyZeroIsoSections_inv, Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc (sectionToCycles U F.obj), sectionToCycles_naturality]

end QtSelection.Geometry.Cohomology.IncreasingCech
