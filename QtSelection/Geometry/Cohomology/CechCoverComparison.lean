import QtSelection.Geometry.Cohomology.CechSupportResolution
import Mathlib.Algebra.Category.ModuleCat.Products

/-!
# Comparison of the Čech complexes of an open family

Sections on the intersections identify the ordinary and increasing Čech complexes with
the cochain complexes from the two supported resolutions. The complexes are chain homotopy
equivalent, so their cohomology modules are isomorphic in every degree.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.CategoryTheory.CechComplex

namespace QtSelection.Geometry.Cohomology.CechSupport

universe u

variable {ι R X : Type u} [LinearOrder ι] [CommRing R] [TopologicalSpace X]
variable (U : ι → Opens X) (P : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R)

/-- The component at a tuple is a linear map out of supported cochains. -/
def evaluationProjection (v : Variant) (F : Diagrams R ι) {n : ℕ}
    (x : Tuple v ι (n + 1)) : (cochains v F).X n ⟶ F.obj (support v x) :=
  ModuleCat.ofHom ((LinearMap.proj x).comp (cochainLinearEquiv v F n).toLinearMap)

theorem cochains_d_evaluationProjection (v : Variant) (F : Diagrams R ι) (n : ℕ)
    (x : Tuple v ι (n + 2)) :
    (cochains v F).d n (n + 1) ≫ evaluationProjection v F x =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
        (evaluationProjection v F (face v x i) ≫ F.map (homOfLE (support_face_le v x i))) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact cochains_d_apply v F n f x

/-- Identification of the section modules on a tuple intersection and its support intersection. -/
def tupleSectionIso (v : Variant) {n : ℕ} (x : Tuple v ι (n + 1)) :
    (sectionDiagram U P).obj (support v x) ≅ P.obj (op (inter U x.val)) :=
  P.mapIso (eqToIso (congrArg op (supportInter_eq_inter U v x)))

private theorem tupleSectionIso_comm (v : Variant) {n : ℕ}
    (x : Tuple v ι (n + 2)) (i : Fin (n + 2)) :
    (sectionDiagram U P).map (homOfLE (support_face_le v x i)) ≫ (tupleSectionIso U P v x).hom =
      (tupleSectionIso U P v (face v x i)).hom ≫ P.map (interMap U x.val i.succAbove).op := by
  let y := face v x i
  let rs : op (supportInter U (support v y)) ⟶ op (supportInter U (support v x)) :=
    (homOfLE (supportInter_antitone U (support_face_le v x i))).op
  let et : op (supportInter U (support v x)) ⟶ op (inter U x.val) :=
    eqToHom (congrArg op (supportInter_eq_inter U v x))
  let es : op (supportInter U (support v y)) ⟶ op (inter U y.val) :=
    eqToHom (congrArg op (supportInter_eq_inter U v y))
  let rt : op (inter U y.val) ⟶ op (inter U x.val) := (interMap U x.val i.succAbove).op
  change P.map rs ≫ P.map et = P.map es ≫ P.map rt
  exact (P.map_comp rs et).symm.trans
    ((congrArg P.map (Subsingleton.elim (rs ≫ et) (es ≫ rt))).trans (P.map_comp es rt))

/-- Projection on a chart tuple, with section modules transported to the chart intersection. -/
def coverProjection (v : Variant) {n : ℕ} (x : Tuple v ι (n + 1)) :
    (cochains v (sectionDiagram U P)).X n ⟶ P.obj (op (inter U x.val)) :=
  evaluationProjection v (sectionDiagram U P) x ≫ (tupleSectionIso U P v x).hom

theorem cochains_d_coverProjection (v : Variant) (n : ℕ) (x : Tuple v ι (n + 2)) :
    (cochains v (sectionDiagram U P)).d n (n + 1) ≫ coverProjection U P v x =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
        (coverProjection U P v (face v x i) ≫ P.map (interMap U x.val i.succAbove).op) := by
  simp only [coverProjection]
  rw [← Category.assoc, cochains_d_evaluationProjection, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, Category.assoc, tupleSectionIso_comm]

private def coverDegreeIso (v : Variant) (n : ℕ) {K : Type u} (e : K ≃ Tuple v ι (n + 1)) :
    (cochains v (sectionDiagram U P)).X n ≅ ∏ᶜ fun k : K ↦ P.obj (op (inter U (e k).val)) :=
  ((cochainLinearEquiv v (sectionDiagram U P) n).trans
    ((LinearEquiv.piCongrLeft R (fun x : Tuple v ι (n + 1) ↦ (sectionDiagram U P).obj (support v x))
      e).symm.trans (LinearEquiv.piCongrRight fun k ↦ (tupleSectionIso U P v (e k)).toLinearEquiv))).toModuleIso ≪≫
    (ModuleCat.piIsoPi _).symm

@[reassoc]
private theorem coverDegreeIso_hom_projection (v : Variant) (n : ℕ) {K : Type u}
    (e : K ≃ Tuple v ι (n + 1)) (k : K) :
    (coverDegreeIso U P v n e).hom ≫ Pi.π _ k = coverProjection U P v (e k) := by
  simp only [coverDegreeIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    ModuleCat.piIsoPi_inv_kernel_ι]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  rfl

private abbrev allIndexEquiv (n : ℕ) : (Fin (n + 1) → ι) ≃ Tuple .all ι (n + 1) where
  toFun x := ⟨x, trivial⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev increasingIndexEquiv (n : ℕ) : IncreasingCech.Index ι n ≃ Tuple .increasing ι (n + 1) where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def allDegreeIso (n : ℕ) :
    (cochains .all (sectionDiagram U P)).X n ≅ ((cechComplexFunctor U).obj P).X n :=
  coverDegreeIso U P .all n (allIndexEquiv n)

@[reassoc]
theorem allDegreeIso_hom_projection (n : ℕ) (x : Fin (n + 1) → ι) :
    (allDegreeIso U P n).hom ≫ π U P n x = coverProjection U P .all ((allIndexEquiv n) x) :=
  coverDegreeIso_hom_projection U P .all n (allIndexEquiv n) x

private def increasingDegreeIso (n : ℕ) :
    (cochains .increasing (sectionDiagram U P)).X n ≅ IncreasingCech.term U P n :=
  coverDegreeIso U P .increasing n (increasingIndexEquiv n)

@[reassoc]
theorem increasingDegreeIso_hom_projection (n : ℕ) (x : IncreasingCech.Index ι n) :
    (increasingDegreeIso U P n).hom ≫ IncreasingCech.projection U P x =
      coverProjection U P .increasing ((increasingIndexEquiv n) x) :=
  coverDegreeIso_hom_projection U P .increasing n (increasingIndexEquiv n) x

/-- The supported all-tuple cochains are the usual Čech complex of the open family. -/
def allCoverIso :
    cochains .all (sectionDiagram U P) ≅ (cechComplexFunctor U).obj P :=
  HomologicalComplex.Hom.isoOfComponents (allDegreeIso U P) fun n j h ↦ by
    obtain rfl : n + 1 = j := h
    apply Stacks.CategoryTheory.CechComplex.hom_ext U P
    intro x
    simp only [Category.assoc, d_comp_π, Preadditive.comp_sum, allDegreeIso_hom_projection]
    rw [cochains_d_coverProjection U P .all n (allIndexEquiv (n + 1) x)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Preadditive.comp_zsmul, ← Category.assoc, allDegreeIso_hom_projection]
    rfl

private theorem increasing_complex_d (n : ℕ) :
    (IncreasingCech.complex U P).d n (n + 1) = IncreasingCech.differential U P n :=
  CochainComplex.of_d _ _ n

private theorem increasingDegreeIso_comm (n : ℕ) :
    (increasingDegreeIso U P n).hom ≫ IncreasingCech.differential U P n =
      (cochains .increasing (sectionDiagram U P)).d n (n + 1) ≫ (increasingDegreeIso U P (n + 1)).hom := by
  apply Pi.hom_ext
  intro x
  change ((_ ≫ IncreasingCech.differential U P n) ≫ IncreasingCech.projection U P x) =
    (_ ≫ _) ≫ IncreasingCech.projection U P x
  simp only [Category.assoc, IncreasingCech.differential_projection, Preadditive.comp_sum,
    increasingDegreeIso_hom_projection]
  rw [cochains_d_coverProjection U P .increasing n (increasingIndexEquiv (n + 1) x)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Preadditive.comp_zsmul, ← Category.assoc, increasingDegreeIso_hom_projection]
  rfl

/-- The supported increasing-tuple cochains are the increasing Čech complex of the open family. -/
def increasingCoverIso :
    cochains .increasing (sectionDiagram U P) ≅ IncreasingCech.complex U P :=
  HomologicalComplex.Hom.isoOfComponents (increasingDegreeIso U P) fun n j h ↦ by
    obtain rfl : n + 1 = j := h
    exact (congrArg (fun d ↦ (increasingDegreeIso U P n).hom ≫ d) (increasing_complex_d U P n)).trans
      (increasingDegreeIso_comm U P n)

/-- The usual and increasing Čech complexes of an open family are homotopy equivalent. -/
def coverHomotopyEquiv :
    HomotopyEquiv ((cechComplexFunctor U).obj P) (IncreasingCech.complex U P) :=
  (HomotopyEquiv.ofIso (allCoverIso U P).symm).trans
    ((cochainHomotopyEquiv (sectionDiagram U P)).trans
      (HomotopyEquiv.ofIso (increasingCoverIso U P)))

end QtSelection.Geometry.Cohomology.CechSupport
