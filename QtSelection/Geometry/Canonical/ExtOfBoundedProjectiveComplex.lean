import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-!
# Computing Ext from a bounded-above projective cochain complex

A K-projective complex represents its Hom-complex cohomology by morphisms in
the derived category. A bounded-above complex of projectives can therefore
compute Ext whenever it represents the object concentrated in degree zero.
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CochainComplex CochainComplex.HomComplex

namespace QtSelection.Geometry.Canonical

universe w w' v u

variable {C : Type u} [Category.{v} C] [Abelian C]
  (R : Type*) [Ring R] [Linear R C]

/-- For a K-projective source complex, classes of cocycles identify
linearly with shifted morphisms between the corresponding derived objects. -/
def homCohomologyClassDerivedLinearEquiv [HasDerivedCategory.{w'} C]
    (K L : CochainComplex C ℤ) [K.IsKProjective] (n : ℤ) :
    CohomologyClass K L n ≃ₗ[R] ShiftedHom (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L) n := by
  let F := HomotopyCategory.quotient C (.up ℤ)
  let e : CohomologyClass K L n ≃ₗ[R] (F.obj K ⟶ F.obj (L⟦n⟧)) :=
    { toAddEquiv := CohomologyClass.homAddEquiv
      map_smul' r x := by
        obtain ⟨x, rfl⟩ := x.mk_surjective
        rw [← CohomologyClass.mk_smul]
        change CohomologyClass.toHom (.mk (r • x)) = r • CohomologyClass.toHom (.mk x)
        rw [CohomologyClass.toHom_mk, CohomologyClass.toHom_mk,
          Cocycle.equivHomShift_symm_smul, Functor.map_smul] }
  let Qh : HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C := DerivedCategory.Qh
  let e' : (F.obj K ⟶ F.obj (L⟦n⟧)) ≃ₗ[R] (Qh.obj (F.obj K) ⟶ Qh.obj (F.obj (L⟦n⟧))) :=
    LinearEquiv.ofBijective (Qh.mapLinearMap R)
      (CochainComplex.IsKProjective.Qh_map_bijective K (F.obj (L⟦n⟧)))
  let q := DerivedCategory.quotientCompQhIso C
  exact e.trans (e'.trans (Linear.homCongr R (q.app K)
    (q.app (L⟦n⟧) ≪≫ (DerivedCategory.Q.commShiftIso n).app L)))

/-- A cocycle class is taken to the localization of its shifted cochain map. -/
@[simp]
theorem homCohomologyClassDerivedLinearEquiv_mk [HasDerivedCategory.{w'} C]
    (K L : CochainComplex C ℤ) [K.IsKProjective] (n : ℤ) (x : Cocycle K L n) :
    homCohomologyClassDerivedLinearEquiv R K L n (.mk x) =
      ShiftedHom.map (Cocycle.equivHomShift.symm x) DerivedCategory.Q := by
  let q := DerivedCategory.quotientCompQhIso C
  let f := Cocycle.equivHomShift.symm x
  let c := (DerivedCategory.Q.commShiftIso n).hom.app L
  change (q.inv.app K ≫ DerivedCategory.Qh.map (CohomologyClass.toHom (.mk x))) ≫
    (q.hom.app (L⟦n⟧) ≫ c) = DerivedCategory.Q.map f ≫ c
  rw [CohomologyClass.toHom_mk]
  have h := (q.inv.naturality f).symm
  change q.inv.app K ≫ DerivedCategory.Qh.map ((HomotopyCategory.quotient C _).map f) =
    DerivedCategory.Q.map f ≫ q.inv.app (L⟦n⟧) at h
  rw [h, Category.assoc, Iso.inv_hom_id_app_assoc]

variable [HasExt.{w} C]

/-- An isomorphism from a bounded-above projective cochain complex to an
object in degree zero gives a linear computation of Ext by its Hom complex. -/
def extLinearEquivOfBoundedProjectiveComplex [HasDerivedCategory.{w'} C]
    (K : CochainComplex C ℤ) (d : ℤ) [K.IsStrictlyLE d] [∀ j : ℤ, Projective (K.X j)]
    (A B : C) (n : ℕ) (e : DerivedCategory.Q.obj K ≅ (DerivedCategory.singleFunctor C 0).obj A) :
    Ext A B n ≃ₗ[R] CohomologyClass K ((singleFunctor C 0).obj B) n := by
  let : K.IsKProjective := CochainComplex.isKProjective_of_projective K d
  let L := (singleFunctor C 0).obj B
  let eB : (DerivedCategory.singleFunctor C 0).obj B ≅ DerivedCategory.Q.obj L :=
    (DerivedCategory.singleFunctorIsoCompQ C 0).app B
  exact (Ext.homLinearEquiv (R := R)).trans ((Linear.homCongr R e.symm
    ((CategoryTheory.shiftFunctor (DerivedCategory C) (n : ℤ)).mapIso eB)).trans
      (homCohomologyClassDerivedLinearEquiv R K L n).symm)

/-- An actual quasi-isomorphism to a degree-zero complex is sufficient
to compute Ext from a bounded-above complex of projectives. -/
def extLinearEquivOfBoundedProjectiveQuasiIso
    (K : CochainComplex C ℤ) (d : ℤ) [K.IsStrictlyLE d] [∀ j : ℤ, Projective (K.X j)]
    (A B : C) (n : ℕ) (f : K ⟶ (singleFunctor C 0).obj A) [QuasiIso f] :
    Ext A B n ≃ₗ[R] CohomologyClass K ((singleFunctor C 0).obj B) n := by
  let : HasDerivedCategory C := HasDerivedCategory.standard C
  have : IsIso (DerivedCategory.Q.map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso C f).mpr inferInstance
  exact extLinearEquivOfBoundedProjectiveComplex R K d A B n
    (asIso (DerivedCategory.Q.map f) ≪≫ ((DerivedCategory.singleFunctorIsoCompQ C 0).app A).symm)

/-- A cochain complex whose cohomology is concentrated at one degree is
isomorphic in the derived category to that cohomology placed at that degree. -/
def derivedIsoSingleOfConcentrated [HasDerivedCategory.{w'} C]
    (K : CochainComplex C ℤ) (i : ℤ) [K.IsGE i] [K.IsLE i] :
    DerivedCategory.Q.obj K ≅ (DerivedCategory.singleFunctor C i).obj (K.homology i) := by
  let h := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE (DerivedCategory.Q.obj K) i
  let A := Classical.choose h
  let e := (Classical.choose_spec h).some
  let eA : A ≅ K.homology i :=
    (DerivedCategory.singleFunctorCompHomologyFunctorIso C i).symm.app A ≪≫
      (DerivedCategory.homologyFunctor C i).mapIso e.symm ≪≫
        (DerivedCategory.homologyFunctorFactors C i).app K
  exact e ≪≫ (DerivedCategory.singleFunctor C i).mapIso eA

/-- A bounded-above projective complex with cohomology concentrated in
degree zero computes Ext of the object identified with its degree-zero
cohomology, using the homology of the linear Hom complex. -/
def extLinearEquivOfBoundedProjectiveConcentration
    (K : CochainComplex C ℤ) (d : ℤ) [K.IsStrictlyLE d] [∀ j : ℤ, Projective (K.X j)]
    [K.IsGE 0] [K.IsLE 0] (A B : C) (n : ℕ) (h : K.homology 0 ≅ A) :
    Ext A B n ≃ₗ[R] (linearHomComplex R K ((singleFunctor C 0).obj B)).homology n := by
  let : HasDerivedCategory C := HasDerivedCategory.standard C
  let e := derivedIsoSingleOfConcentrated K 0 ≪≫ (DerivedCategory.singleFunctor C 0).mapIso h
  exact (extLinearEquivOfBoundedProjectiveComplex R K d A B n e).trans
    (homologyLinearEquiv R K ((singleFunctor C 0).obj B) n).symm

end QtSelection.Geometry.Canonical
