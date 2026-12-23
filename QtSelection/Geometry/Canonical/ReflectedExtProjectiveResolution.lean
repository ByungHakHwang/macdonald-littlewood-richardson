import QtSelection.Geometry.Canonical.CochainLinearDualExtBaseChange
import Mathlib.CategoryTheory.Abelian.Projective.Ext

/-!
# Reflected cocycles representing projective-resolution Ext classes
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CochainComplex HomologicalComplex
open CochainComplex.HomComplex

namespace QtSelection.Geometry.Canonical

universe w v u

section Concentration

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

set_option backward.isDefEq.respectTransparency false in
private theorem derivedHomology_map_injective_of_single {M N : C}
    {f g : (DerivedCategory.singleFunctor C 0).obj M ⟶ (DerivedCategory.singleFunctor C 0).obj N}
    (h : (DerivedCategory.homologyFunctor C 0).map f = (DerivedCategory.homologyFunctor C 0).map g) :
    f = g := by
  let S := DerivedCategory.singleFunctor C 0
  let H := DerivedCategory.homologyFunctor C 0
  let α := DerivedCategory.singleFunctorCompHomologyFunctorIso C 0
  obtain ⟨f, rfl⟩ := S.map_surjective f
  obtain ⟨g, rfl⟩ := S.map_surjective g
  apply congrArg S.map
  apply (cancel_epi (α.hom.app M)).mp
  have hf : H.map (S.map f) ≫ α.hom.app N = α.hom.app M ≫ f := α.hom.naturality f
  have hg : H.map (S.map g) ≫ α.hom.app N = α.hom.app M ≫ g := α.hom.naturality g
  exact hf.symm.trans ((congrArg (· ≫ α.hom.app N) h).trans hg)

set_option backward.isDefEq.respectTransparency false in
/-- The concentration isomorphism agrees with the derived augmentation
when the degree-zero identification is induced by that augmentation. -/
theorem derivedIsoSingleOfConcentrated_comp_augmentation (K : CochainComplex C ℤ)
    [K.IsGE 0] [K.IsLE 0] (M : C) (π : K ⟶ (singleFunctor C 0).obj M)
    [IsIso (DerivedCategory.Q.map π)] [IsIso (homologyMap π 0)] :
    derivedIsoSingleOfConcentrated K 0 ≪≫
        (DerivedCategory.singleFunctor C 0).mapIso
          (asIso (homologyMap π 0) ≪≫ singleObjHomologySelfIso (.up ℤ) 0 M) =
      asIso (DerivedCategory.Q.map π) := by
  let T := singleFunctor C 0
  let S := DerivedCategory.singleFunctor C 0
  let H := DerivedCategory.homologyFunctor C 0
  let α := DerivedCategory.singleFunctorCompHomologyFunctorIso C 0
  let β := DerivedCategory.homologyFunctorFactors C 0
  let h₀ := asIso (homologyMap π 0) ≪≫ singleObjHomologySelfIso (.up ℤ) 0 M
  let e₀ := derivedIsoSingleOfConcentrated K 0
  let e := e₀ ≪≫ S.mapIso h₀
  have hα : α.hom.app M =
      β.hom.app (T.obj M) ≫ (singleObjHomologySelfIso (.up ℤ) 0 M).hom := by
    simp [α, β, DerivedCategory.singleFunctorCompHomologyFunctorIso,
      DerivedCategory.singleFunctorsPostcompQIso, HomologicalComplex.homologyFunctorSingleIso]
    rfl
  have hE : H.map e.hom ≫ α.hom.app M = β.hom.app K ≫ h₀.hom := by
    have hNat : H.map (S.map h₀.hom) ≫ α.hom.app M =
      α.hom.app (K.homology 0) ≫ h₀.hom := α.hom.naturality h₀.hom
    change H.map (e₀.hom ≫ S.map h₀.hom) ≫ α.hom.app M = _
    rw [H.map_comp, Category.assoc, hNat, ← Category.assoc,
      derivedIsoSingleOfConcentrated_homology K 0]
  have hQ : H.map (DerivedCategory.Q.map π) ≫ α.hom.app M = β.hom.app K ≫ h₀.hom := by
    rw [hα, ← Category.assoc, DerivedCategory.homologyFunctorFactors_hom_naturality]
    exact Category.assoc _ _ _
  have hMap : H.map e.hom = H.map (DerivedCategory.Q.map π) :=
    (cancel_mono (α.hom.app M)).mp (hE.trans hQ.symm)
  apply Iso.ext
  change e.hom = DerivedCategory.Q.map π
  apply (cancel_epi e.inv).mp
  apply derivedHomology_map_injective_of_single
  rw [H.map_comp, H.map_comp, hMap]

end Concentration

section Resolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {M N : C} (P : ProjectiveResolution M) (R : Type*) [Ring R] [Linear R C]

set_option backward.isDefEq.respectTransparency false in
private theorem resolutionExtComparison_symm (n : ℕ)
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj N) n) :
    (extLinearEquivOfBoundedProjectiveQuasiIso R P.cochainComplex 0 M N n P.π').symm x =
      P.extEquivCohomologyClass.symm x := by
  let _ : HasDerivedCategory C := HasDerivedCategory.standard C
  obtain ⟨x, rfl⟩ := x.mk_surjective
  let K := P.cochainComplex
  let L := (singleFunctor C 0).obj N
  let α := DerivedCategory.singleFunctorIsoCompQ C 0
  let _ : IsIso (DerivedCategory.Q.map P.π') :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso C P.π').mpr inferInstance
  let e := asIso (DerivedCategory.Q.map P.π') ≪≫ (α.app M).symm
  let eN := (CategoryTheory.shiftFunctor (DerivedCategory C) (n : ℤ)).mapIso (α.app N)
  let c := homCohomologyClassDerivedLinearEquiv R K L n (.mk x)
  let h := extLinearEquivOfBoundedProjectiveComplex R K 0 M N n e
  apply Ext.ext
  have he : (h.symm (.mk x)).hom = e.inv ≫ c ≫ eN.inv := by
    change Ext.homLinearEquiv (R := R)
      ((Ext.homLinearEquiv (R := R)).symm ((Linear.homCongr R e.symm eN).symm c)) = _
    rw [LinearEquiv.apply_symm_apply, Linear.homCongr_symm_apply]
    rfl
  change (h.symm (.mk x)).hom = (P.extEquivCohomologyClass.symm (.mk x)).hom
  rw [he, P.extEquivCohomologyClass_symm_mk_hom, ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp]
  rw [show c = ShiftedHom.map (Cocycle.equivHomShift.symm x) DerivedCategory.Q from
    homCohomologyClassDerivedLinearEquiv_mk R K L n x]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The quasi-isomorphism computation of Ext agrees with Mathlib's projective
resolution comparison using its actual augmentation. -/
theorem resolutionExtComparison (n : ℕ) (ξ : Ext M N n) :
    extLinearEquivOfBoundedProjectiveQuasiIso R P.cochainComplex 0 M N n P.π' ξ =
      P.extEquivCohomologyClass ξ := by
  let e := extLinearEquivOfBoundedProjectiveQuasiIso R P.cochainComplex 0 M N n P.π'
  apply e.symm.injective
  rw [e.symm_apply_apply, resolutionExtComparison_symm P R n, Equiv.symm_apply_apply]

end Resolution

private abbrev reflectedBaseRingSingle (R : Type u) [CommRing R] :=
  (singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)

section ReflectedCocycles

variable {R : Type u} [CommRing R] (K : CochainComplex (ModuleCat.{u} R) ℤ)

local notation "RingModule" => ModuleCat.of R R
local notation "RingComplex" => reflectedBaseRingSingle R
local notation "HomC" => linearHomComplex R K (RingComplex)

set_option backward.isDefEq.respectTransparency false in
/-- The reflected dual comparison gives a single-term cochain its
ordinary functional multiplied by the sign of the Hom differential. -/
theorem cochainLinearDualIso_hom_f_toSingleMk (n : ℤ) (f : K.X (-n) ⟶ RingModule) :
    (show Module.Dual R (K.X (-n)) from
      (cochainLinearDualIso K).hom.f n (Cochain.toSingleMk f (show -n + n = 0 by omega))) =
      (n * (n + 1) / 2).negOnePow • f.hom := by
  let ε := (n * (n + 1) / 2).negOnePow
  change (Units.map (Int.castRingHom R).toMonoidHom ε : Rˣ) •
      (Cochain.toSingleEquiv (show -n + n = 0 by omega)
        (Cochain.toSingleMk f (show -n + n = 0 by omega))).hom = _
  rw [Cochain.toSingleEquiv_toSingleMk]
  exact Int.cast_smul_eq_zsmul R _ _

set_option backward.isDefEq.respectTransparency false in
/-- A literal cocycle of the Hom complex gives a literal reflected cycle. -/
def reflectedDualCycleOfCocycle (n : ℤ) (z : Cocycle K (RingComplex) n) :
    (cochainLinearDual K).cycles n :=
  cyclesMap (cochainLinearDualIso K).hom n
    ((linearLeftHomologyData R K (RingComplex) n).cyclesIso.inv z)

set_option backward.isDefEq.respectTransparency false in
/-- The reflected cycle has the functional specified by the cochain comparison. -/
theorem reflectedDualCycleOfCocycle_iCycles (n : ℤ) (z : Cocycle K (RingComplex) n) :
    (cochainLinearDual K).iCycles n (reflectedDualCycleOfCocycle K n z) =
      (cochainLinearDualIso K).hom.f n z.1 := by
  let e := (cochainLinearDualIso K).hom
  let L := linearLeftHomologyData R K (RingComplex) n
  have h₁ : (HomC).iCycles n (L.cyclesIso.inv z) = z.1 :=
    congrArg (fun f ↦ f z) L.cyclesIso_inv_comp_iCycles
  have h₂ := congrArg (fun f ↦ f (L.cyclesIso.inv z)) (cyclesMap_i (φ := e) (i := n))
  exact h₂.trans (congrArg (fun w ↦ e.f n w) h₁)

set_option backward.isDefEq.respectTransparency false in
/-- The cohomology comparison sends a Hom cocycle class to the class of the
literal reflected cycle. -/
theorem reflectedDualCycleOfCocycle_homologyπ (n : ℤ) (z : Cocycle K (RingComplex) n) :
    homologyMap (cochainLinearDualIso K).hom n
      ((homologyLinearEquiv R K (RingComplex) n).symm (.mk z)) =
        (cochainLinearDual K).homologyπ n (reflectedDualCycleOfCocycle K n z) := by
  let e := (cochainLinearDualIso K).hom
  let L := linearLeftHomologyData R K (RingComplex) n
  have h₁ : L.homologyIso.inv (L.π z) = (HomC).homologyπ n (L.cyclesIso.inv z) :=
    congrArg (fun f ↦ f z) L.π_comp_homologyIso_inv
  have h₂ := congrArg (fun f ↦ f (L.cyclesIso.inv z)) (homologyπ_naturality (φ := e) (i := n))
  exact (congrArg (fun w ↦ homologyMap e n w) h₁).trans h₂

end ReflectedCocycles

section ResolutionCocycles

variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R} (P : ProjectiveResolution M)

local notation "RingModule" => ModuleCat.of R R
local notation "RingComplex" => reflectedBaseRingSingle R

set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero identification supplied by the project's resolution augmentation. -/
def projectiveResolutionHomologyZeroIso : P.cochainComplex.homology 0 ≅ M :=
  asIso (homologyMap P.π' 0) ≪≫ singleObjHomologySelfIso (.up ℤ) 0 M

set_option backward.isDefEq.respectTransparency false in
/-- A degreewise finite projective resolution stays degreewise finite in cochain notation. -/
theorem projectiveResolution_cochainComplex_finite
    [∀ j : ℕ, Module.Finite R (P.complex.X j)] (i : ℤ) :
    Module.Finite R (P.cochainComplex.X i) := by
  by_cases hi : i ≤ 0
  · obtain ⟨j, rfl⟩ := Int.exists_eq_neg_ofNat hi
    exact Module.Finite.equiv (P.cochainComplexXIso (-j) j rfl).symm.toLinearEquiv
  · let _ := ModuleCat.subsingleton_of_isZero (P.cochainComplex.isZero_of_isStrictlyLE 0 i
      (lt_of_not_ge hi))
    exact Module.Finite.of_surjective (0 : R →ₗ[R] P.cochainComplex.X i)
      (fun y ↦ ⟨0, Subsingleton.elim _ y⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem projectiveResolutionReflectedExt_apply (n : ℕ) (ξ : Ext M RingModule n) :
    extLinearEquivOfBoundedReflectedDual P.cochainComplex 0 M n (projectiveResolutionHomologyZeroIso P) ξ =
      homologyMap (cochainLinearDualIso P.cochainComplex).hom n
        ((homologyLinearEquiv R P.cochainComplex (RingComplex) n).symm (P.extEquivCohomologyClass ξ)) := by
  let _ : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard (ModuleCat.{u} R)
  let _ : IsIso (DerivedCategory.Q.map P.π') :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat.{u} R) P.π').mpr inferInstance
  let K := P.cochainComplex
  let h₀ := projectiveResolutionHomologyZeroIso P
  let e₀ := derivedIsoSingleOfConcentrated K 0 ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).mapIso h₀
  let eπ := asIso (DerivedCategory.Q.map P.π')
  have he : e₀ = eπ := derivedIsoSingleOfConcentrated_comp_augmentation K M P.π'
  have h : extLinearEquivOfBoundedProjectiveComplex R K 0 M RingModule n e₀ ξ =
      P.extEquivCohomologyClass ξ := by
    rw [he]
    have hπ : extLinearEquivOfBoundedProjectiveQuasiIso R K 0 M RingModule n P.π' =
          extLinearEquivOfBoundedProjectiveComplex R K 0 M RingModule n eπ := by
      change extLinearEquivOfBoundedProjectiveComplex R K 0 M RingModule n
        (eπ ≪≫ (Iso.refl _).symm) = _
      rw [Iso.refl_symm, Iso.trans_refl]
    rw [← hπ]
    exact resolutionExtComparison P R n ξ
  change homologyMap (cochainLinearDualIso K).hom n
      ((homologyLinearEquiv R K (RingComplex) n).symm
        (extLinearEquivOfBoundedProjectiveComplex R K 0 M RingModule n e₀ ξ)) = _
  rw [h]

set_option backward.isDefEq.respectTransparency false in
private def projectiveResolutionExtMkCocycle {n : ℕ}
    (f : P.complex.X n ⟶ RingModule) (m : ℕ) (hm : n + 1 = m)
    (hf : P.complex.d m n ≫ f = 0) : Cocycle P.cochainComplex (RingComplex) n :=
  Cocycle.toSingleMk ((P.cochainComplexXIso (-n) n rfl).hom ≫ f) (by simp)
    (-m) (by lia) (by simpa [ProjectiveResolution.cochainComplex_d _ _ _ m n rfl rfl])

set_option backward.isDefEq.respectTransparency false in
/-- The actual reflected cocycle of an Ext representative in a projective resolution. -/
def projectiveResolutionReflectedCycle {n : ℕ} (f : P.complex.X n ⟶ RingModule)
    (m : ℕ) (hm : n + 1 = m) (hf : P.complex.d m n ≫ f = 0) :
    (cochainLinearDual P.cochainComplex).cycles (n : ℤ) :=
  reflectedDualCycleOfCocycle P.cochainComplex n (projectiveResolutionExtMkCocycle P f m hm hf)

set_option backward.isDefEq.respectTransparency false in
/-- Mathlib's projective-resolution Ext constructor is represented by
the stated reflected cycle in the concentration computation of Ext. -/
theorem extLinearEquivOfBoundedReflectedDual_extMk {n : ℕ}
    (f : P.complex.X n ⟶ RingModule) (m : ℕ) (hm : n + 1 = m) (hf : P.complex.d m n ≫ f = 0) :
    extLinearEquivOfBoundedReflectedDual P.cochainComplex 0 M n (projectiveResolutionHomologyZeroIso P)
        (P.extMk f m hm hf) =
      (cochainLinearDual P.cochainComplex).homologyπ (n : ℤ)
        (projectiveResolutionReflectedCycle P f m hm hf) := by
  rw [projectiveResolutionReflectedExt_apply, P.extEquivCohomologyClass_extMk]
  exact reflectedDualCycleOfCocycle_homologyπ P.cochainComplex n
    (projectiveResolutionExtMkCocycle P f m hm hf)

set_option backward.isDefEq.respectTransparency false in
/-- The normalized reflected representative carries precisely the degree
sign of the cochain Hom differential. -/
theorem projectiveResolutionReflectedCycle_iCycles {n : ℕ}
    (f : P.complex.X n ⟶ RingModule) (m : ℕ) (hm : n + 1 = m) (hf : P.complex.d m n ≫ f = 0) :
    (show Module.Dual R (P.cochainComplex.X (-(n : ℤ))) from
      (cochainLinearDual P.cochainComplex).iCycles (n : ℤ) (projectiveResolutionReflectedCycle P f m hm hf)) =
      (((n : ℤ) * ((n : ℤ) + 1)) / 2).negOnePow •
        ((P.cochainComplexXIso (-(n : ℤ)) n rfl).hom ≫ f).hom := by
  have h := reflectedDualCycleOfCocycle_iCycles P.cochainComplex n
    (projectiveResolutionExtMkCocycle P f m hm hf)
  exact h.trans (cochainLinearDualIso_hom_f_toSingleMk P.cochainComplex (n : ℤ)
    ((P.cochainComplexXIso (-(n : ℤ)) n rfl).hom ≫ f))

end ResolutionCocycles

end QtSelection.Geometry.Canonical
