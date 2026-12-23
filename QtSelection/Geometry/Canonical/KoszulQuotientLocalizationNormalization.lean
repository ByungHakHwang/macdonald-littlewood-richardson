import QtSelection.Geometry.Canonical.KoszulTopExtLocalization
import QtSelection.Geometry.Character.PointTorQuotientBaseChange

/-!
# The quotient generator under localization of the Koszul resolution
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex HomologicalComplex RingTheory.Sequence
open QtSelection.Geometry.Canonical
open scoped ChangeOfRings TensorProduct

namespace QtSelection.Geometry.Koszul

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "E" => ModuleCat.extendScalars (algebraMap R S)
local notation "Ec" => Functor.mapHomologicalComplex (E) (ComplexShape.up ℤ)
local notation "PR" => projectiveResolutionOfIsWeaklyRegular a ha
local notation "PS" => projectiveResolutionOfIsWeaklyRegular (algebraMap R S ∘ a) hS
local notation "KR" => ProjectiveResolution.cochainComplex (PR)
local notation "KS" => ProjectiveResolution.cochainComplex (PS)
local notation "IR" => Ideal.span (Set.range (finEquations a))
local notation "IS" => Ideal.span (Set.range (finEquations (algebraMap R S ∘ a)))
set_option hygiene true

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]

attribute [local instance] Canonical.algebraExtendScalarsAdditive
  Canonical.algebraExtendScalarsPreservesFiniteLimits

set_option backward.isDefEq.respectTransparency false in
private theorem resolutionHomologyZero_augmentation {M : ModuleCat.{u} R} (P : ProjectiveResolution M) :
    P.cochainComplex.homologyπ 0 ≫ (projectiveResolutionHomologyZeroIso P).hom =
      P.cochainComplex.iCycles 0 ≫ (P.cochainComplexXIso 0 0 rfl).hom ≫ P.π.f 0 := by
  change P.cochainComplex.homologyπ 0 ≫ homologyMap P.π' 0 ≫
    (singleObjHomologySelfIso (.up ℤ) 0 M).hom = _
  rw [homologyπ_naturality_assoc, homologyπ_singleObjHomologySelfIso_hom,
    singleObjCyclesSelfIso_hom, cyclesMap_i_assoc, P.π'_f_zero]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {q : ℕ} (a : Fin q → R) (ha : IsWeaklyRegular R (List.ofFn a))
  (hS : IsWeaklyRegular S (List.ofFn (algebraMap R S ∘ a)))

set_option backward.isDefEq.respectTransparency false in
private theorem koszulHomologyZero_augmentation (z : (KR).cycles (0 : ℤ)) :
    (projectiveResolutionHomologyZeroIso (PR)).hom ((KR).homologyπ 0 z) =
      Ideal.Quotient.mk (IR)
        (gradeZeroEquiv (((PR).cochainComplexXIso 0 0 rfl).hom ((KR).iCycles 0 z))) := by
  have h := congrArg (fun f ↦ f z) (resolutionHomologyZero_augmentation (PR))
  change _ = (PR).π.f 0 (((PR).cochainComplexXIso 0 0 rfl).hom ((KR).iCycles 0 z)) at h
  rw [projectiveResolutionOfIsWeaklyRegular_π_f_zero] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The quotient comparison induced by the localized Koszul resolution
sends the image of each coset generator to its extended coset. -/
theorem koszulQuotientExtendScalarsIso_one_tmul_mk (r : R) :
    (koszulQuotientExtendScalarsIso a ha hS).hom
        ((1 : S) ⊗ₜ[R, algebraMap R S] (Ideal.Quotient.mk (IR) r)) =
      Ideal.Quotient.mk (IS) (algebraMap R S r) := by
  let c := koszulCochainExtendScalarsIso a ha hS
  let Q := koszulQuotientExtendScalarsIso a ha hS
  let K' : CochainComplex (ModuleCat.{u} S) ℤ := (Ec).obj (KR)
  let hR := projectiveResolutionHomologyZeroIso (PR)
  let hS₀ := projectiveResolutionHomologyZeroIso (PS)
  let er := (PR).cochainComplexXIso 0 0 rfl
  let es := (PS).cochainComplexXIso 0 0 rfl
  let v := (gradeZeroEquiv (R := R) (ι := KoszulFin.{u} q)).symm r
  have hZero : ((KR).sc (0 : ℤ)).g = 0 := by
    change (KR).d (0 : ℤ) ((ComplexShape.up ℤ).next 0) = 0
    rw [CochainComplex.next, zero_add]
    exact ((KR).isZero_of_isStrictlyLE 0 1 (by decide)).eq_of_tgt _ _
  let Z := ((KR).sc (0 : ℤ)).cyclesIsoX₂ hZero
  let Z' := ((KR).sc (0 : ℤ)).mapCyclesIso (E)
  let H' := ((KR).sc (0 : ℤ)).mapHomologyIso (E)
  let z := Z.inv (er.inv v)
  let t := (1 : S) ⊗ₜ[R, algebraMap R S] z
  let z' := Z'.inv t
  let y := cyclesMap c.hom (0 : ℤ) z'
  have hz : (KR).iCycles 0 z = er.inv v := Z.toLinearEquiv.apply_symm_apply (er.inv v)
  have hr : hR.hom ((KR).homologyπ 0 z) = Ideal.Quotient.mk (IR) r := by
    have hp := koszulHomologyZero_augmentation a ha z
    change hR.hom ((KR).homologyπ 0 z) =
      Ideal.Quotient.mk (IR) (gradeZeroEquiv (er.hom ((KR).iCycles 0 z))) at hp
    rw [hz, show er.hom (er.inv v) = v from er.toLinearEquiv.apply_symm_apply v] at hp
    exact hp.trans (congrArg (Ideal.Quotient.mk (IR)) (LinearEquiv.apply_symm_apply _ _))
  have hZ : Z'.hom ≫ (E).map ((KR).iCycles 0) = K'.iCycles 0 :=
    ((KR).sc (0 : ℤ)).mapCyclesIso_hom_iCycles (E)
  have hZ' : Z'.inv ≫ K'.iCycles 0 = (E).map ((KR).iCycles 0) :=
    (congrArg (Z'.inv ≫ ·) hZ.symm).trans (Z'.inv_hom_id_assoc _)
  have hz' : K'.iCycles 0 z' = (1 : S) ⊗ₜ[R, algebraMap R S] er.inv v := by
    have hh := congrArg (fun f ↦ f t) hZ'
    change K'.iCycles 0 z' = (1 : S) ⊗ₜ[R, algebraMap R S] ((KR).iCycles 0 z) at hh
    rw [hz] at hh
    exact hh
  have hy : (KS).iCycles 0 y = es.inv (gradeCoefficientMap S 0 v) := by
    have hh := congrArg (fun f ↦ f z') (cyclesMap_i (φ := c.hom) (i := (0 : ℤ)))
    change (KS).iCycles 0 y = c.hom.f 0 (K'.iCycles 0 z') at hh
    rw [hz'] at hh
    exact hh.trans (koszulCochainExtendScalarsIso_hom_f_one_tmul a ha hS 0 v)
  have hs : hS₀.hom ((KS).homologyπ 0 y) = Ideal.Quotient.mk (IS) (algebraMap R S r) := by
    have hp := koszulHomologyZero_augmentation (algebraMap R S ∘ a) hS y
    change hS₀.hom ((KS).homologyπ 0 y) =
      Ideal.Quotient.mk (IS) (gradeZeroEquiv (es.hom ((KS).iCycles 0 y))) at hp
    rw [hy, show es.hom (es.inv (gradeCoefficientMap S 0 v)) = _ from
      es.toLinearEquiv.apply_symm_apply _] at hp
    have hCoeff : gradeZeroEquiv (gradeCoefficientMap S 0 v) = algebraMap R S r := by
      rw [gradeZeroEquiv_apply, gradeCoefficientMap_val, Finsupp.mapRange_apply, ← gradeZeroEquiv_apply]
      exact congrArg (algebraMap R S) (LinearEquiv.apply_symm_apply _ _)
    exact hp.trans (congrArg (Ideal.Quotient.mk (IS)) hCoeff)
  have hπ : (E).map ((KR).homologyπ 0) ≫ H'.inv = Z'.inv ≫ K'.homologyπ 0 :=
    mapHomologyIso_inv_homologyπ (E) ((KR).sc (0 : ℤ))
  have hQ : (E).map ((KR).homologyπ 0 ≫ hR.hom) ≫ Q.hom =
      Z'.inv ≫ cyclesMap c.hom 0 ≫ (KS).homologyπ 0 ≫ hS₀.hom := by
    change (E).map ((KR).homologyπ 0 ≫ hR.hom) ≫
      ((E).map hR.inv ≫ H'.inv) ≫ homologyMap c.hom 0 ≫ hS₀.hom = _
    have hi : (E).map hR.hom ≫ (E).map hR.inv = 𝟙 _ := ((E).mapIso hR).hom_inv_id
    rw [(E).map_comp, Category.assoc, Category.assoc, reassoc_of% hi, reassoc_of% hπ,
      homologyπ_naturality_assoc]
  have ht := congrArg (fun f ↦ f t) hQ
  change Q.hom ((1 : S) ⊗ₜ[R, algebraMap R S] (hR.hom ((KR).homologyπ 0 z))) =
    hS₀.hom ((KS).homologyπ 0 y) at ht
  rw [hr] at ht
  exact ht.trans hs

omit [Module.Flat R S] in
/-- The coefficient extension of the equation ideal is the ideal of
the mapped equations. -/
theorem koszulEquationIdeal_map :
    (IR).map (algebraMap R S) = IS := by
  rw [Ideal.map_span, ← Set.range_comp]
  rfl

end QtSelection.Geometry.Koszul
