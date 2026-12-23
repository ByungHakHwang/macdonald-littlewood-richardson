import QtSelection.Geometry.Canonical.KoszulTopDualBaseChange
import QtSelection.Geometry.Canonical.ReflectedExtProjectiveResolution

/-!
# Flat coefficient extension of top Koszul Ext
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CochainComplex HomologicalComplex
open QtSelection.Geometry.Canonical RingTheory.Sequence
open scoped ChangeOfRings TensorProduct

namespace QtSelection.Geometry.Koszul

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "E" => ModuleCat.extendScalars (algebraMap R S)
local notation "Ec" => Functor.mapHomologicalComplex (E) (ComplexShape.up ℤ)
set_option hygiene true

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

attribute [local instance] Canonical.algebraExtendScalarsAdditive

set_option backward.isDefEq.respectTransparency false in
/-- Scalar extension in a Koszul term identifies the two subset bases. -/
def gradeExtendScalarsIso (ι : Type u) (p : ℕ) :
    (E).obj (ModuleCat.of R (grade R ι p)) ≅ ModuleCat.of S (grade S ι p) :=
  extendScalarsAlongAlgebraMapIso R S (ModuleCat.of R (grade R ι p)) ≪≫
    (gradeBaseChangeEquiv (R := R) (ι := ι) S p).toModuleIso

set_option backward.isDefEq.respectTransparency false in
/-- The term comparison sends a scalar generator to the actual coefficient map. -/
theorem gradeExtendScalarsIso_one_tmul {ι : Type u} (p : ℕ) (z : grade R ι p) :
    (gradeExtendScalarsIso (R := R) (S := S) ι p).hom ((1 : S) ⊗ₜ[R, algebraMap R S] z) =
      gradeCoefficientMap S p z :=
  gradeBaseChangeEquiv_tmul_one S p z

set_option backward.isDefEq.respectTransparency false in
private theorem gradeExtendScalarsIso_comm {ι : Type u} [LinearOrder ι] (a : ι → R) (p : ℕ) :
    (E).map (ModuleCat.ofHom (gradeBoundary a p)) ≫ (gradeExtendScalarsIso (R := R) (S := S) ι p).hom =
      (gradeExtendScalarsIso (R := R) (S := S) ι (p + 1)).hom ≫
        ModuleCat.ofHom (gradeBoundary (algebraMap R S ∘ a) p) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro z
  change (gradeExtendScalarsIso (R := R) (S := S) ι p).hom
      ((1 : S) ⊗ₜ[R, algebraMap R S] (gradeBoundary a p z)) =
    gradeBoundary (algebraMap R S ∘ a) p
      ((gradeExtendScalarsIso (R := R) (S := S) ι (p + 1)).hom ((1 : S) ⊗ₜ[R, algebraMap R S] z))
  rw [gradeExtendScalarsIso_one_tmul, gradeExtendScalarsIso_one_tmul, gradeCoefficientMap_gradeBoundary]

section Cochain

variable {q : ℕ} (a : Fin q → R) (ha : IsWeaklyRegular R (List.ofFn a))
  (hS : IsWeaklyRegular S (List.ofFn (algebraMap R S ∘ a)))

local notation "PR" => projectiveResolutionOfIsWeaklyRegular a ha
local notation "PS" => projectiveResolutionOfIsWeaklyRegular (algebraMap R S ∘ a) hS
local notation "KR" => ProjectiveResolution.cochainComplex (PR)
local notation "KS" => ProjectiveResolution.cochainComplex (PS)

set_option backward.isDefEq.respectTransparency false in
private def koszulCochainTermExtendScalarsIso (i : ℤ) :
    (E).obj ((KR).X i) ≅ (KS).X i := by
  by_cases hi : i ≤ 0
  · let j := (-i).toNat
    have hj : -(j : ℤ) = i := by omega
    exact (E).mapIso ((PR).cochainComplexXIso i j hj) ≪≫
      gradeExtendScalarsIso (R := R) (S := S) (KoszulFin q) j ≪≫ ((PS).cochainComplexXIso i j hj).symm
  · exact IsZero.iso ((E).map_isZero ((KR).isZero_of_isStrictlyLE 0 i (lt_of_not_ge hi)))
      ((KS).isZero_of_isStrictlyLE 0 i (lt_of_not_ge hi))

set_option backward.isDefEq.respectTransparency false in
private theorem koszulCochainTermExtendScalarsIso_neg (j : ℕ) :
    koszulCochainTermExtendScalarsIso a ha hS (-(j : ℤ)) =
      (E).mapIso ((PR).cochainComplexXIso (-j) j rfl) ≪≫
        gradeExtendScalarsIso (R := R) (S := S) (KoszulFin q) j ≪≫
          ((PS).cochainComplexXIso (-j) j rfl).symm := by
  have h (p : ℕ) (hp : -(p : ℤ) = -(j : ℤ)) :
      (E).mapIso ((PR).cochainComplexXIso (-(j : ℤ)) p hp) ≪≫
        gradeExtendScalarsIso (R := R) (S := S) (KoszulFin q) p ≪≫
          ((PS).cochainComplexXIso (-(j : ℤ)) p hp).symm =
      (E).mapIso ((PR).cochainComplexXIso (-j) j rfl) ≪≫
        gradeExtendScalarsIso (R := R) (S := S) (KoszulFin q) j ≪≫
          ((PS).cochainComplexXIso (-j) j rfl).symm := by
    obtain rfl : p = j := by omega
    rfl
  unfold koszulCochainTermExtendScalarsIso
  rw [dite_eq_left (show -(j : ℤ) ≤ 0 by omega)]
  exact h _ _

set_option backward.isDefEq.respectTransparency false in
/-- The localization of the actual Koszul cochain resolution is the
Koszul cochain resolution of the extended equations. -/
def koszulCochainExtendScalarsIso : (Ec).obj (KR) ≅ (KS) := by
  refine HomologicalComplex.Hom.isoOfComponents (koszulCochainTermExtendScalarsIso a ha hS) ?_
  intro i j hij
  by_cases hi : i ≤ 0
  · by_cases hj : j ≤ 0
    · obtain ⟨p, rfl⟩ := Int.exists_eq_neg_ofNat hi
      obtain ⟨r, rfl⟩ := Int.exists_eq_neg_ofNat hj
      have hij' : -(p : ℤ) + 1 = -(r : ℤ) := hij
      have hp : p = r + 1 := by omega
      subst p
      let er₁ := (PR).cochainComplexXIso (-(r + 1 : ℕ) : ℤ) (r + 1) rfl
      let er₀ := (PR).cochainComplexXIso (-(r : ℤ)) r rfl
      let es₀ := (PS).cochainComplexXIso (-(r : ℤ)) r rfl
      have hdR : (PR).complex.d (r + 1) r = ModuleCat.ofHom (gradeBoundary (finEquations a) r) :=
        complex_d_succ (finEquations a) r
      have hdS : (PS).complex.d (r + 1) r =
          ModuleCat.ofHom (gradeBoundary (algebraMap R S ∘ finEquations a) r) :=
        complex_d_succ (finEquations (algebraMap R S ∘ a)) r
      change (koszulCochainTermExtendScalarsIso a ha hS (-(r + 1 : ℕ) : ℤ)).hom ≫
          (KS).d (-(r + 1 : ℕ) : ℤ) (-(r : ℤ)) =
        (E).map ((KR).d (-(r + 1 : ℕ) : ℤ) (-(r : ℤ))) ≫
          (koszulCochainTermExtendScalarsIso a ha hS (-(r : ℤ))).hom
      rw [koszulCochainTermExtendScalarsIso_neg, koszulCochainTermExtendScalarsIso_neg,
        (PR).cochainComplex_d _ _ (r + 1) r rfl rfl, (PS).cochainComplex_d _ _ (r + 1) r rfl rfl,
        hdR, hdS]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
        Category.assoc, Iso.inv_hom_id_assoc]
      have hCancel : (E).map er₀.inv ≫ (E).map er₀.hom = 𝟙 _ := (E).mapIso er₀ |>.inv_hom_id
      rw [reassoc_of% hCancel]
      simpa only [Category.assoc] using congrArg (fun f ↦ (E).map er₁.hom ≫ f ≫ es₀.inv)
        (gradeExtendScalarsIso_comm (R := R) (S := S) (finEquations a) r).symm
    · exact ((KS).isZero_of_isStrictlyLE 0 j (lt_of_not_ge hj)).eq_of_tgt _ _
  · exact ((E).map_isZero ((KR).isZero_of_isStrictlyLE 0 i (lt_of_not_ge hi))).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
/-- The cochain localization carries scalar generators to the actual map
on subset coefficients, with the standard projective-resolution indexing. -/
theorem koszulCochainExtendScalarsIso_hom_f_one_tmul (j : ℕ) (z : grade R (KoszulFin.{u} q) j) :
    (koszulCochainExtendScalarsIso a ha hS).hom.f (-(j : ℤ))
        ((1 : S) ⊗ₜ[R, algebraMap R S] ((PR).cochainComplexXIso (-j) j rfl).inv z) =
      ((PS).cochainComplexXIso (-j) j rfl).inv (gradeCoefficientMap S j z) := by
  let er := (PR).cochainComplexXIso (-j) j rfl
  let es := (PS).cochainComplexXIso (-j) j rfl
  change (koszulCochainTermExtendScalarsIso a ha hS (-(j : ℤ))).hom
      ((1 : S) ⊗ₜ[R, algebraMap R S] er.inv z) = _
  rw [koszulCochainTermExtendScalarsIso_neg]
  have hz : er.hom (er.inv z) = z := er.toLinearEquiv.apply_symm_apply z
  change es.inv ((gradeExtendScalarsIso (R := R) (S := S) (KoszulFin q) j).hom
    ((1 : S) ⊗ₜ[R, algebraMap R S] er.hom (er.inv z))) = _
  rw [hz, gradeExtendScalarsIso_one_tmul]

end Cochain

section Flat

variable [Module.Flat R S]
variable {q : ℕ} (a : Fin q → R) (ha : IsWeaklyRegular R (List.ofFn a))
  (hS : IsWeaklyRegular S (List.ofFn (algebraMap R S ∘ a)))

private abbrev equationQuotientModule (a : Fin q → R) :=
  ModuleCat.of R (R ⧸ Ideal.span (Set.range (finEquations a)))

local notation "PR" => projectiveResolutionOfIsWeaklyRegular a ha
local notation "PS" => projectiveResolutionOfIsWeaklyRegular (algebraMap R S ∘ a) hS
local notation "KR" => ProjectiveResolution.cochainComplex (PR)
local notation "KS" => ProjectiveResolution.cochainComplex (PS)
local notation "QR" => equationQuotientModule a
local notation "QS" => equationQuotientModule (algebraMap R S ∘ a)

local instance koszulCochainTermFinite :
    ∀ i : ℤ, Module.Finite R ((KR).X i) := by
  let _ (j : ℕ) : Module.Finite R ((PR).complex.X j) :=
    (projectiveResolutionOfIsWeaklyRegular_finite_free a ha j).1
  exact projectiveResolution_cochainComplex_finite (PR)

local instance koszulCochainTermProjective :
    ∀ i : ℤ, Module.Projective R ((KR).X i) :=
  fun i ↦ ((KR).X i).projective_of_module_projective

set_option backward.isDefEq.respectTransparency false in
/-- The Koszul cochain localization induces the quotient comparison
over the extended coefficient ring through the actual augmentations. -/
def koszulQuotientExtendScalarsIso : (E).obj (QR) ≅ QS :=
  (extendedCochainHomologyZeroIso R S (KR) (QR) (projectiveResolutionHomologyZeroIso (PR))).symm ≪≫
    homologyMapIso (koszulCochainExtendScalarsIso a ha hS) 0 ≪≫
    projectiveResolutionHomologyZeroIso (PS)

set_option backward.isDefEq.respectTransparency false in
/-- Flat base change of Ext with the quotient by the localized equations
as the first argument. -/
def koszulExtFlatBaseChangeIso (k : ℕ) :
    (E).obj (ModuleCat.of R (Ext (QR) (ModuleCat.of R R) k)) ≅
      ModuleCat.of S (Ext (QS) (ModuleCat.of S S) k) := by
  let F := (linearExtFunctor S (ModuleCat.{u} S) k).flip.obj (ModuleCat.of S S)
  exact extDualFlatBaseChangeIso R S (KR) 0 (QR) k (projectiveResolutionHomologyZeroIso (PR)) ≪≫
    F.mapIso (koszulQuotientExtendScalarsIso a ha hS).symm.op

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2000 in
/-- The quotient comparison transports a class by extending its
reflected cocycle and identifying the extended Koszul resolution. -/
theorem koszulExtFlatBaseChangeIso_hom_tmul (k : ℕ) (s : S)
    (z : (cochainLinearDual (KR)).cycles (k : ℤ)) :
    (koszulExtFlatBaseChangeIso a ha hS k).hom
        (s ⊗ₜ[R, algebraMap R S]
          (extLinearEquivOfBoundedReflectedDual (KR) 0 (QR) k (projectiveResolutionHomologyZeroIso (PR))).symm
            ((cochainLinearDual (KR)).homologyπ (k : ℤ) z)) =
      (extLinearEquivOfBoundedReflectedDual (KS) 0 (QS) k (projectiveResolutionHomologyZeroIso (PS))).symm
        ((cochainLinearDual (KS)).homologyπ (k : ℤ)
          (cyclesMap (cochainLinearDualMap (koszulCochainExtendScalarsIso a ha hS).inv) (k : ℤ)
            ((cochainLinearDualExtendScalarsCyclesIso R S (KR) k).hom (s ⊗ₜ[R, algebraMap R S] z)))) := by
  let c := koszulCochainExtendScalarsIso a ha hS
  let Q := koszulQuotientExtendScalarsIso a ha hS
  let hR := projectiveResolutionHomologyZeroIso (PR)
  let hS₀ := projectiveResolutionHomologyZeroIso (PS)
  let hA := extendedCochainHomologyZeroIso R S (KR) (QR) hR
  let I := homologyMapIso c (0 : ℤ)
  have hQ : homologyMap c.inv 0 ≫ hA.hom = hS₀.hom ≫ Q.inv := by
    change I.inv ≫ hA.hom = hS₀.hom ≫ ((hA.symm ≪≫ I ≪≫ hS₀).inv)
    simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc]
  let w := (cochainLinearDualExtendScalarsCyclesIso R S (KR) k).hom (s ⊗ₜ[R, algebraMap R S] z)
  let y := (cochainLinearDual ((Ec).obj (KR))).homologyπ (k : ℤ) w
  let K' : CochainComplex (ModuleCat.{u} S) ℤ := (Ec).obj (KR)
  let _ : K'.IsStrictlyLE 0 := isStrictlyLE_of_iso c.symm 0
  let _ : K'.IsGE 0 := isGE_of_iso c.symm 0
  let _ : K'.IsLE 0 := isLE_of_iso c.symm 0
  let _ (i : ℤ) : Projective (K'.X i) := Projective.of_iso (HomologicalComplex.Hom.isoApp c i).symm
    (inferInstanceAs (Projective ((KS).X i)))
  let eR := extLinearEquivOfBoundedReflectedDual (KR) 0 (QR) k hR
  let eA := extLinearEquivOfBoundedReflectedDual K' 0 ((E).obj (QR)) k hA
  let eS := extLinearEquivOfBoundedReflectedDual (KS) 0 (QS) k hS₀
  change (Ext.mk₀ Q.inv).comp
      ((extDualFlatBaseChangeIso R S (KR) 0 (QR) k hR).hom
        (s ⊗ₜ[R, algebraMap R S] (eR.symm ((cochainLinearDual (KR)).homologyπ (k : ℤ) z)))) (zero_add k) =
    eS.symm ((cochainLinearDual (KS)).homologyπ (k : ℤ) (cyclesMap (cochainLinearDualMap c.inv) (k : ℤ) w))
  have hBase : (extDualFlatBaseChangeIso R S (KR) 0 (QR) k hR).hom
      (s ⊗ₜ[R, algebraMap R S] (eR.symm ((cochainLinearDual (KR)).homologyπ (k : ℤ) z))) = eA.symm y :=
    extDualFlatBaseChangeIso_hom_tmul R S (KR) 0 (QR) k hR s z
  rw [hBase]
  apply eS.injective
  rw [eS.apply_symm_apply]
  have hExt : eS ((Ext.mk₀ Q.inv).comp (eA.symm y) (zero_add k)) =
      homologyMap (cochainLinearDualMap c.inv) (k : ℤ) (eA (eA.symm y)) :=
    extLinearEquivOfBoundedReflectedDual_precomp (KS) K' 0 0 (QS) ((E).obj (QR))
      k hS₀ hA c.inv Q.inv hQ (eA.symm y)
  rw [hExt, eA.apply_symm_apply]
  exact congrArg (fun f ↦ f w) (homologyπ_naturality (φ := cochainLinearDualMap c.inv) (i := (k : ℤ)))

end Flat

section Top

variable {n : ℕ} (a : Fin (n + 1) → R) (ha : IsWeaklyRegular R (List.ofFn a))
  (hS : IsWeaklyRegular S (List.ofFn (algebraMap R S ∘ a)))

local notation "PR" => projectiveResolutionOfIsWeaklyRegular a ha
local notation "PS" => projectiveResolutionOfIsWeaklyRegular (algebraMap R S ∘ a) hS
local notation "KR" => ProjectiveResolution.cochainComplex (PR)
local notation "KS" => ProjectiveResolution.cochainComplex (PS)
local notation "qTop" => (n + 1)

private abbrev reflectedDegreeSign (j : ℕ) : ℤˣ :=
  (((j : ℤ) * ((j : ℤ) + 1)) / 2).negOnePow

set_option backward.isDefEq.respectTransparency false in
/-- The normalized top Koszul cocycle as an actual reflected cycle. -/
def topKoszulReflectedCycle (r : R) : (cochainLinearDual (KR)).cycles (qTop : ℤ) :=
  projectiveResolutionReflectedCycle (PR) (topKoszulCocycle a ha r) (n + 2) rfl
    (topKoszulCocycle_closed a ha r)

set_option backward.isDefEq.respectTransparency false in
private theorem topKoszulReflectedCycle_eval (r : R) (z : grade R (KoszulFin.{u} qTop) qTop) :
    (show Module.Dual R ((KR).X (-(qTop : ℤ))) from
        (cochainLinearDual (KR)).iCycles (qTop : ℤ) (topKoszulReflectedCycle a ha r))
      (((PR).cochainComplexXIso (-(qTop : ℤ)) qTop rfl).inv z) =
        reflectedDegreeSign qTop • (topKoszulCocycle a ha r) z := by
  let e := (PR).cochainComplexXIso (-(qTop : ℤ)) qTop rfl
  have h := projectiveResolutionReflectedCycle_iCycles (PR) (topKoszulCocycle a ha r)
    (n + 2) rfl (topKoszulCocycle_closed a ha r)
  have he := congrArg (fun f : Module.Dual R ((KR).X (-(qTop : ℤ))) ↦ f (e.inv z)) h
  rw [Units.smul_def] at he
  change _ = (reflectedDegreeSign qTop : ℤ) • (topKoszulCocycle a ha r) (e.hom (e.inv z)) at he
  have hz : e.hom (e.inv z) = z := e.toLinearEquiv.apply_symm_apply z
  rw [hz] at he
  exact he

variable [Module.Flat R S]

local instance topKoszulCochainTermFinite : ∀ i : ℤ, Module.Finite R ((KR).X i) := by
  let _ (j : ℕ) : Module.Finite R ((PR).complex.X j) :=
    (projectiveResolutionOfIsWeaklyRegular_finite_free a ha j).1
  exact projectiveResolution_cochainComplex_finite (PR)

local instance topKoszulCochainTermProjective : ∀ i : ℤ, Module.Projective R ((KR).X i) :=
  fun i ↦ ((KR).X i).projective_of_module_projective

set_option backward.isDefEq.respectTransparency false in
/-- Scalar extension sends the actual top reflected cycle to the cycle
of the extended equations with the extended volume coefficient. -/
theorem topKoszulReflectedCycle_baseChange (r : R) :
    cyclesMap (cochainLinearDualMap (koszulCochainExtendScalarsIso a ha hS).inv) (qTop : ℤ)
      ((cochainLinearDualExtendScalarsCyclesIso R S (KR) qTop).hom
        ((1 : S) ⊗ₜ[R, algebraMap R S] (topKoszulReflectedCycle a ha r))) =
      topKoszulReflectedCycle (algebraMap R S ∘ a) hS (algebraMap R S r) := by
  let c := koszulCochainExtendScalarsIso a ha hS
  let j : ℤ := (qTop : ℕ)
  let zR := topKoszulReflectedCycle a ha r
  let zS := topKoszulReflectedCycle (algebraMap R S ∘ a) hS (algebraMap R S r)
  let w := (cochainLinearDualExtendScalarsCyclesIso R S (KR) j).hom
    ((1 : S) ⊗ₜ[R, algebraMap R S] zR)
  let eR := (PR).cochainComplexXIso (-j) qTop rfl
  let eS := (PS).cochainComplexXIso (-j) qTop rfl
  let f := cochainLinearDualMap c.inv
  let D := cochainLinearDual (KS)
  let D' := cochainLinearDual ((Ec).obj (KR))
  let m := D.iCycles j
  have hm : Function.Injective m := (ModuleCat.mono_iff_injective m).mp inferInstance
  change cyclesMap f j w = zS
  apply hm
  change (show Module.Dual S ((KS).X (-j)) from m (cyclesMap f j w)) =
    (show Module.Dual S ((KS).X (-j)) from m zS)
  let b := (gradeBasis S (KoszulFin.{u} qTop) qTop).map eS.toLinearEquiv.symm
  apply b.ext
  intro t
  have hIncl : m (cyclesMap f j w) = f.f j (D'.iCycles j w) :=
    congrArg (fun g ↦ g w) (cyclesMap_i (φ := f) (i := j))
  rw [hIncl]
  let x := gradeBasis R (KoszulFin.{u} qTop) qTop t
  let x' := gradeBasis S (KoszulFin.{u} qTop) qTop t
  let τ := (HomologicalComplex.Hom.isoApp c (-j)).toLinearEquiv
  have ht : τ ((1 : S) ⊗ₜ[R, algebraMap R S] eR.inv x) = eS.inv x' := by
    change c.hom.f (-j) ((1 : S) ⊗ₜ[R, algebraMap R S] eR.inv x) = _
    exact (koszulCochainExtendScalarsIso_hom_f_one_tmul a ha hS qTop x).trans
      (congrArg (fun v ↦ eS.inv v) (gradeCoefficientMap_basis S qTop t))
  have hInv : c.inv.f (-j) (eS.inv x') = (1 : S) ⊗ₜ[R, algebraMap R S] eR.inv x :=
    τ.symm_apply_eq.mpr ht.symm
  change (show Module.Dual S (((Ec).obj (KR)).X (-j)) from D'.iCycles j w)
      (c.inv.f (-j) (eS.inv x')) =
    (show Module.Dual S ((KS).X (-j)) from m zS) (eS.inv x')
  rw [hInv]
  have hEval := cochainLinearDualExtendScalarsCyclesIso_hom_tmul_eval R S (KR) j
    (1 : S) (1 : S) zR (eR.inv x)
  change (show Module.Dual S (((Ec).obj (KR)).X (-j)) from D'.iCycles j w)
      ((1 : S) ⊗ₜ[R, algebraMap R S] eR.inv x) =
    (1 : S) * 1 * algebraMap R S
      ((show Module.Dual R ((KR).X (-j)) from (cochainLinearDual (KR)).iCycles j zR) (eR.inv x)) at hEval
  rw [hEval, one_mul, one_mul]
  have hR₀ : (show Module.Dual R ((KR).X (-j)) from (cochainLinearDual (KR)).iCycles j zR)
      (eR.inv x) = reflectedDegreeSign qTop • (topKoszulCocycle a ha r) x :=
    topKoszulReflectedCycle_eval a ha r x
  have hS₀ : (show Module.Dual S ((KS).X (-j)) from m zS) (eS.inv x') =
      reflectedDegreeSign qTop • (topKoszulCocycle (algebraMap R S ∘ a) hS (algebraMap R S r)) x' :=
    topKoszulReflectedCycle_eval (algebraMap R S ∘ a) hS (algebraMap R S r) x'
  have hCoeff : topKoszulCocycle (algebraMap R S ∘ a) hS (algebraMap R S r) x' =
      algebraMap R S (topKoszulCocycle a ha r x) := by
    simpa only [x, x', gradeCoefficientMap_basis] using topKoszulCocycle_coefficientMap a ha hS r x
  have hSign : algebraMap R S (reflectedDegreeSign qTop • (topKoszulCocycle a ha r) x) =
      reflectedDegreeSign qTop • algebraMap R S ((topKoszulCocycle a ha r) x) := by
    simpa only [Units.smul_def] using map_zsmul (algebraMap R S)
      (reflectedDegreeSign qTop : ℤ) ((topKoszulCocycle a ha r) x)
  exact (congrArg (algebraMap R S) hR₀).trans (hSign.trans
    ((congrArg (reflectedDegreeSign qTop • ·) hCoeff.symm).trans hS₀.symm))

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2200 in
/-- Flat base change of the actual top Koszul Ext class preserves its
normalization on the ordered volume. -/
theorem topKoszulExtClass_baseChange (r : R) :
    (koszulExtFlatBaseChangeIso a ha hS qTop).hom
      ((1 : S) ⊗ₜ[R, algebraMap R S] (topKoszulExtClass a ha r)) =
        topKoszulExtClass (algebraMap R S ∘ a) hS (algebraMap R S r) := by
  let eR := extLinearEquivOfBoundedReflectedDual (KR) 0 (equationQuotientModule a) qTop
    (projectiveResolutionHomologyZeroIso (PR))
  let eS := extLinearEquivOfBoundedReflectedDual (KS) 0 (equationQuotientModule (algebraMap R S ∘ a))
    qTop (projectiveResolutionHomologyZeroIso (PS))
  have hR : eR (topKoszulExtClass a ha r) =
      (cochainLinearDual (KR)).homologyπ (qTop : ℤ) (topKoszulReflectedCycle a ha r) :=
    extLinearEquivOfBoundedReflectedDual_extMk (PR) (topKoszulCocycle a ha r) (n + 2) rfl
      (topKoszulCocycle_closed a ha r)
  have hS₀ : eS (topKoszulExtClass (algebraMap R S ∘ a) hS (algebraMap R S r)) =
      (cochainLinearDual (KS)).homologyπ (qTop : ℤ)
        (topKoszulReflectedCycle (algebraMap R S ∘ a) hS (algebraMap R S r)) :=
    extLinearEquivOfBoundedReflectedDual_extMk (PS)
      (topKoszulCocycle (algebraMap R S ∘ a) hS (algebraMap R S r)) (n + 2) rfl
        (topKoszulCocycle_closed (algebraMap R S ∘ a) hS (algebraMap R S r))
  have h := koszulExtFlatBaseChangeIso_hom_tmul a ha hS qTop 1 (topKoszulReflectedCycle a ha r)
  change (koszulExtFlatBaseChangeIso a ha hS qTop).hom
      ((1 : S) ⊗ₜ[R, algebraMap R S] (eR.symm ((cochainLinearDual (KR)).homologyπ (qTop : ℤ)
        (topKoszulReflectedCycle a ha r)))) = _ at h
  rw [← hR, eR.symm_apply_apply] at h
  have hc := congrArg (fun z : (cochainLinearDual (KS)).cycles (qTop : ℤ) ↦
    eS.symm ((cochainLinearDual (KS)).homologyπ (qTop : ℤ) z)) (topKoszulReflectedCycle_baseChange a ha hS r)
  exact h.trans (hc.trans ((eS.symm_apply_eq).mpr hS₀.symm))

end Top

end QtSelection.Geometry.Koszul
