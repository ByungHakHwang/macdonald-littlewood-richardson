import QtSelection.Geometry.Character.GraphClosureEmptyInputAmbient
import QtSelection.Geometry.Character.GraphClosureEmptyInputMatchingIdeal
import QtSelection.Geometry.Character.GraphClosureGlobalSignChartQuotient

/-!
# Affine matching charts with one nonempty input

Over a pair of Ferrers charts, the ordered input is the actual ordered
fiber over the first Hilbert chart. The ordered matching is its quotient
by the output label relations.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 1024

private abbrev specSectionsMap {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : X ⟶ Spec R) : R ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso R).inv ≫ f.appTop

private theorem specSectionsMap_comp {X : Scheme.{u}} {R T : CommRingCat.{u}}
    (f : X ⟶ Spec T) (r : R ⟶ T) :
    specSectionsMap (f ≫ Spec.map r) = r ≫ specSectionsMap f := by
  unfold specSectionsMap
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]

/-- Coefficients and label variables determine a morphism into an affine polynomial spectrum. -/
private theorem polynomialSpec_hom_ext {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    {ι : Type u} {X : Scheme.{u}} {a b : X ⟶ Spec (CommRingCat.of (MvPolynomial ι R))}
    (hCoeff : a ≫ Spec.algebraMap R (MvPolynomial ι R) = b ≫ Spec.algebraMap R (MvPolynomial ι R))
    (hLabels : a ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := ι) (algebraMap K R))) =
      b ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := ι) (algebraMap K R)))) : a = b := by
  have eq : (specSectionsMap a).hom = (specSectionsMap b).hom := by
    have hc := congrArg specSectionsMap hCoeff
    have hl := congrArg specSectionsMap hLabels
    rw [Spec.algebraMap, specSectionsMap_comp, specSectionsMap_comp] at hc
    rw [specSectionsMap_comp, specSectionsMap_comp] at hl
    apply MvPolynomial.ringHom_ext
    · intro r
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc) r
    · intro i
      have hi := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hl) (MvPolynomial.X i)
      simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
        MvPolynomial.map_X] using hi
  have eq' : a.appTop = b.appTop := (cancel_epi (Scheme.ΓSpecIso _).inv).mp (CommRingCat.hom_ext eq)
  apply (cancel_mono (Spec (CommRingCat.of (MvPolynomial ι R))).toSpecΓ).mp
  rw [Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality, eq']

section Affine

variable (P A C : Type u) [CommRing P] [CommRing A] [CommRing C] [Algebra P A] [Algebra P C]

private def affineMatchingIso (hb : Function.Surjective (algebraMap P C)) :
    pullback (Spec.algebraMap P A) (Spec.algebraMap P C) ≅
      Spec (CommRingCat.of (A ⧸ orderedMatchingIdeal P A C)) :=
  pullbackSpecIso P A C ≪≫
    Scheme.Spec.mapIso (orderedMatchingEquiv P A C hb).symm.toRingEquiv.toCommRingCatIso.op

private theorem affineMatchingIso_inv_fst (hb : Function.Surjective (algebraMap P C)) :
    (affineMatchingIso P A C hb).inv ≫ pullback.fst (Spec.algebraMap P A) (Spec.algebraMap P C) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (orderedMatchingIdeal P A C))) := by
  rw [affineMatchingIso, Iso.trans_inv, Category.assoc, pullbackSpecIso_inv_fst]
  change Spec.map (CommRingCat.ofHom (orderedMatchingEquiv P A C hb).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := P))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f : A →+* (A ⧸ orderedMatchingIdeal P A C) ↦ Spec.map (CommRingCat.ofHom f))
  apply RingHom.ext
  intro a
  change orderedMatchingEquiv P A C hb (a ⊗ₜ[P] (1 : C)) = _
  simpa only [map_one, mul_one] using orderedMatchingEquiv_tmul P A C hb a (1 : P)

end Affine

variable (K : Type u) [Field K] {n : ℕ} (D L : FerrersIndex.{u} n)
  (R : Type u) [CommRing R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]

local notation "A" => orderedChartFiberRing K D R
local notation "C" => orderedChartFiberRing K L R
local notation "P" => OrderedCoordinateRing R n
local notation "J" => singleOrderedChartMatchingIdeal K D L R
local notation "baseIn" => Spec.algebraMap R A
local notation "baseOut" => Spec.algebraMap R C
local notation "baseMatch" => Spec.algebraMap R (A ⧸ J)
local notation "q" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))

private abbrev evaluationSpec (F : FerrersIndex.{u} n)
    [Algebra (CoordinateRing K (ferrersWords F)) R] :
    Spec (CommRingCat.of (orderedChartFiberRing K F R)) ⟶ Spec (CommRingCat.of P) :=
  Spec.map (CommRingCat.ofHom (orderedChartFiberEval K F R).toRingHom)

@[reassoc]
private theorem evaluationSpec_toBase (F : FerrersIndex.{u} n)
    [Algebra (CoordinateRing K (ferrersWords F)) R] :
    evaluationSpec K R F ≫ Spec.algebraMap R P = Spec.algebraMap R (orderedChartFiberRing K F R) :=
  spec_algHom_comp_algebraMap (orderedChartFiberEval K F R)

private def singleMatchingIso : pullback (evaluationSpec K R D) (evaluationSpec K R L) ≅
    Spec (CommRingCat.of (A ⧸ J)) :=
  affineMatchingIso P A C (orderedChartFiberEval_surjective K L R)

private theorem singleMatchingIso_inv_fst :
    (singleMatchingIso K D L R).inv ≫ pullback.fst (evaluationSpec K R D) (evaluationSpec K R L) = q :=
  affineMatchingIso_inv_fst P A C (orderedChartFiberEval_surjective K L R)

private def singleMatchingOutput : Spec (CommRingCat.of (A ⧸ J)) ⟶ Spec (CommRingCat.of C) :=
  (singleMatchingIso K D L R).inv ≫ pullback.snd (evaluationSpec K R D) (evaluationSpec K R L)

local notation "qOut" => singleMatchingOutput K D L R

private theorem singleMatching_isPullback :
    IsPullback q qOut (evaluationSpec K R D) (evaluationSpec K R L) := by
  let e := singleMatchingIso K D L R
  refine IsPullback.of_iso_pullback ⟨?_⟩ e.symm (singleMatchingIso_inv_fst K D L R) rfl
  rw [← singleMatchingIso_inv_fst K D L R, singleMatchingOutput, Category.assoc,
    Category.assoc, pullback.condition]

private theorem singleMatchingInput_toBase : q ≫ baseIn = baseMatch := spec_algebraMap_comp _ _ _

private theorem singleMatchingOutput_toBase : qOut ≫ baseOut = baseMatch := by
  rw [← evaluationSpec_toBase K R L, ← Category.assoc,
    ← (singleMatching_isPullback K D L R).w, Category.assoc, evaluationSpec_toBase,
    singleMatchingInput_toBase]

variable [Algebra ℚ K] [Algebra K R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
  (hn : 0 < n)

local notation "f" => ferrersToBase K hn
local notation "p" => isospectralToHilbert K hn
local notation "o" => isospectralToOrderedPoints K hn

private abbrev singleHilbertPoint (F : FerrersIndex.{u} n)
    [Algebra (CoordinateRing K (ferrersWords F)) R] :
    Spec (CommRingCat.of R) ⟶ ferrersScheme K hn :=
  Spec.algebraMap (CoordinateRing K (ferrersWords F)) R ≫ ferrersChartInclusion K hn F

omit [Algebra ℚ K] in
private theorem singleHilbertPoint_toBase (F : FerrersIndex.{u} n)
    [Algebra (CoordinateRing K (ferrersWords F)) R]
    [IsScalarTower K (CoordinateRing K (ferrersWords F)) R] :
    singleHilbertPoint K R hn F ≫ f = Spec.algebraMap K R := by
  rw [singleHilbertPoint, Category.assoc,
    chartInGlued_comp_gluedToBase K ferrersWords (ferrersWords_hasOne hn) F]
  exact spec_algebraMap_comp _ _ _

/-- The two coefficient charts give the affine point of the normalized ambient product. -/
abbrev emptyInputHilbertChart : Spec (CommRingCat.of R) ⟶ emptyInputGraphAmbient K hn :=
  hilbertChartInputPair K D L R hn hn

local notation "c" => emptyInputHilbertChart K D L R hn

omit [Algebra ℚ K] in
@[reassoc (attr := simp)]
private theorem emptyInputHilbertChart_fst :
    c ≫ pullback.fst f f = singleHilbertPoint K R hn D := pullback.lift_fst _ _ _

omit [Algebra ℚ K] in
@[reassoc (attr := simp)]
private theorem emptyInputHilbertChart_snd :
    c ≫ pullback.snd f f = singleHilbertPoint K R hn L := pullback.lift_snd _ _ _

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
omit [Algebra ℚ K] in
/-- On the tensor of the two original coefficient rings, the point is their open chart. -/
theorem emptyInputHilbertChart_eq_chartPairInclusion :
    emptyInputHilbertChart K D L (PairRing K D L) hn = chartPairInclusion K D L hn hn := by
  apply pullback.hom_ext
  · exact (emptyInputHilbertChart_fst K D L (PairRing K D L) hn).trans
      (chartPairInclusion_fst K D L hn hn).symm
  · exact (emptyInputHilbertChart_snd K D L (PairRing K D L) hn).trans
      (chartPairInclusion_snd K D L hn hn).symm

/-- The native ordered fiber morphism associated with one Hilbert chart. -/
def emptyInputOrderedFiberChart (F : FerrersIndex.{u} n)
    [Algebra (CoordinateRing K (ferrersWords F)) R] :
    Spec (CommRingCat.of (orderedChartFiberRing K F R)) ⟶ isospectralHilbertScheme K hn :=
  (isospectralChartFiberCoordinateIso K F R hn).inv ≫ pullback.snd (singleHilbertPoint K R hn F) p

omit [Algebra K R] in
/-- The native ordered fiber chart is Cartesian over the corresponding Hilbert point. -/
theorem emptyInputOrderedFiberChart_isPullback (F : FerrersIndex.{u} n)
    [Algebra (CoordinateRing K (ferrersWords F)) R] :
    IsPullback (Spec.algebraMap R (orderedChartFiberRing K F R)) (emptyInputOrderedFiberChart K R hn F)
      (singleHilbertPoint K R hn F) p := by
  let e := isospectralChartFiberCoordinateIso K F R hn
  refine IsPullback.of_iso_pullback ⟨?_⟩ e.symm (isospectralChartFiberCoordinateIso_inv_fst K F R hn) rfl
  rw [← isospectralChartFiberCoordinateIso_inv_fst K F R hn, emptyInputOrderedFiberChart,
    Category.assoc, Category.assoc, pullback.condition]

private abbrev labelCoefficientSpec (d : ℕ) :
    Spec (CommRingCat.of (OrderedCoordinateRing R d)) ⟶ orderedPointSpace K d :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap K R)))

local notation "fromLabels" => labelCoefficientSpec K R n

@[reassoc]
private theorem evaluationSpec_toLabels (F : FerrersIndex.{u} n)
    [Algebra (CoordinateRing K (ferrersWords F)) R]
    [IsScalarTower K (CoordinateRing K (ferrersWords F)) R] :
    evaluationSpec K R F ≫ fromLabels = emptyInputOrderedFiberChart K R hn F ≫ o := by
  rw [emptyInputOrderedFiberChart, Category.assoc, isospectralChartFiberCoordinateIso_inv_toOrderedPoints]
  rw [evaluationSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun h ↦ Spec.map (CommRingCat.ofHom h))
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, orderedChartFiberEval, MvPolynomial.aeval_C, orderedChartFiberProjectionRingHom_C]
  · intro i
    simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, orderedChartFiberEval, MvPolynomial.aeval_X, orderedChartFiberProjectionRingHom_X]

local notation "forgetIn" => emptyInputOrderedInputsToAmbient K hn
local notation "forgetMatch" => emptyInputOrderedMatchingToAmbient K hn
local notation "orderedIn" => emptyInputOrderedFiberChart K R hn D
local notation "orderedOut" => emptyInputOrderedFiberChart K R hn L

private theorem orderedInputChart_over_base : orderedIn ≫ isospectralToBase K hn =
    (baseIn ≫ singleHilbertPoint K R hn L) ≫ f := by
  have hw := (emptyInputOrderedFiberChart_isPullback K R hn D).w
  calc
    _ = (orderedIn ≫ p) ≫ f := (Category.assoc _ _ _).symm
    _ = (baseIn ≫ singleHilbertPoint K R hn D) ≫ f := congrArg (fun k ↦ k ≫ f) hw.symm
    _ = baseIn ≫ Spec.algebraMap K R := by rw [Category.assoc, singleHilbertPoint_toBase]
    _ = _ := by rw [Category.assoc, singleHilbertPoint_toBase]

/-- The single ordered input fiber, as a chart of the native input product. -/
def emptyInputOrderedInputChart : Spec (CommRingCat.of A) ⟶ emptyInputOrderedInputs K hn :=
  pullback.lift orderedIn (baseIn ≫ singleHilbertPoint K R hn L) (orderedInputChart_over_base K D L R hn)

@[reassoc (attr := simp)]
theorem emptyInputOrderedInputChart_toInput :
    emptyInputOrderedInputChart K D L R hn ≫ pullback.fst (isospectralToBase K hn) f = orderedIn :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem emptyInputOrderedInputChart_toOutput :
    emptyInputOrderedInputChart K D L R hn ≫ pullback.snd (isospectralToBase K hn) f =
      baseIn ≫ singleHilbertPoint K R hn L := pullback.lift_snd _ _ _

theorem emptyInputOrderedInputChart_toAmbient :
    emptyInputOrderedInputChart K D L R hn ≫ forgetIn = baseIn ≫ c := by
  apply pullback.hom_ext
  · simpa only [Category.assoc, emptyInputOrderedInputsToAmbient_fst,
      emptyInputOrderedInputChart_toInput_assoc, emptyInputHilbertChart_fst] using
      (emptyInputOrderedFiberChart_isPullback K R hn D).w.symm
  · simp only [Category.assoc, emptyInputOrderedInputsToAmbient_snd,
      emptyInputOrderedInputChart_toOutput, emptyInputHilbertChart_snd]

private theorem emptyInputInputsProjection_isPullback :
    IsPullback forgetIn (pullback.fst (isospectralToBase K hn) f) (pullback.fst f f) p := by
  exact (IsPullback.paste_horiz_iff (IsPullback.of_hasPullback f f).flip (by simp)).mp
    (by simpa using (IsPullback.of_hasPullback (p ≫ f) f).flip)

/-- The input chart is the Cartesian affine description of the native direct image. -/
theorem emptyInputOrderedInputChart_isPullback :
    IsPullback baseIn (emptyInputOrderedInputChart K D L R hn) c forgetIn := by
  have H : IsPullback baseIn
      (emptyInputOrderedInputChart K D L R hn ≫ pullback.fst (isospectralToBase K hn) f)
      (c ≫ pullback.fst f f) p := by
    simpa only [emptyInputOrderedInputChart_toInput, emptyInputHilbertChart_fst] using
      emptyInputOrderedFiberChart_isPullback K R hn D
  exact H.of_bot (emptyInputOrderedInputChart_toAmbient K D L R hn).symm
    (emptyInputInputsProjection_isPullback K hn)

/-- The quotient chart in the native ordered matching scheme. -/
def emptyInputOrderedMatchingChart : Spec (CommRingCat.of (A ⧸ J)) ⟶ emptyInputOrderedMatching K hn :=
  pullback.lift (q ≫ orderedIn) (qOut ≫ orderedOut) (by
    rw [Category.assoc, Category.assoc, ← evaluationSpec_toLabels K R hn D,
      ← evaluationSpec_toLabels K R hn L, ← Category.assoc, ← Category.assoc,
      (singleMatching_isPullback K D L R).w])

@[reassoc (attr := simp)]
theorem emptyInputOrderedMatchingChart_fst :
    emptyInputOrderedMatchingChart K D L R hn ≫ pullback.fst o o = q ≫ orderedIn :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem emptyInputOrderedMatchingChart_snd :
    emptyInputOrderedMatchingChart K D L R hn ≫ pullback.snd o o = qOut ≫ orderedOut :=
  pullback.lift_snd _ _ _

private theorem emptyInputOrderedMatchingChart_comm :
    baseMatch ≫ c = emptyInputOrderedMatchingChart K D L R hn ≫ forgetMatch := by
  apply pullback.hom_ext
  · simp only [Category.assoc, emptyInputHilbertChart_fst,
      emptyInputOrderedMatchingToAmbient_fst, emptyInputOrderedMatchingChart_fst_assoc]
    rw [← (emptyInputOrderedFiberChart_isPullback K R hn D).w, ← Category.assoc q baseIn,
      singleMatchingInput_toBase K D L R]
  · simp only [Category.assoc, emptyInputHilbertChart_snd,
      emptyInputOrderedMatchingToAmbient_snd, emptyInputOrderedMatchingChart_snd_assoc]
    rw [← (emptyInputOrderedFiberChart_isPullback K R hn L).w, ← Category.assoc qOut baseOut,
      singleMatchingOutput_toBase K D L R]

set_option maxHeartbeats 1400000 in
/-- The actual ordered matching over the two coefficient charts is the affine quotient. -/
theorem emptyInputOrderedMatchingChart_isPullback :
    IsPullback baseMatch (emptyInputOrderedMatchingChart K D L R hn) c forgetMatch := by
  let w := emptyInputOrderedMatchingChart_comm K D L R hn
  let HD := emptyInputOrderedFiberChart_isPullback K R hn D
  let HL := emptyInputOrderedFiberChart_isPullback K R hn L
  let HQ := singleMatching_isPullback K D L R
  let left (s : PullbackCone c forgetMatch) : s.pt ⟶ Spec (CommRingCat.of A) :=
    HD.lift s.fst (s.snd ≫ pullback.fst o o) (by
      simpa only [Category.assoc, emptyInputHilbertChart_fst, emptyInputOrderedMatchingToAmbient_fst]
        using congrArg (fun k ↦ k ≫ pullback.fst f f) s.condition)
  let right (s : PullbackCone c forgetMatch) : s.pt ⟶ Spec (CommRingCat.of C) :=
    HL.lift s.fst (s.snd ≫ pullback.snd o o) (by
      simpa only [Category.assoc, emptyInputHilbertChart_snd, emptyInputOrderedMatchingToAmbient_snd]
        using congrArg (fun k ↦ k ≫ pullback.snd f f) s.condition)
  let lift (s : PullbackCone c forgetMatch) : s.pt ⟶ Spec (CommRingCat.of (A ⧸ J)) :=
    HQ.lift (left s) (right s) (by
      apply polynomialSpec_hom_ext (K := K)
      · simp only [Category.assoc, evaluationSpec_toBase, left, right, IsPullback.lift_fst]
      · rw [Category.assoc, Category.assoc]
        change left s ≫ (evaluationSpec K R D ≫ fromLabels) =
          right s ≫ (evaluationSpec K R L ≫ fromLabels)
        rw [evaluationSpec_toLabels K R hn D, evaluationSpec_toLabels K R hn L]
        simp only [left, right, IsPullback.lift_snd_assoc, Category.assoc, pullback.condition])
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk w lift ?_ ?_ ?_)
  · intro s
    rw [← singleMatchingInput_toBase K D L R, ← Category.assoc]
    simp only [lift, IsPullback.lift_fst, left]
  · intro s
    apply pullback.hom_ext
    · rw [Category.assoc, emptyInputOrderedMatchingChart_fst, ← Category.assoc,
        show lift s ≫ q = left s from HQ.lift_fst _ _ _]
      exact HD.lift_snd _ _ _
    · rw [Category.assoc, emptyInputOrderedMatchingChart_snd, ← Category.assoc,
        show lift s ≫ qOut = right s from HQ.lift_snd _ _ _]
      exact HL.lift_snd _ _ _
  · intro s m hbase hmatch
    apply HQ.hom_ext
    · rw [show lift s ≫ q = left s from HQ.lift_fst _ _ _]
      apply HD.hom_ext
      · rw [Category.assoc, singleMatchingInput_toBase, hbase]
        exact (HD.lift_fst _ _ _).symm
      · have h := congrArg (fun k ↦ k ≫ pullback.fst o o) hmatch
        simpa only [Category.assoc, emptyInputOrderedMatchingChart_fst, left, IsPullback.lift_snd] using h
    · rw [show lift s ≫ qOut = right s from HQ.lift_snd _ _ _]
      apply HL.hom_ext
      · rw [Category.assoc, singleMatchingOutput_toBase, hbase]
        exact (HL.lift_fst _ _ _).symm
      · have h := congrArg (fun k ↦ k ≫ pullback.snd o o) hmatch
        simpa only [Category.assoc, emptyInputOrderedMatchingChart_snd, right, IsPullback.lift_snd] using h

/-- The native restriction to matching corresponds to the quotient map on the chart. -/
theorem emptyInputOrderedMatchingChart_quotient_square :
    q ≫ emptyInputOrderedInputChart K D L R hn =
      emptyInputOrderedMatchingChart K D L R hn ≫ emptyInputOrderedMatchingToInputs K hn := by
  apply pullback.hom_ext
  · simp only [Category.assoc, emptyInputOrderedInputChart_toInput,
      emptyInputOrderedMatchingToInputs_fst, emptyInputOrderedMatchingChart_fst]
  · simp only [Category.assoc, emptyInputOrderedInputChart_toOutput,
      emptyInputOrderedMatchingToInputs_snd, emptyInputOrderedMatchingChart_snd_assoc]
    rw [← (emptyInputOrderedFiberChart_isPullback K R hn L).w, ← Category.assoc q baseIn,
      ← Category.assoc qOut baseOut, singleMatchingOutput_toBase K D L R, singleMatchingInput_toBase K D L R]

section Sections

variable [IsOpenImmersion (emptyInputHilbertChart K D L R hn)]

/-- The actual ordered input sections over the chart are its ordered fiber algebra. -/
def emptyInputOrderedInputChartSectionsEquiv :
    Γ(emptyInputOrderedInputs K hn, (forgetIn) ⁻¹ᵁ (c).opensRange) ≃+* A :=
  (graphChartSectionIso (emptyInputOrderedInputChart_isPullback K D L R hn)).commRingCatIsoToRingEquiv

/-- The actual matching sections over the chart are the quotient of the ordered input algebra. -/
def emptyInputOrderedMatchingChartSectionsEquiv :
    Γ(emptyInputOrderedMatching K hn, (forgetMatch) ⁻¹ᵁ (c).opensRange) ≃+* (A ⧸ J) :=
  (graphChartSectionIso (emptyInputOrderedMatchingChart_isPullback K D L R hn)).commRingCatIsoToRingEquiv

/-- The native restriction of sections is the matching quotient in the affine coordinates. -/
theorem emptyInputOrderedRestriction_chart_quotient
    (x : Γ(emptyInputOrderedInputs K hn, (forgetIn) ⁻¹ᵁ (c).opensRange)) :
    emptyInputOrderedMatchingChartSectionsEquiv K D L R hn
      ((structurePushforwardMapOver (emptyInputOrderedMatchingToInputs K hn)
        (rfl : emptyInputOrderedMatchingToInputs K hn ≫ forgetIn = forgetMatch)).app (c).opensRange x) =
      Ideal.Quotient.mk J (emptyInputOrderedInputChartSectionsEquiv K D L R hn x) :=
  graphChartSections_mapOver (emptyInputOrderedInputChart_isPullback K D L R hn)
    (emptyInputOrderedMatchingChart_isPullback K D L R hn) (emptyInputOrderedMatchingToInputs K hn)
    rfl (Ideal.Quotient.mk J) (emptyInputOrderedMatchingChart_quotient_square K D L R hn)
    rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) x

end Sections

end QtSelection.Geometry.Character
