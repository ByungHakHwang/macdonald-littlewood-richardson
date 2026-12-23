import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyAffineSheaf
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberCoordinates
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalFactor
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.SchemeForward

/-!
# Labelled universal-family maps of the isospectral Hilbert scheme
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

namespace QtSelection.Geometry.Character

open Canonical MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

section AffineFamilyChart

set_option hygiene false
local notation "I" => hilbertUniversalFamilyIdeal S a f
local notation "U" => hilbertPlaneAffineOpen S a j hj
local notation "W" => (hilbertUniversalFamilyToBase S a f) ⁻¹ᵁ j.opensRange
local notation "J" => (familyOfAffineHilbertPoint S n (j ≫ f)).ideal
set_option hygiene true

variable (S : Type u) [CommRing S] {X : Scheme.{u}}
  (a : X ⟶ Spec (CommRingCat.of S)) {n : ℕ} (f : X ⟶ hilbertScheme S n)
  {R : Type u} [CommRing R] [Algebra S R]
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j] (hj : j ≫ a = Spec.algebraMap S R)

@[reassoc]
private theorem universalFamilyAffineChartInclusion_comp_subscheme :
    hilbertUniversalFamilyAffineChartInclusion S a f j hj ≫ (I).subschemeι =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J))) ≫ hilbertPlaneAffineChart S a j hj := by
  let h := hilbertUniversalFamilyAffine_preimage S a j hj f
  have hW : IsAffineOpen W := h ▸ IsAffineOpen.preimage (U).2 (I).subschemeι
  let e := hilbertUniversalFamilyAffineSectionIso S a j hj f
  let b := hilbertUniversalFamilyAffinePullback S a j hj f
  let he := IsAffineOpen.SpecMap_appLE_fromSpec (I).subschemeι (U).2 hW h.le
  change (Spec.map e.hom ≫ hW.fromSpec) ≫ (I).subschemeι = _
  rw [Category.assoc, ← he, ← Spec.map_comp_assoc]
  change Spec.map (b ≫ e.hom) ≫ (U).2.fromSpec = _
  rw [hilbertUniversalFamilyAffineSectionIso_pullback, Spec.map_comp_assoc,
    hilbertPlaneAffineCoordinateIso_Spec_map]

end AffineFamilyChart

section Labels

variable (S : Type u) [CommRing S] [Algebra ℚ S] (k : ℕ)

local notation "n" => (k + 1)
local notation "hn" => Nat.succ_pos k
local notation "H" => hilbertScheme S n
local notation "OrderedScheme" => isospectralHilbertScheme S hn
local notation "a" => hilbertToBase S n
local notation "f" => isospectralToHilbert S hn
local notation "PS" => Plane (R := S)
local notation "p" => Spec.algebraMap S PS
local notation "Z" => hilbertUniversalFamilyScheme S a (𝟙 (H))
local notation "I" => hilbertUniversalFamilyIdeal S a (𝟙 (H))
local notation "π" => hilbertUniversalFamilyToBase S a (𝟙 (H))
local notation "W" => hilbertPlaneOver S a
private abbrev tautologicalOrderedLabels (_ : Type u) (length : ℕ) := OrderedLabel.{u} length
local notation "L" => tautologicalOrderedLabels S n

/-- The projection from the ordered plane to the coordinate pair at a given label. -/
def orderedTautologicalLabelProjection (i : L) :
    orderedPointSpace S n ⟶ Spec (CommRingCat.of PS) :=
  Spec.map (CommRingCat.ofHom (rename (R := S)
    (fun v : PlaneVar ↦ ((i, match v with | .x => false | .y => true) : L × Bool))).toRingHom)

omit [Algebra ℚ S] in
@[reassoc]
theorem orderedTautologicalLabelProjection_overBase (i : L) :
    orderedTautologicalLabelProjection S k i ≫ p = orderedPointToBase S n := by
  unfold orderedTautologicalLabelProjection orderedPointToBase Spec.algebraMap
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun g : S →+* OrderedCoordinateRing S n ↦ Spec.map (CommRingCat.ofHom g))
  apply RingHom.ext
  intro s
  simp [MvPolynomial.algebraMap_eq]

local notation "o" => isospectralToOrderedPoints S hn

/-- The Hilbert point and one label form a point of the universal ambient plane. -/
def isospectralTautologicalLabelAmbient (i : L) : OrderedScheme ⟶ W :=
  pullback.lift (f) ((o) ≫ orderedTautologicalLabelProjection S k i) (by
    rw [Category.assoc (o), orderedTautologicalLabelProjection_overBase,
      isospectralToOrderedPoints_comp_toBase])

variable (D : FerrersIndex.{u} (k + 1))

local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "B" => reducedOrderedChartRing S D
local notation "j" => ferrersChartInclusion S hn D
local notation "jX" => isospectralChartInclusion S hn D
local notation "F" => familyOfAffineHilbertPoint S n ((j) ≫ 𝟙 (H))
local notation "Q" => Plane (R := Chart) ⧸ (F).ideal

omit [Algebra ℚ S] in
private theorem ferrersChart_classifiedIdeal :
    (F).ideal = orderedChartTautologicalIdeal S D := by
  have hF : F = chartAffineFamily (AlgHom.id S Chart) (by simp) := by
    apply familyOfAffineHilbertPoint_eq_of_classifying
    change familyToFerrers hn (chartAffineFamily (AlgHom.id S Chart) (by simp)) = (j) ≫ 𝟙 (H)
    rw [Category.comp_id, chartAffineFamily_toFerrers]
    rw [show CommRingCat.ofHom (AlgHom.id S Chart).toRingHom = 𝟙 (CommRingCat.of Chart) from rfl,
      Spec.map_id, Category.id_comp]
  exact congrArg (fun G : AffineFamily PlaneVar Chart n ↦ G.ideal) hF

omit [Algebra ℚ S] in
private theorem ferrersChart_overBase : j ≫ a = Spec.algebraMap S Chart :=
  chartInGlued_comp_gluedToBase S ferrersWords (ferrersWords_hasOne hn) D

private def tautologicalChartLabelMap (i : L) : Q →ₐ[Chart] B :=
  (reducedOrderedChartLabelMap S D hn i).comp
    (Ideal.quotientEquivAlgOfEq Chart (ferrersChart_classifiedIdeal S k D)).toAlgHom

omit [Algebra ℚ S] in
private theorem tautologicalChartLabelMap_mk_X (i : L) (v : PlaneVar) :
    tautologicalChartLabelMap S k D i (Ideal.Quotient.mk (F).ideal (MvPolynomial.X v)) =
      orderedProjectionRingHom S D (MvPolynomial.X (i, match v with | .x => false | .y => true)) := by
  change reducedOrderedChartLabelMap S D hn i (Ideal.Quotient.mk _ (MvPolynomial.X v)) = _
  rw [reducedOrderedChartLabelMap, AlgHom.comp_apply, orderedChartLabelledInclusion_mk]
  change orderedChartTautologicalQuotient S D hn
    (Ideal.Quotient.mk _ (orderedChartLabelRename S D i (MvPolynomial.X v))) = _
  rw [orderedChartTautologicalQuotient_mk, orderedChartLabelRename, rename_X,
    orderedChartPolynomialEval, eval₂Hom_X']
  cases v <;> rfl

local notation "c" => hilbertUniversalFamilyAffineChartInclusion S a (𝟙 (H)) j
  (ferrersChart_overBase S k D)

/-- A label on the reduced ordered chart maps to the actual universal family. -/
def isospectralChartToTautologicalLabel (i : L) : Spec (CommRingCat.of B) ⟶ Z :=
  Spec.map (CommRingCat.ofHom (tautologicalChartLabelMap S k D i).toRingHom) ≫ (c)

/-- The chart label map has the prescribed Hilbert point and plane coordinates. -/
theorem isospectralChartToTautologicalLabel_comp (i : L) :
    isospectralChartToTautologicalLabel S k D i ≫ (I).subschemeι =
      (jX) ≫ isospectralTautologicalLabelAmbient S k i := by
  apply pullback.hom_ext
  · change isospectralChartToTautologicalLabel S k D i ≫ π = _
    rw [Category.assoc, isospectralTautologicalLabelAmbient, pullback.lift_fst,
      (isospectralChartInclusion_isPullback S hn D).w, reducedOrderedChartToChart_eq]
    simp only [isospectralChartToTautologicalLabel, Category.assoc,
      hilbertUniversalFamilyAffineChartInclusion_comp]
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    exact congrArg (fun g : Chart →+* B ↦ Spec.map (CommRingCat.ofHom g) ≫ (j))
      (RingHom.ext (tautologicalChartLabelMap S k D i).commutes)
  · rw [Category.assoc (jX), isospectralTautologicalLabelAmbient, pullback.lift_snd,
      ← Category.assoc (jX), isospectralChartInclusion_toOrderedPoints]
    simp only [isospectralChartToTautologicalLabel, Category.assoc,
      universalFamilyAffineChartInclusion_comp_subscheme_assoc, hilbertPlaneAffineChart_snd,
      orderedTautologicalLabelProjection, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun g : PS →+* B ↦ Spec.map (CommRingCat.ofHom g))
    let g := rename (R := S) (fun v : PlaneVar ↦ (i, match v with | .x => false | .y => true))
    apply MvPolynomial.ringHom_ext
    · intro s
      change tautologicalChartLabelMap S k D i (Ideal.Quotient.mk (F).ideal
        (MvPolynomial.map (algebraMap S Chart) (MvPolynomial.C s))) =
          orderedProjectionRingHom S D (g (MvPolynomial.C s))
      rw [MvPolynomial.map_C, rename_C]
      change tautologicalChartLabelMap S k D i (algebraMap Chart Q (algebraMap S Chart s)) = _
      rw [AlgHom.commutes]
      have hr := orderedChartCoefficient_relation S D
        (algebraMap S (MvPolynomial (CycleIndex.{u} n) S) s)
      rw [AlgHom.commutes, AlgHom.commutes, MvPolynomial.algebraMap_eq] at hr
      exact congrArg (Ideal.Quotient.mk _) hr
    · intro v
      change tautologicalChartLabelMap S k D i (Ideal.Quotient.mk (F).ideal
        (MvPolynomial.map (algebraMap S Chart) (MvPolynomial.X v))) =
          orderedProjectionRingHom S D (g (MvPolynomial.X v))
      rw [MvPolynomial.map_X, rename_X]
      exact tautologicalChartLabelMap_mk_X S k D i v

omit D

private def isospectralTautologicalCover : Scheme.OpenCover (OrderedScheme) :=
  ((glueData S ferrersWords (ferrersWords_hasOne hn)).openCover).pullback₁ (f)

local notation "Cover" => isospectralTautologicalCover S k

private def isospectralTautologicalLabelOnCover (i : L) (t : (Cover).I₀) : (Cover).X t ⟶ Z :=
  (isospectralChartInclusion_isPullback S hn t).isoPullback.inv ≫
    isospectralChartToTautologicalLabel S k t i

private theorem isospectralTautologicalLabelOnCover_comp (i : L) (t : (Cover).I₀) :
    isospectralTautologicalLabelOnCover S k i t ≫ (I).subschemeι =
      (Cover).f t ≫ isospectralTautologicalLabelAmbient S k i := by
  let e := (isospectralChartInclusion_isPullback S hn t).isoPullback
  have h := (isospectralChartInclusion_isPullback S hn t).isoPullback_hom_fst
  have h' : e.inv ≫ isospectralChartInclusion S hn t = (Cover).f t := by
    change e.inv ≫ isospectralChartInclusion S hn t = pullback.fst _ _
    rw [← h, Iso.inv_hom_id_assoc]
  unfold isospectralTautologicalLabelOnCover
  rw [Category.assoc, isospectralChartToTautologicalLabel_comp, ← Category.assoc, h']

private theorem isospectralTautologicalLabelOnCover_compatible (i : L) (t t' : (Cover).I₀) :
    pullback.fst ((Cover).f t) ((Cover).f t') ≫ isospectralTautologicalLabelOnCover S k i t =
    pullback.snd ((Cover).f t) ((Cover).f t') ≫ isospectralTautologicalLabelOnCover S k i t' := by
  apply (cancel_mono (I).subschemeι).mp
  simp only [Category.assoc]
  rw [isospectralTautologicalLabelOnCover_comp S k i t,
    isospectralTautologicalLabelOnCover_comp S k i t', pullback.condition_assoc]

/-- Evaluation of a label lands in the actual universal family over the Hilbert scheme. -/
def isospectralToTautologicalLabel (i : L) : OrderedScheme ⟶ Z :=
  (Cover).glueMorphisms (isospectralTautologicalLabelOnCover S k i)
    (isospectralTautologicalLabelOnCover_compatible S k i)

@[reassoc]
theorem isospectralToTautologicalLabel_comp_ambient (i : L) :
    isospectralToTautologicalLabel S k i ≫ (I).subschemeι = isospectralTautologicalLabelAmbient S k i := by
  apply (Cover).hom_ext
  intro t
  rw [← Category.assoc, isospectralToTautologicalLabel, Scheme.Cover.ι_glueMorphisms,
    isospectralTautologicalLabelOnCover_comp]

@[reassoc]
theorem isospectralToTautologicalLabel_comp_base (i : L) : isospectralToTautologicalLabel S k i ≫ π = f := by
  change isospectralToTautologicalLabel S k i ≫ (I).subschemeι ≫ pullback.fst _ _ = _
  rw [isospectralToTautologicalLabel_comp_ambient_assoc, isospectralTautologicalLabelAmbient, pullback.lift_fst]

/-- The global evaluation restricts to the explicit reduced chart evaluation. -/
@[reassoc]
theorem isospectralChartInclusion_comp_toTautologicalLabel (D : FerrersIndex.{u} (k + 1)) (i : L) :
    isospectralChartInclusion S hn D ≫ isospectralToTautologicalLabel S k i =
      isospectralChartToTautologicalLabel S k D i := by
  apply (cancel_mono (I).subschemeι).mp
  rw [Category.assoc, isospectralToTautologicalLabel_comp_ambient, isospectralChartToTautologicalLabel_comp]

include D

local notation "Q₀" => Plane (R := Chart) ⧸ orderedChartTautologicalIdeal S D

private def tautologicalChartFamilySpecIso : (orderedChartTautologicalOver S D).left ≅
    Spec (CommRingCat.of Q) :=
  Scheme.Spec.mapIso (Ideal.quotientEquivAlgOfEq Chart
    (ferrersChart_classifiedIdeal S k D)).toRingEquiv.toCommRingCatIso.op

private def tautologicalChartFamilyInclusion : (orderedChartTautologicalOver S D).left ⟶ Z :=
  (tautologicalChartFamilySpecIso S k D).hom ≫ (c)

omit [Algebra ℚ S] in
private theorem tautologicalChartFamilyInclusion_comp :
    tautologicalChartFamilyInclusion S k D ≫ π = (orderedChartTautologicalOver S D).hom ≫ (j) := by
  rw [tautologicalChartFamilyInclusion, Category.assoc,
    hilbertUniversalFamilyAffineChartInclusion_comp]
  let e : Q →ₐ[Chart] Q₀ := (Ideal.quotientEquivAlgOfEq Chart
    (ferrersChart_classifiedIdeal S k D)).toAlgHom
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.algebraMap Chart Q ≫ (j) =
    Spec.algebraMap Chart Q₀ ≫ (j)
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  exact congrArg (fun g : Chart →+* Q₀ ↦ Spec.map (CommRingCat.ofHom g) ≫ (j))
    (RingHom.ext e.commutes)

omit [Algebra ℚ S] in
private theorem tautologicalChartFamilyInclusion_isPullback :
    IsPullback (tautologicalChartFamilyInclusion S k D) (orderedChartTautologicalOver S D).hom π (j) := by
  have : IsOpenImmersion (tautologicalChartFamilyInclusion S k D) := by
    unfold tautologicalChartFamilyInclusion
    infer_instance
  have hRange : (tautologicalChartFamilyInclusion S k D).opensRange = (π) ⁻¹ᵁ (j).opensRange := by
    unfold tautologicalChartFamilyInclusion
    rw [Scheme.Hom.opensRange_comp_of_isIso]
    unfold hilbertUniversalFamilyAffineChartInclusion
    rw [Scheme.Hom.opensRange_comp_of_isIso, IsAffineOpen.opensRange_fromSpec]
  exact (IsOpenImmersion.isPullback (orderedChartTautologicalOver S D).hom
    (tautologicalChartFamilyInclusion S k D) (j) (π)
    (tautologicalChartFamilyInclusion_comp S k D) hRange.symm).flip

/-- Over a Ferrers chart, the universal family is the spectrum of the
tautological chart algebra. -/
def tautologicalFamilyChartPullbackIso :
    orderedChartTautologicalOver S D ≅ (Over.pullback (j)).obj (Over.mk (π)) :=
  Over.isoMk (tautologicalChartFamilyInclusion_isPullback S k D).isoPullback
    (tautologicalChartFamilyInclusion_isPullback S k D).isoPullback_hom_snd

omit [Algebra ℚ S] in
/-- A pulled-back label evaluates the corresponding factor of the chart tensor algebra. -/
theorem isospectralChartLabel_comp_familyChartPullbackIso (i : L) :
    Spec.map (CommRingCat.ofHom (reducedOrderedChartLabelMap S D hn i).toRingHom) ≫
      (tautologicalFamilyChartPullbackIso S k D).hom.left ≫ pullback.fst (π) (j) =
      isospectralChartToTautologicalLabel S k D i := by
  change Spec.map (CommRingCat.ofHom (reducedOrderedChartLabelMap S D hn i).toRingHom) ≫
      (tautologicalChartFamilyInclusion_isPullback S k D).isoPullback.hom ≫ pullback.fst (π) (j) = _
  rw [(tautologicalChartFamilyInclusion_isPullback S k D).isoPullback_hom_fst,
    tautologicalChartFamilyInclusion]
  let e : Q →ₐ[Chart] Q₀ := (Ideal.quotientEquivAlgOfEq Chart
    (ferrersChart_classifiedIdeal S k D)).toAlgHom
  change Spec.map (CommRingCat.ofHom (reducedOrderedChartLabelMap S D hn i).toRingHom) ≫
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ (c) = _
  rw [← Spec.map_comp_assoc, isospectralChartToTautologicalLabel]
  rfl

end Labels

end QtSelection.Geometry.Character
