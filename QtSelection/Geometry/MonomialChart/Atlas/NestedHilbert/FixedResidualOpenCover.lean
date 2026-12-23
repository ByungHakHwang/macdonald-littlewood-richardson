import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedResidualChartMorphism
import QtSelection.Geometry.AffineFamily.ProjectiveLineChartLocus
import QtSelection.Geometry.AffineFamily.ResidualCoordinateLineBaseChange
import QtSelection.Geometry.Replication.AffineFactorIsomorphism
import QtSelection.Geometry.Punctual.OpenCoverDimension
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

/-!
# Standard affine open cover of the fixed residual fibre
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily
open QuadraticChart (PlaneVar)

universe u

variable {K : Type u} [Field K] {n : ℕ}
variable (G : AffineFamily PlaneVar K (n + 1)) (c : PlaneVar → K)
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (b : Module.Basis ι K (residualPointSocle G c))

local notation "Y" => fixedNestedResidualFiber G c
local notation "π" => fixedNestedResidualFiberToBase G c

section Affine

set_option quotPrecheck false
set_option hygiene false
local notation "aT" => Spec.algebraMap R T ≫ a
set_option hygiene true

variable {R : Type u} [CommRing R] [Algebra K R]
variable (a : Spec (CommRingCat.of R) ⟶ fixedNestedResidualFiber G c)
variable (ha : a ≫ fixedNestedResidualFiberToBase G c = Spec.algebraMap K R)

/-- The standard socle coordinate line of an affine point of the fibre. -/
def fixedNestedResidualFiberCoordinateLine : SplitRankOneSubmodule R (ι → R) := by
  let L := fixedNestedResidualFiber_affinePointEquivSubline G c R ⟨a, ha⟩
  let f := fixedResidualSocleCoordinates G c b R
  have h : L.line ≤ LinearMap.range f := by
    rw [fixedResidualSocleCoordinates_range]
    exact fun x hx ↦ (mem_residualPointSocle _ _ x).mpr (L.annihilated x hx)
  exact (SplitRankOneSubmodule.mk L.line L.split L.rank_one).comap f
    (fixedResidualSocleCoordinates_injective G c b R) h

omit [DecidableEq ι] in
@[simp]
theorem fixedNestedResidualFiberCoordinateLine_line :
    (fixedNestedResidualFiberCoordinateLine G c b a ha).line =
      (fixedNestedResidualFiber_affinePointEquivSubline G c R ⟨a, ha⟩).line.comap
        (fixedResidualSocleCoordinates G c b R) := rfl

variable {T : Type u} [CommRing T] [Algebra K T] [Algebra R T] [IsScalarTower K R T]

theorem fixedNestedResidualFiberCoordinateLine_baseChange
    (haT : aT ≫ π = Spec.algebraMap K T) :
    lineBaseChange T (fixedNestedResidualFiberCoordinateLine G c b a ha).line =
      (fixedNestedResidualFiberCoordinateLine G c b aT haT).line := by
  let s := fixedNestedResidualFiber_affinePointEquivSubfamily G c R ⟨a, ha⟩
  let t := fixedNestedResidualFiber_affinePointEquivSubfamily G c T ⟨aT, haT⟩
  let h := s.property.choose
  let ht := t.property.choose
  have e : t.val = s.val.baseChange (algebraMap R T) :=
    fixedNestedResidualFiber_affinePointEquivSubfamily_baseChange_val G c R
      (IsScalarTower.toAlgHom K R T) a ha haT
  change lineBaseChange T ((containmentKernel s.val _ h).comap
      (fixedResidualSocleCoordinates G c b R)) =
    (containmentKernel t.val _ ht).comap (fixedResidualSocleCoordinates G c b T)
  have H (F : AffineFamily PlaneVar T n)
      (hF : (G.baseChange (algebraMap K T)).ideal ≤ F.ideal)
      (he : F = s.val.baseChange (algebraMap R T)) :
      lineBaseChange T ((containmentKernel s.val _ h).comap
        (fixedResidualSocleCoordinates G c b R)) =
      (containmentKernel F _ hF).comap (fixedResidualSocleCoordinates G c b T) := by
    subst F
    have hs : residualPointFamily (G.baseChange (algebraMap K R)) h =
        ofPoint (fun j ↦ algebraMap K R (c j)) := s.property.choose_spec
    exact containmentKernel_coordinateLine_baseChange (R := R) (T := T) G c b s.val h hs hF
  exact H t.val ht e

end Affine

section Pullback

variable {R : Type u} [CommRing R] [Algebra K R]
variable (a : Spec (CommRingCat.of R) ⟶ fixedNestedResidualFiber G c)
variable (ha : a ≫ fixedNestedResidualFiberToBase G c = Spec.algebraMap K R)
variable (i : ι)

local notation "f" => fixedNestedResidualFiberChartMap G c b i
local notation "L" => fixedNestedResidualFiberCoordinateLine G c b a ha
local notation "U" => lineCoordinateOpen (SplitRankOneSubmodule.line L) i
local notation "p" => pullback.snd f a

private theorem fixedResidualChart_pullback_aux
    (T : CommRingCat.{u}) (w : Spec T ⟶ Spec (CommRingCat.of R)) :
    (∃! x : Spec T ⟶ pullback f a, x ≫ p = w) ↔
      ∃! x : Spec T ⟶ (U).toScheme, x ≫ (U).ι = w := by
  let q : R →+* T := (Spec.preimage w).hom
  let _ : Algebra R T := q.toAlgebra
  let _ : Algebra K T := (q.comp (algebraMap K R)).toAlgebra
  let _ : IsScalarTower K R T := IsScalarTower.of_algebraMap_eq' rfl
  have hw : Spec.algebraMap R T = w := Spec.map_preimage w
  have hwa : (w ≫ a) ≫ π = Spec.algebraMap K T := by
    rw [Category.assoc, ha, ← hw]
    exact (Spec.map_comp _ _).symm
  have hcoord :
      (fixedNestedResidualFiberCoordinateLine G c b (w ≫ a) hwa).line =
        lineBaseChange T (SplitRankOneSubmodule.line L) := by
    have hv : (Spec.algebraMap R T ≫ a) ≫ π =
        Spec.algebraMap K T := by rw [hw]; exact hwa
    have hm := fixedNestedResidualFiberCoordinateLine_baseChange G c b a ha hv
    have he : (⟨Spec.algebraMap R T ≫ a, hv⟩ :
        {q : Spec (CommRingCat.of T) ⟶ Y // q ≫ π = Spec.algebraMap K T}) = ⟨w ≫ a, hwa⟩ :=
      Subtype.ext (congrArg (fun q ↦ q ≫ a) hw)
    exact (congrArg
      (fun q : {q : Spec (CommRingCat.of T) ⟶ Y // q ≫ π = Spec.algebraMap K T} ↦
        (fixedNestedResidualFiberCoordinateLine G c b q.val q.property).line) he).symm.trans hm.symm
  have hOpen : Function.Bijective (lineCoordinate (lineBaseChange T (SplitRankOneSubmodule.line L)) i) ↔
      ∃! x : Spec T ⟶ (U).toScheme, x ≫ (U).ι = w := by
    rw [← hw]
    exact lineCoordinate_baseChange_bijective_iff_factors (S := T) L i
  apply Iff.trans ?_ hOpen
  have hc :
      (fixedNestedResidualFiber_affinePointEquivSubline G c T ⟨w ≫ a, hwa⟩).line.comap
        (fixedResidualSocleCoordinates G c b T) = lineBaseChange T (SplitRankOneSubmodule.line L) :=
    hcoord
  rw [← hc]
  constructor
  · rintro ⟨x, hx, _⟩
    apply fixedNestedResidualFiberChartMap_coordinate_of_factor G c b i (w ≫ a) hwa
      (x ≫ pullback.fst f a)
    rw [Category.assoc, pullback.condition, ← Category.assoc, hx]
  · intro h
    obtain ⟨x, hx, hu⟩ :=
      (fixedNestedResidualFiberChartMap_existsUnique_factor G c b i (w ≫ a) hwa).mpr h
    refine ⟨pullback.lift x w hx, pullback.lift_snd _ _ _, ?_⟩
    intro z hz
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply hu
      rw [Category.assoc, pullback.condition, ← Category.assoc, hz]
    · rw [pullback.lift_snd]
      exact hz

/-- The pullback of a standard chart to any affine test scheme is the open
locus where the chosen coordinate of the difference line is invertible. -/
def fixedResidualChart_pullback_iso :
    {e : pullback f a ≅ (U).toScheme // e.hom ≫ (U).ι = p} := by
  have hu (T : CommRingCat.{u}) (x : Spec T ⟶ (U).toScheme) :
      ∃! z : Spec T ⟶ (U).toScheme, z ≫ (U).ι = x ≫ (U).ι :=
    ⟨x, rfl, fun _ hz ↦ (cancel_mono (U).ι).1 hz⟩
  have hl (T : CommRingCat.{u}) (x : Spec T ⟶ pullback f a) :
      ∃! z : Spec T ⟶ (U).toScheme, z ≫ (U).ι = x ≫ p := by
    let w := x ≫ p
    let q : R →+* T := (Spec.preimage w).hom
    let _ : Algebra R T := q.toAlgebra
    let _ : Algebra K T := (q.comp (algebraMap K R)).toAlgebra
    have hw : Spec.algebraMap R T = w := Spec.map_preimage w
    have hwa : (w ≫ a) ≫ π = Spec.algebraMap K T := by
      rw [Category.assoc, ha, ← hw]
      exact (Spec.map_comp _ _).symm
    have hx : (x ≫ pullback.fst f a) ≫ f = w ≫ a := by
      simp only [Category.assoc, w, pullback.condition]
    have hc := fixedNestedResidualFiberChartMap_coordinate_of_factor
      G c b i (w ≫ a) hwa (x ≫ pullback.fst f a) hx
    obtain ⟨z, hz, huz⟩ :=
      (fixedNestedResidualFiberChartMap_existsUnique_factor G c b i (w ≫ a) hwa).mpr hc
    apply (fixedResidualChart_pullback_aux G c b a ha i T w).mp
    refine ⟨x, rfl, ?_⟩
    intro x' hx'
    apply pullback.hom_ext
    · apply (huz _ ?_).trans (huz _ hx).symm
      rw [Category.assoc, pullback.condition, ← Category.assoc, hx']
    · exact hx'
  let hr (T : CommRingCat.{u}) (x : Spec T ⟶ (U).toScheme) :=
    (fixedResidualChart_pullback_aux G c b a ha i T (x ≫ (U).ι)).mpr (hu T x)
  exact ⟨schemeIsoOfAffineFactors p (U).ι hl hr,
    schemeIsoOfAffineFactors_hom_comp p (U).ι hl hr⟩

end Pullback

/-- Every standard affine coordinate chart is an open subscheme of the fibre. -/
instance fixedNestedResidualFiberChartMap_isOpenImmersion (i : ι) :
    IsOpenImmersion (fixedNestedResidualFiberChartMap G c b i) := by
  let Y₀ := fixedNestedResidualFiber G c
  let W := Y₀.affineOpenCover
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsOpenImmersion) W.openCover).mpr
  intro j
  let R := W.X j
  let a : Spec (CommRingCat.of R) ⟶ Y₀ := W.f j
  let _ : Algebra K R := (Spec.preimage (a ≫ π)).hom.toAlgebra
  have ha : a ≫ π = Spec.algebraMap K R := (Spec.map_preimage _).symm
  let e := fixedResidualChart_pullback_iso G c b a ha i
  change IsOpenImmersion (pullback.snd (fixedNestedResidualFiberChartMap G c b i) a)
  rw [← e.property]
  infer_instance

/-- The scheme fibre is covered by its standard affine socle charts. -/
def fixedNestedResidualFiberStandardOpenCover : (fixedNestedResidualFiber G c).OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) ι
    (fun i ↦ Spec (CommRingCat.of (MvPolynomial {j : ι // j ≠ i} K)))
    (fun i ↦ fixedNestedResidualFiberChartMap G c b i)
    (fixedNestedResidualFiberChartMap_jointlySurjective G c b) (fun _ ↦ inferInstance)

include b in
/-- For a nonzero socle the fixed residual fibre has the dimension of
the projective space of its lines. -/
theorem fixedNestedResidualFiber_topologicalKrullDim_eq [Nonempty ι] :
    topologicalKrullDim (fixedNestedResidualFiber G c) =
      ((Fintype.card ι - 1 : ℕ) : WithBot ℕ∞) := by
  let f (i : ι) : Spec (CommRingCat.of (MvPolynomial {j : ι // j ≠ i} K)) ⟶
      fixedNestedResidualFiber G c := fixedNestedResidualFiberChartMap G c b i
  have hOpen (i : ι) : Topology.IsOpenEmbedding (f i) := (f i).isOpenEmbedding
  have hCover (x : fixedNestedResidualFiber G c) :
      ∃ i : ι, ∃ z : Spec (CommRingCat.of (MvPolynomial {j : ι // j ≠ i} K)), f i z = x :=
    fixedNestedResidualFiberChartMap_jointlySurjective G c b x
  rw [Punctual.topologicalKrullDim_eq_iSup_of_openCover (fun i ↦ (f i : _ → _)) hOpen hCover]
  have h (i : ι) :
      topologicalKrullDim (Spec (CommRingCat.of (MvPolynomial {j : ι // j ≠ i} K))) =
        ((Fintype.card ι - 1 : ℕ) : WithBot ℕ∞) := by
    have hc := Fintype.card_subtype_compl (fun j : ι ↦ j = i)
    rw [Fintype.card_subtype_eq] at hc
    change topologicalKrullDim (PrimeSpectrum (MvPolynomial {j : ι // j ≠ i} K)) = _
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, hc]
  simp [h]

end QtSelection.Geometry.MonomialChart.Atlas
