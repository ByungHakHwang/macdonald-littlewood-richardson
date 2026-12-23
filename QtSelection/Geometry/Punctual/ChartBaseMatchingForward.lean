import QtSelection.Geometry.Punctual.ChartBaseMatching
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberCoordinates
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedTriple
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.AffineFamilies
import QtSelection.Geometry.Punctual.AffineTranslation

/-!
# The ordered relations vanish on the disjoint union graph
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart

universe u

section OneChart

set_option quotPrecheck false
set_option hygiene false
local notation "D₀" => CoordinateRing K (ferrersWords D)
local notation "A" => orderedChartFiberRing K D R
local notation "F" => (chartAffineFamily (IsScalarTower.toAlgHom K D₀ R) (by simp) : AffineFamily PlaneVar R r)
local notation "a" => Spec.algebraMap D₀ R ≫ ferrersChartInclusion K hr D
local notation "b" => Spec.algebraMap R A
local notation "g" => isospectralToHilbert K hr
local notation "e" => isospectralChartFiberCoordinateIso K D R hr
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] {r : ℕ} (D : FerrersIndex.{u} r)
variable (R : Type u) [CommRing R] [Algebra K R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable (hr : 0 < r)

private def chartFibreToIsospectral : Spec (CommRingCat.of A) ⟶ isospectralHilbertScheme K hr :=
  (e).inv ≫ pullback.snd a g

@[reassoc]
private theorem chartFibreToIsospectral_Hilbert :
    chartFibreToIsospectral K D R hr ≫ g = b ≫ familyToFerrers (S := K) hr F := by
  rw [chartFibreToIsospectral, Category.assoc, ← pullback.condition,
    isospectralChartFiberCoordinateIso_inv_fst_assoc, chartAffineFamily_toFerrers]
  rfl

@[reassoc]
private theorem chartFibreToIsospectral_Ordered :
    chartFibreToIsospectral K D R hr ≫ isospectralToOrderedPoints K hr =
      orderedPointOf K (fun i ↦ (orderedChartFiberCoordinate K D R (i, false),
        orderedChartFiberCoordinate K D R (i, true))) := by
  rw [chartFibreToIsospectral, Category.assoc, isospectralChartFiberCoordinateIso_inv_toOrderedPoints,
    orderedPointOf]
  congr 2
  apply RingHom.ext
  intro p
  apply DFunLike.congr_fun (show orderedChartFiberProjectionRingHom K D R =
      (orderedPointEval K _).toRingHom from ?_) p
  apply ringHom_ext
  · intro c
    rw [orderedChartFiberProjectionRingHom_C]
    simp only [orderedPointEval, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
    exact (IsScalarTower.algebraMap_apply K R A c).symm
  · rintro ⟨i, t⟩
    cases t <;> simp [orderedPointEval]

end OneChart

variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R] [Algebra K R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "D₀" => CoordinateRing K (ferrersWords D)
local notation "E₀" => CoordinateRing K (ferrersWords E)
local notation "L₀" => CoordinateRing K (ferrersWords L)
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "C" => orderedChartFiberRing K L R
local notation "F" => (chartAffineFamily (IsScalarTower.toAlgHom K D₀ R) (by simp) : AffineFamily PlaneVar R n)
local notation "G" => (chartAffineFamily (IsScalarTower.toAlgHom K E₀ R) (by simp) : AffineFamily PlaneVar R m)
local notation "H" => (chartAffineFamily (IsScalarTower.toAlgHom K L₀ R) (by simp) : AffineFamily PlaneVar R (n + m))
local notation "W" => Spec (CommRingCat.of (A ⊗[R] B))
local notation "left" => (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B)
local notation "right" => (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B)
local notation "i" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom left)) ≫ chartFibreToIsospectral K D R hn
local notation "j" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom right)) ≫ chartFibreToIsospectral K E R hm
local notation "q" => Spec.algebraMap R (A ⊗[R] B)

omit [IsScalarTower K (CoordinateRing K (ferrersWords E)) R] in
@[reassoc]
private theorem chartInput_left_Hilbert :
    i ≫ isospectralToHilbert K hn = q ≫ familyToFerrers (S := K) hn F := by
  rw [Category.assoc, chartFibreToIsospectral_Hilbert, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 2

omit [IsScalarTower K (CoordinateRing K (ferrersWords D)) R] in
@[reassoc]
private theorem chartInput_right_Hilbert :
    j ≫ isospectralToHilbert K hm = q ≫ familyToFerrers (S := K) hm G := by
  rw [Category.assoc, chartFibreToIsospectral_Hilbert, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 2
  exact congrArg CommRingCat.ofHom (AlgHom.comp_algebraMap (right))

omit [IsScalarTower K (CoordinateRing K (ferrersWords E)) R] in
private theorem chartInput_left_base : i ≫ isospectralToBase K hn = q ≫ Spec.algebraMap K R := by
  exact (chartInput_left_Hilbert_assoc K D E R hn (ferrersToBase K hn)).trans
    (congrArg (q ≫ ·) (familyToFerrers_over_base hn F))

omit [IsScalarTower K (CoordinateRing K (ferrersWords D)) R] in
private theorem chartInput_right_base : j ≫ isospectralToBase K hm = q ≫ Spec.algebraMap K R := by
  exact (chartInput_right_Hilbert_assoc K D E R hm (ferrersToBase K hm)).trans
    (congrArg (q ≫ ·) (familyToFerrers_over_base hm G))

private def chartIsospectralInputPair : W ⟶ isospectralPair K hn hm :=
  pullback.lift i j ((chartInput_left_base K D E R hn).trans (chartInput_right_base K D E R hm).symm)

private theorem chartIsospectralInputPair_Hilbert :
    chartIsospectralInputPair K D E R hn hm ≫ isospectralPairToHilbert K hn hm =
      q ≫ familyInputPair (S := K) hn hm F G := by
  apply pullback.hom_ext
  · rw [Category.assoc, isospectralPairToHilbert_fst, chartIsospectralInputPair,
      pullback.lift_fst_assoc, Category.assoc (q), familyInputPair_fst]
    exact chartInput_left_Hilbert K D E R hn
  · rw [Category.assoc, isospectralPairToHilbert_snd, chartIsospectralInputPair,
      pullback.lift_snd_assoc, Category.assoc (q), familyInputPair_snd]
    exact chartInput_right_Hilbert K D E R hm

local notation "p₁" => (fun (k : OrderedLabel n) ↦
  (left (orderedChartFiberCoordinate K D R (k, false)), left (orderedChartFiberCoordinate K D R (k, true))))
local notation "p₂" => (fun (k : OrderedLabel m) ↦
  (right (orderedChartFiberCoordinate K E R (k, false)), right (orderedChartFiberCoordinate K E R (k, true))))

omit [Algebra ℚ K] in
private theorem orderedPointOf_comp_algHom {U V : Type u} [CommRing U] [CommRing V]
    [Algebra K U] [Algebra K V] [Algebra R U] [Algebra R V]
    [IsScalarTower K R U] [IsScalarTower K R V]
    (f : U →ₐ[R] V) {r : ℕ} (pts : OrderedLabel.{u} r → U × U) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ orderedPointOf K pts =
      orderedPointOf K (fun k ↦ (f (pts k).1, f (pts k).2)) :=
  orderedPointOf_natural K (f.restrictScalars K) pts

private theorem chartIsospectralInputPair_Ordered :
    chartIsospectralInputPair K D E R hn hm ≫ isospectralPairAppend K hn hm =
      orderedPointOf K (orderedAppend (p₁) (p₂)) := by
  have hL : i ≫ isospectralToOrderedPoints K hn = orderedPointOf K (p₁) := by
    rw [Category.assoc, chartFibreToIsospectral_Ordered]
    exact @orderedPointOf_comp_algHom K _ R _ _ A (A ⊗[R] B)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      (left) n (fun k ↦ (orderedChartFiberCoordinate K D R (k, false), orderedChartFiberCoordinate K D R (k, true)))
  have hR : j ≫ isospectralToOrderedPoints K hm = orderedPointOf K (p₂) := by
    rw [Category.assoc, chartFibreToIsospectral_Ordered]
    exact @orderedPointOf_comp_algHom K _ R _ _ B (A ⊗[R] B)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      (right) m (fun k ↦ (orderedChartFiberCoordinate K E R (k, false), orderedChartFiberCoordinate K E R (k, true)))
  have hBase : orderedPointOf K (p₁) ≫ orderedPointToBase K n =
      orderedPointOf K (p₂) ≫ orderedPointToBase K m :=
    (orderedPointOf_comp_toBase K (p₁)).trans (orderedPointOf_comp_toBase K (p₂)).symm
  have hp : chartIsospectralInputPair K D E R hn hm ≫ isospectralPairToOrderedPoints K hn hm =
      pullback.lift (orderedPointOf K (p₁)) (orderedPointOf K (p₂)) hBase := by
    apply pullback.hom_ext
    · rw [Category.assoc, isospectralPairToOrderedPoints_fst, chartIsospectralInputPair,
        pullback.lift_fst_assoc, pullback.lift_fst, hL]
    · rw [Category.assoc, isospectralPairToOrderedPoints_snd, chartIsospectralInputPair,
        pullback.lift_snd_assoc, pullback.lift_snd, hR]
  rw [← Category.assoc, hp, pullback_lift_orderedPoints_comp_orderedAppendMap]

variable [IsAlgClosed K]

/-- On a disjoint input pair, the actual union satisfies all ordered matching
relations over an arbitrary affine base. -/
theorem exists_orderedChartMatching_of_chartFamily_eq_disjointUnion
    (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
    (hc : IsCoprime (F).ideal (G).ideal) (hUnion : H = (F).disjointUnion G hc) :
    ∃ f : C →ₐ[R] A ⊗[R] B,
      f.comp (orderedChartFiberEval K L R) = orderedChartInputEval K D E R := by
  have hF : HasMonomialBasis (ferrersWords D) (F).ideal :=
    (homEquivChartIdeal (IsScalarTower.toAlgHom K D₀ R)).property
  have hG : HasMonomialBasis (ferrersWords E) (G).ideal :=
    (homEquivChartIdeal (IsScalarTower.toAlgHom K E₀ R)).property
  obtain ⟨v, hv⟩ := exists_familyTriplePoint_factor_disjointUnion (S := K) hn hm h F G D E hF hG hc
  rw [← hUnion] at hv
  have hv₁ : v ≫ (disjointPairOpen K hn hm).ι = familyInputPair (S := K) hn hm F G := by
    simpa only [Category.assoc, globalUnionGraphMap_fst, familyTriplePoint_fst] using
      congrArg (· ≫ pullback.fst _ _) hv
  have hv₂ : v ≫ globalUnionToFerrers K hn hm h = familyToFerrers (S := K) h H := by
    simpa only [Category.assoc, globalUnionGraphMap_snd, familyTriplePoint_snd] using
      congrArg (· ≫ pullback.snd _ _) hv
  let w := chartIsospectralInputPair K D E R hn hm
  let U := isospectralPairDisjointOpen K hn hm
  have hrange : Set.range w ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change (w ≫ isospectralPairToHilbert K hn hm) x ∈ disjointPairOpen K hn hm
    rw [chartIsospectralInputPair_Hilbert, ← hv₁, ← Category.assoc, Scheme.Hom.comp_apply]
    exact (v (q x)).property
  let w' := IsOpenImmersion.lift U.ι w hrange
  have hw' : w' ≫ isospectralPairDisjointToHilbertOpen K hn hm = q ≫ v := by
    apply (cancel_mono (disjointPairOpen K hn hm).ι).mp
    rw [Category.assoc, isospectralPairDisjointToHilbertOpen_comp_ι, IsOpenImmersion.lift_fac_assoc,
      chartIsospectralInputPair_Hilbert, Category.assoc, hv₁]
  let out := w' ≫ isospectralPairDisjointUnion K hn hm h
  have houtHil : out ≫ isospectralToHilbert K h = q ≫ familyToFerrers (S := K) h H := by
    rw [Category.assoc, isospectralPairDisjointUnion_toHilbert, isospectralPairUnionHilbertMap,
      ← Category.assoc, hw', Category.assoc, hv₂]
  have houtOrd : out ≫ isospectralToOrderedPoints K h = orderedPointOf K (orderedAppend (p₁) (p₂)) := by
    rw [Category.assoc, isospectralPairDisjointUnion_toOrderedPoints, isospectralPairUnionOrderedMap,
      IsOpenImmersion.lift_fac_assoc]
    exact chartIsospectralInputPair_Ordered K D E R hn hm
  let e := isospectralChartFiberCoordinateIso K L R h
  have ho : q ≫ (Spec.algebraMap L₀ R ≫ ferrersChartInclusion K h L) =
      out ≫ isospectralToHilbert K h := by
    rw [houtHil, chartAffineFamily_toFerrers]
    rfl
  let t := pullback.lift q out ho ≫ e.hom
  have ht₁ : t ≫ Spec.algebraMap R C = q := by
    rw [← isospectralChartFiberCoordinateIso_inv_fst K L R h]
    change ((pullback.lift q out ho ≫ e.hom) ≫ e.inv ≫ pullback.fst _ _) = q
    rw [Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_fst]
  have ht₂ : t ≫ chartFibreToIsospectral K L R h = out := by
    rw [chartFibreToIsospectral, Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_snd]
  let f : C →ₐ[R] A ⊗[R] B :=
    { __ := (Spec.preimage t).hom
      commutes' := fun r ↦ by
        have hh := ht₁
        rw [← Spec.map_preimage t, ← Spec.map_comp] at hh
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hh)) r }
  have hAlg : f.comp (orderedChartFiberEval K L R) = orderedChartInputEval K D E R := by
    apply MvPolynomial.algHom_ext
    intro a
    have hh : t ≫ Spec.map (CommRingCat.ofHom (orderedChartFiberProjectionRingHom K L R)) =
        orderedPointOf K (orderedAppend (p₁) (p₂)) := by
      rw [← isospectralChartFiberCoordinateIso_inv_toOrderedPoints K L R h]
      calc
        _ = (t ≫ chartFibreToIsospectral K L R h) ≫ isospectralToOrderedPoints K h := by
          simp only [chartFibreToIsospectral, Category.assoc]
        _ = _ := (congrArg (· ≫ isospectralToOrderedPoints K h) ht₂).trans houtOrd
    rw [← Spec.map_preimage t, ← Spec.map_comp, orderedPointOf] at hh
    have hVal := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hh)) (X a)
    rcases a with ⟨a, b⟩
    cases b <;> simpa [f, orderedChartFiberEval, orderedChartInputEval, orderedPointEval] using hVal
  exact ⟨f, hAlg⟩

end QtSelection.Geometry.MonomialChart.Atlas
