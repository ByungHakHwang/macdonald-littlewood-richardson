import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualSmallerOverlap
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedChartCanonicalPullback
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberCoordinateNaturality

/-!
# The common affine source of the ordered nested incidence
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Character Representable

universe u

set_option quotPrecheck false
set_option maxHeartbeats 2100000

set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "R" => nestedChartRing K D E
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

/-- The smaller ordered projection of a nested tensor chart is the
actual isospectral projection of the smaller affine fibre. -/
@[reassoc]
theorem orderedNestedTensorChartInclusion_comp_smallerIsospectral :
    orderedNestedTensorChartInclusion K k D E ≫ orderedNestedFirstToSmall K k =
      (isospectralChartFiberCoordinateIso K D R hn).inv ≫ pullback.snd _ _ := by
  simp only [orderedNestedTensorChartInclusion, orderedNestedCompatibleChartTensorIso,
    Iso.trans_inv, Category.assoc, IsPullback.isoPullback_inv_snd]

section Coefficient

variable (Q : Type u) [CommRing Q] [Algebra (CoordinateRing K (ferrersWords D)) Q]

local notation "ι" => orderedNestedTensorChartInclusion K k D E

private theorem orderedNestedTensorChartInclusion_fibre_smaller (u₀ : R →ₐ[CoordinateRing K (ferrersWords D)] Q) :
    let s := Spec.map (CommRingCat.ofHom (orderedChartFiberCoefficientHom K D R Q u₀).toRingHom)
    s ≫ ι ≫ orderedNestedFirstToSmall K k =
      (isospectralChartFiberCoordinateIso K D Q hn).inv ≫ pullback.snd _ _ := by
  intro s
  exact (congrArg (s ≫ ·) (orderedNestedTensorChartInclusion_comp_smallerIsospectral K k D E)).trans
    (isospectralChartFiberCoordinateIso_inv_snd_naturality K D hn R Q u₀)

private theorem orderedNestedTensorChartInclusion_fibre_forget (u₀ : R →ₐ[CoordinateRing K (ferrersWords D)] Q) :
    let s := Spec.map (CommRingCat.ofHom (orderedChartFiberCoefficientHom K D R Q u₀).toRingHom)
    s ≫ ι ≫ orderedNestedFirstToNested K k =
      Spec.algebraMap Q (orderedChartFiberRing K D Q) ≫
        Spec.map (CommRingCat.ofHom u₀.toRingHom) ≫ nestedChartToGlobal K D E hn hm := by
  intro s
  refine (congrArg (s ≫ ·) (orderedNestedTensorChartInclusion_comp_forget K k D E)).trans ?_
  exact orderedChartFiberCoefficientHom_specMap_algebraMap_assoc K D R Q u₀ (nestedChartToGlobal K D E hn hm)

end Coefficient

variable (D' : FerrersIndex.{u} (k + 1)) (E' : FerrersIndex.{u} ((k + 1) + 1))

local notation "R'" => nestedChartRing K D' E'
local notation "B" => CoordinateRing K (ferrersWords D)
local notation "B'" => CoordinateRing K (ferrersWords D')
local notation "T" => nestedChartOverlapRing K D E D' E'
local notation "f" => nestedChartOverlapFirstCoeffHom K D E D' E'
local notation "g" => nestedChartOverlapSecondCoeffHom K D E D' E' hn hm
local notation "O₁" => orderedChartFiberRing K D T
local notation "O₂" => orderedChartFiberRing K D' T

attribute [local instance] nestedChartOverlapAlgebra orderedNestedOverlapFirstSmallerAlgebra
  orderedNestedOverlapSecondSmallerAlgebra

omit [Algebra ℚ K] [IsAlgClosed K] [Flat (isospectralToHilbert K hn)] in
/-- The first coefficient map is linear over the smaller chart. -/
def orderedNestedOverlapFirstCoeffOverSmaller : R →ₐ[B] T :=
  { __ := (f).toRingHom, commutes' := fun _ ↦ rfl }

omit [Algebra ℚ K] [IsAlgClosed K] [Flat (isospectralToHilbert K hn)] in
/-- The second coefficient map is linear over its own smaller chart. -/
def orderedNestedOverlapSecondCoeffOverSmaller : R' →ₐ[B'] T :=
  { __ := (g).toRingHom, commutes' := fun _ ↦ rfl }

local notation "fₛ" => orderedNestedOverlapFirstCoeffOverSmaller K k D E D' E'
local notation "gₛ" => orderedNestedOverlapSecondCoeffOverSmaller K k D E D' E'
local notation "fᵒ" => Spec.map (CommRingCat.ofHom (orderedChartFiberCoefficientHom K D R T (fₛ)).toRingHom)
local notation "gᵒ" => Spec.map (CommRingCat.ofHom (orderedChartFiberCoefficientHom K D' R' T (gₛ)).toRingHom)
local notation "c" => orderedNestedTensorChartInclusion K k D E
local notation "c'" => orderedNestedTensorChartInclusion K k D' E'
local notation "p" => orderedNestedFirstToNested K k
local notation "q" => orderedNestedFirstToSmall K k
local notation "H" => orderedNestedOverlapSmaller_classifying_eq K k D D' E E'
local notation "t" => Spec.map (CommRingCat.ofHom (orderedChartFiberOverlapEquiv K D D' hn T (H)).toRingHom)

/-- The affine ordered overlap has the same map to the actual ordered
nested scheme in both tensor-chart presentations. -/
theorem orderedNestedTensorChartInclusion_overlap : fᵒ ≫ c = t ≫ gᵒ ≫ c' := by
  let s₁ := (isospectralChartFiberCoordinateIso K D T hn).inv ≫ pullback.snd _ _
  let s₂ := (isospectralChartFiberCoordinateIso K D' T hn).inv ≫ pullback.snd _ _
  let x₁ := Spec.algebraMap T O₁
  let x₂ := Spec.algebraMap T O₂
  let p₁ := Spec.map (CommRingCat.ofHom (f).toRingHom) ≫ nestedChartToGlobal K D E hn hm
  let p₂ := Spec.map (CommRingCat.ofHom (g).toRingHom) ≫ nestedChartToGlobal K D' E' hn hm
  have hs₁ : fᵒ ≫ c ≫ q = s₁ := orderedNestedTensorChartInclusion_fibre_smaller K k D E T (fₛ)
  have hs₂ : gᵒ ≫ c' ≫ q = s₂ := orderedNestedTensorChartInclusion_fibre_smaller K k D' E' T (gₛ)
  have hp₁ : fᵒ ≫ c ≫ p = x₁ ≫ p₁ := orderedNestedTensorChartInclusion_fibre_forget K k D E T (fₛ)
  have hp₂ : gᵒ ≫ c' ≫ p = x₂ ≫ p₂ := orderedNestedTensorChartInclusion_fibre_forget K k D' E' T (gₛ)
  have hP : p₁ = p₂ := nestedChartOverlapClassifying_eq K (n := k + 1) hn D D' E E'
  have hT : t ≫ x₂ = x₁ := orderedChartFiberOverlapEquiv_specMap_fst K D D' hn T (H)
  have hS : t ≫ s₂ = s₁ := orderedChartFiberOverlapEquiv_specMap_snd K D D' hn T (H)
  apply (orderedNestedFirst_isPullback_of_smallerFlat K k).hom_ext
  · calc
      _ = fᵒ ≫ c ≫ q := Category.assoc _ _ _
      _ = s₁ := hs₁
      _ = t ≫ s₂ := hS.symm
      _ = t ≫ gᵒ ≫ c' ≫ q := congrArg (t ≫ ·) hs₂.symm
      _ = _ := by simp only [Category.assoc]
  · calc
      _ = fᵒ ≫ c ≫ p := Category.assoc _ _ _
      _ = x₁ ≫ p₁ := hp₁
      _ = x₁ ≫ p₂ := congrArg (x₁ ≫ ·) hP
      _ = t ≫ x₂ ≫ p₂ := (congrArg (· ≫ p₂) hT.symm).trans (Category.assoc _ _ _)
      _ = t ≫ gᵒ ≫ c' ≫ p := congrArg (t ≫ ·) hp₂.symm
      _ = _ := by simp only [Category.assoc]

end QtSelection.Geometry.MonomialChart.Atlas
