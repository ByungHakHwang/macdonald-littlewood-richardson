import QtSelection.Geometry.Character.GraphClosureGlobalSign
import QtSelection.Geometry.Punctual.SignAverageStability

/-!
# Geometric block action in affine input coordinates
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QtSelection.Geometry.MonomialChart.Atlas
open QtSelection.Geometry.MonomialChart.Representable
open scoped TensorProduct

namespace QtSelection.Geometry.Character

universe u

set_option quotPrecheck false

set_option hygiene false
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "T" => (A ⊗[R] B)
local notation "left" => Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : A →ₐ[R] T).toRingHom)
local notation "right" => Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : B →ₐ[R] T).toRingHom)
local notation "tensorRelabel" => Spec.map (CommRingCat.ofHom (orderedChartMatchingRelabel K D E R hn hm σ τ).toRingHom)
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m)
  (R : Type u) [CommRing R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords E)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
  (hn : 0 < n) (hm : 0 < m)
  (σ : Equiv.Perm (OrderedLabel.{u} n)) (τ : Equiv.Perm (OrderedLabel.{u} m))

local instance signChartActionRing : CommRing T :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance inferInstance inferInstance

/-- The point of the original isospectral scheme classified by its fibre
coordinate ring over the chosen affine chart. -/
abbrev orderedGraphChartFiberPoint : Spec (CommRingCat.of A) ⟶ isospectralHilbertScheme K hn :=
  (isospectralChartFiberCoordinateIso K D R hn).inv ≫ pullback.snd _ _

/-- The coordinate relabelling also acts on the original absolute
isospectral point of the actual fibre. -/
theorem orderedGraphChartFiberPoint_relabel :
    Spec.map (CommRingCat.ofHom (orderedChartFiberRelabel K D R σ).toRingHom) ≫
      orderedGraphChartFiberPoint K D R hn =
    orderedGraphChartFiberPoint K D R hn ≫ (isospectralRelabelIso K hn σ).hom := by
  rw [orderedGraphChartFiberPoint, ← Category.assoc, isospectralChartFiberCoordinateIso_relabel K hn D R σ]
  simp only [Category.assoc, isospectralChartFiberRelabelMap, pullback.lift_snd]

omit [Algebra ℚ K] [Algebra K R]
    [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
    [IsScalarTower K (CoordinateRing K (ferrersWords E)) R] in
private theorem orderedInputTensor_relabel_fst :
    (tensorRelabel) ≫ (left) = (left) ≫ Spec.map (CommRingCat.ofHom (orderedChartFiberRelabel K D R σ).toRingHom) := by
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply RingHom.ext
  intro x
  change orderedChartMatchingRelabel K D E R hn hm σ τ (x ⊗ₜ[R] (1 : B)) =
    orderedChartFiberRelabel K D R σ x ⊗ₜ[R] (1 : B)
  simp [orderedChartMatchingRelabel, orderedChartFiberRelabelEquiv]

omit [Algebra ℚ K] [Algebra K R]
    [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
    [IsScalarTower K (CoordinateRing K (ferrersWords E)) R] in
private theorem orderedInputTensor_relabel_snd :
    (tensorRelabel) ≫ (right) = (right) ≫ Spec.map (CommRingCat.ofHom (orderedChartFiberRelabel K E R τ).toRingHom) := by
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply RingHom.ext
  intro x
  change orderedChartMatchingRelabel K D E R hn hm σ τ ((1 : A) ⊗ₜ[R] x) =
    (1 : A) ⊗ₜ[R] orderedChartFiberRelabel K E R τ x
  simp [orderedChartMatchingRelabel, orderedChartFiberRelabelEquiv]

/-- The native affine tensor action of the two input permutations represents
exactly the global block action on their ordered pair. -/
theorem orderedGraphTensorChart_relabel (j : Spec (CommRingCat.of T) ⟶ isospectralPair K hn hm)
    (hFirst : j ≫ pullback.fst (isospectralToBase K hn) (isospectralToBase K hm) =
      (left) ≫ orderedGraphChartFiberPoint K D R hn)
    (hSecond : j ≫ pullback.snd (isospectralToBase K hn) (isospectralToBase K hm) =
      (right) ≫ orderedGraphChartFiberPoint K E R hm) :
    (tensorRelabel) ≫ j = j ≫ isospectralPairBlockRelabel σ τ K hn hm := by
  apply pullback.hom_ext
  · calc
      _ = (left) ≫ orderedGraphChartFiberPoint K D R hn ≫ (isospectralRelabelIso K hn σ).hom := by
        rw [Category.assoc, hFirst, ← Category.assoc, orderedInputTensor_relabel_fst, Category.assoc,
          orderedGraphChartFiberPoint_relabel]
      _ = _ := by
        rw [Category.assoc j, isospectralPairBlockRelabel, pullback.map, pullback.lift_fst,
          ← Category.assoc j, hFirst]
        simp only [Category.assoc]
  · calc
      _ = (right) ≫ orderedGraphChartFiberPoint K E R hm ≫ (isospectralRelabelIso K hm τ).hom := by
        rw [Category.assoc, hSecond, ← Category.assoc, orderedInputTensor_relabel_snd, Category.assoc,
          orderedGraphChartFiberPoint_relabel]
      _ = _ := by
        rw [Category.assoc j, isospectralPairBlockRelabel, pullback.map, pullback.lift_snd,
          ← Category.assoc j, hSecond]
        simp only [Category.assoc]

end QtSelection.Geometry.Character
