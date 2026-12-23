import QtSelection.Geometry.Character.OrderedLabelAllocation
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberRelabel
import QtSelection.Geometry.ClopenDecomposition

/-!
# Allocations of labels in an actual ordered fibre

The canonical block map gives all other allocation maps by relabelling.
When their affine open images are a disjoint cover, the ordered fibre
algebra is the product of the corresponding tensor algebras.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

variable (S : Type u) [CommRing S] (K : Type u) [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (F : FerrersIndex.{u} (n + m))
variable [Algebra (CoordinateRing S (ferrersWords D)) K]
  [Algebra (CoordinateRing S (ferrersWords E)) K] [Algebra (CoordinateRing S (ferrersWords F)) K]

private abbrev allocationsAt (_ : Type u) (n m : ℕ) := LabelAllocation (OrderedLabel.{u} (n + m)) n

local notation "A" => orderedChartFiberRing S D K
local notation "B" => orderedChartFiberRing S E K
local notation "C" => orderedChartFiberRing S F K
local notation "T" => A ⊗[K] B
local notation "I" => allocationsAt K n m
local notation "coord₁" => orderedChartFiberCoordinate S D K
local notation "coord₂" => orderedChartFiberCoordinate S E K
local notation "coord" => orderedChartFiberCoordinate S F K

/-- Transport the canonical block map to a prescribed allocation of the labels. -/
def orderedChartFiberAllocationHom (f₀ : C →ₐ[K] T) (s : I) : C →ₐ[K] T :=
  f₀.comp (orderedChartFiberRelabel S F K (orderedLabelConsecutiveToAllocation s).symm)

/-- The transported block map keeps the coordinates of its first block. -/
theorem orderedChartFiberAllocationHom_coord_first (f₀ : C →ₐ[K] T)
    (h₁ : ∀ (i : OrderedLabel.{u} n) (b : Bool),
      f₀ (coord (orderedLabelConsecutiveEquiv n m (Sum.inl i), b)) = coord₁ (i, b) ⊗ₜ[K] (1 : B))
    (s : I) (i : OrderedLabel.{u} n) (b : Bool) :
    orderedChartFiberAllocationHom S K D E F f₀ s (coord (orderedLabelAllocationEquiv s (Sum.inl i), b)) =
      coord₁ (i, b) ⊗ₜ[K] (1 : B) := by
  rw [← orderedLabelConsecutiveToAllocation_apply s (Sum.inl i), orderedChartFiberAllocationHom,
    AlgHom.comp_apply, orderedChartFiberRelabel_coordinate, Equiv.symm_apply_apply, h₁]

/-- The transported block map keeps the coordinates of its second block. -/
theorem orderedChartFiberAllocationHom_coord_second (f₀ : C →ₐ[K] T)
    (h₂ : ∀ (j : OrderedLabel.{u} m) (b : Bool),
      f₀ (coord (orderedLabelConsecutiveEquiv n m (Sum.inr j), b)) = (1 : A) ⊗ₜ[K] coord₂ (j, b))
    (s : I) (j : OrderedLabel.{u} m) (b : Bool) :
    orderedChartFiberAllocationHom S K D E F f₀ s (coord (orderedLabelAllocationEquiv s (Sum.inr j), b)) =
      (1 : A) ⊗ₜ[K] coord₂ (j, b) := by
  rw [← orderedLabelConsecutiveToAllocation_apply s (Sum.inr j), orderedChartFiberAllocationHom,
    AlgHom.comp_apply, orderedChartFiberRelabel_coordinate, Equiv.symm_apply_apply, h₂]

/-- The range of the morphism induced by a block allocation on prime spectra. -/
def orderedChartFiberAllocationRange (f₀ : C →ₐ[K] T) (s : I) : Set (PrimeSpectrum C) :=
  Set.range (PrimeSpectrum.comap (R := C) (S := T) (orderedChartFiberAllocationHom S K D E F f₀ s).toRingHom)

variable (f₀ : orderedChartFiberRing S F K →ₐ[K]
  orderedChartFiberRing S D K ⊗[K] orderedChartFiberRing S E K)

local notation "alloc" => orderedChartFiberAllocationHom S K D E F f₀
local notation "allocRange" => orderedChartFiberAllocationRange S K D E F f₀

/-- An allocation map is an open immersion when the canonical block map is. -/
theorem orderedChartFiberAllocationHom_isOpenImmersion (h : 0 < n + m)
    (hOpen : IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := C) (S := T) f₀.toRingHom))) (s : I) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := C) (S := T) (alloc s).toRingHom)) := by
  let σ := (orderedLabelConsecutiveToAllocation s).symm
  let r := orderedChartFiberRelabelEquiv S F K h σ
  let e := r.toRingEquiv.toCommRingCatIso
  have he : (CommRingCat.ofHom (R := C) (S := T) (alloc s).toRingHom) = e.hom ≫ CommRingCat.ofHom (R := C) (S := T) f₀.toRingHom := rfl
  rw [he, Spec.map_comp]
  let : IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := C) (S := T) f₀.toRingHom)) := hOpen
  infer_instance

/-- The corresponding affine open cover presents the actual total chart fibre
as a product of its allocation algebras. -/
def orderedChartFiberAllocationProduct (h : 0 < n + m)
    (hOpen : IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := C) (S := T) f₀.toRingHom)))
    (hDisjoint : Pairwise fun i j : I ↦ Disjoint (allocRange i) (allocRange j))
    (hCover : ∀ p : PrimeSpectrum C, ∃ i : I, p ∈ allocRange i) : C ≃ₐ[K] (I → T) :=
  clopenSpecProductEquiv («A» := C) («B» := fun _ : I ↦ T) alloc (orderedChartFiberAllocationHom_isOpenImmersion S K D E F f₀ h hOpen)
    hDisjoint hCover

@[simp]
theorem orderedChartFiberAllocationProduct_apply (h : 0 < n + m)
    (hOpen : IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := C) (S := T) f₀.toRingHom)))
    (hDisjoint : Pairwise fun i j : I ↦ Disjoint (allocRange i) (allocRange j))
    (hCover : ∀ p : PrimeSpectrum C, ∃ i : I, p ∈ allocRange i) (x : C) (s : I) :
    orderedChartFiberAllocationProduct S K D E F f₀ h hOpen hDisjoint hCover x s = alloc s x := rfl

end QtSelection.Geometry.Character
