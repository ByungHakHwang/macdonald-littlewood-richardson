import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FixedFiberAllocations

/-!
# Relabelling preserves the geometric decomposition by allocations

The action on the selector opens follows from the exact equivariance of
the two-block factorization and the permutations of the two blocks.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart Character

universe u

variable (K : Type u) [Field K] [IsAlgClosed K] [Algebra ℚ K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable (F : AffineFamily PlaneVar K n) (G : AffineFamily PlaneVar K m) (hC : IsCoprime F.ideal G.ideal)
variable (a b : Plane (R := K)) (ha : a ∈ F.ideal) (hb : b ∈ G.ideal) (hab : a + b = 1)

private abbrev labelsAt (_ : Type u) (n m : ℕ) := OrderedLabel.{u} (n + m)

local notation "Labels" => labelsAt K n m
local notation "Alloc" => LabelAllocation Labels n
local notation "A" => F.disjointUnion G hC
local notation "U" => isospectralUnionFiberSelectorOpen K h F G hC a b
local notation "Y" => pullback (isospectralFamilyFiberToField K hn F) (isospectralFamilyFiberToField K hm G)
local notation "iso" => isospectralFixedUnionFiberBlockIso K hn hm h F G hC ha hb hab

include hn hm ha hb hab in
private theorem selectorOpen_relabel_stabilizes
    (g : Equiv.Perm Labels) (g₁ : Equiv.Perm (OrderedLabel.{u} n)) (g₂ : Equiv.Perm (OrderedLabel.{u} m))
    (h₁ : ∀ i : OrderedLabel.{u} n, g ⟨Fin.castAdd m i.down⟩ = ⟨Fin.castAdd m (g₁ i).down⟩)
    (h₂ : ∀ j : OrderedLabel.{u} m, g ⟨Fin.natAdd n j.down⟩ = ⟨Fin.natAdd n (g₂ j).down⟩) :
    isospectralFamilyFiberRelabelMap K h A g ⁻¹ᵁ U = U := by
  let r := isospectralFamilyFiberRelabelMap K h A g
  let t := familyFiberPairRelabelMap K g₁ g₂ hn hm F G
  let q := (iso).hom ≫ (U).ι
  have hc : t ≫ q = q ≫ r := by
    rw [Category.assoc]
    exact isospectralFixedUnionFiberBlockIso_relabel K g g₁ g₂ h₁ h₂ hn hm h F G hC ha hb hab
  have hPoint (y : (Y : Scheme)) : q (t y) = r (q y) :=
    congrArg (fun f : Y ⟶ isospectralFamilyFiber K h A ↦ f y) hc
  have hi : Function.Injective r := (isospectralFamilyFiberRelabelIso K h A g).hom.homeomorph.injective
  have ht : Function.Surjective t := by
    let : IsIso (isospectralFamilyFiberRelabelMap K hn F g₁) :=
      (isospectralFamilyFiberRelabelIso K hn F g₁).isIso_hom
    let : IsIso (isospectralFamilyFiberRelabelMap K hm G g₂) :=
      (isospectralFamilyFiberRelabelIso K hm G g₂).isIso_hom
    let : IsIso t := by
      dsimp only [t, familyFiberPairRelabelMap]
      infer_instance
    exact t.homeomorph.surjective
  have hq (z : (U : Scheme)) : q ((iso).inv z) = (U).ι z := by
    change ((iso).inv ≫ (iso).hom ≫ (U).ι) z = _
    rw [Iso.inv_hom_id_assoc]
  apply SetLike.ext
  intro x
  change r x ∈ U ↔ x ∈ U
  constructor
  · intro hx
    let z : (U : Scheme) := ⟨r x, hx⟩
    obtain ⟨y, hy⟩ := ht ((iso).inv z)
    have he : q y = x := hi (by rw [← hPoint, hy, hq]; rfl)
    rw [← he]
    exact ((iso).hom y).property
  · intro hx
    let z : (U : Scheme) := ⟨x, hx⟩
    have he : q ((iso).inv z) = x := hq z
    rw [← he, ← hPoint]
    exact ((iso).hom (t ((iso).inv z))).property

omit [Field K] [IsAlgClosed K] [Algebra ℚ K] in
private theorem relabel_allocation_factor (g : Equiv.Perm Labels) (s : Alloc) :
    ∃ (π : Equiv.Perm Labels) (π₁ : Equiv.Perm (OrderedLabel.{u} n))
      (π₂ : Equiv.Perm (OrderedLabel.{u} m)),
      (∀ i : OrderedLabel.{u} n, π ⟨Fin.castAdd m i.down⟩ = ⟨Fin.castAdd m (π₁ i).down⟩) ∧
      (∀ j : OrderedLabel.{u} m, π ⟨Fin.natAdd n j.down⟩ = ⟨Fin.natAdd n (π₂ j).down⟩) ∧
      orderedLabelConsecutiveToAllocation (labelAllocationAction n g s) * π =
        g * orderedLabelConsecutiveToAllocation s := by
  classical
  let t := labelAllocationAction n g s
  have hmem (i : Labels) : i ∈ s.val ↔ g i ∈ t.val := by
    simp only [t, labelAllocationAction_apply_val, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  let e := orderedLabelConsecutiveEquiv.{u} n m
  let π₁ : Equiv.Perm (OrderedLabel.{u} n) := (orderedLabelAllocationFirstEquiv s).trans
    ((g.subtypeEquiv hmem).trans (orderedLabelAllocationFirstEquiv t).symm)
  let π₂ : Equiv.Perm (OrderedLabel.{u} m) := (orderedLabelAllocationSecondEquiv s).trans
    ((g.subtypeEquiv (fun i ↦ (hmem i).not)).trans (orderedLabelAllocationSecondEquiv t).symm)
  let π : Equiv.Perm Labels := e.symm.trans ((π₁.sumCongr π₂).trans e)
  have hp₁ (i : OrderedLabel.{u} n) : π (e (.inl i)) = e (.inl (π₁ i)) := by simp [π]
  have hp₂ (i : OrderedLabel.{u} m) : π (e (.inr i)) = e (.inr (π₂ i)) := by simp [π]
  refine ⟨π, π₁, π₂, hp₁, hp₂, ?_⟩
  apply Equiv.ext
  intro i
  obtain ⟨j, rfl⟩ := e.surjective i
  change orderedLabelConsecutiveToAllocation t (π (e j)) = g (orderedLabelConsecutiveToAllocation s (e j))
  cases j with
  | inl j =>
    rw [hp₁]
    change orderedLabelConsecutiveToAllocation t (orderedLabelConsecutiveEquiv n m (.inl (π₁ j))) =
      g (orderedLabelConsecutiveToAllocation s (orderedLabelConsecutiveEquiv n m (.inl j)))
    simp only [orderedLabelConsecutiveToAllocation_apply, orderedLabelAllocationEquiv_inl]
    simp [π₁]
  | inr j =>
    rw [hp₂]
    change orderedLabelConsecutiveToAllocation t (orderedLabelConsecutiveEquiv n m (.inr (π₂ j))) =
      g (orderedLabelConsecutiveToAllocation s (orderedLabelConsecutiveEquiv n m (.inr j)))
    simp only [orderedLabelConsecutiveToAllocation_apply, orderedLabelAllocationEquiv_inr]
    simp [π₂]

include hn hm ha hb hab in
/-- Pulling back an allocation open by a label permutation sends its first
block to the image of the original first block. -/
theorem isospectralUnionFiberAllocationOpen_relabel (g : Equiv.Perm Labels) (s : Alloc) :
    isospectralFamilyFiberRelabelMap K h A g ⁻¹ᵁ isospectralUnionFiberAllocationOpen K h F G hC a b s =
      isospectralUnionFiberAllocationOpen K h F G hC a b (labelAllocationAction n g s) := by
  obtain ⟨π, π₁, π₂, h₁, h₂, hPerm⟩ := relabel_allocation_factor K g s
  change isospectralFamilyFiberRelabelMap K h A g ⁻¹ᵁ
      (isospectralFamilyFiberRelabelMap K h A (orderedLabelConsecutiveToAllocation s) ⁻¹ᵁ U) =
    isospectralFamilyFiberRelabelMap K h A (orderedLabelConsecutiveToAllocation (labelAllocationAction n g s)) ⁻¹ᵁ U
  rw [← Scheme.Hom.comp_preimage, isospectralFamilyFiberRelabelMap_comp, ← hPerm,
    ← isospectralFamilyFiberRelabelMap_comp, Scheme.Hom.comp_preimage,
    selectorOpen_relabel_stabilizes K hn hm h F G hC a b ha hb hab π π₁ π₂ h₁ h₂]

end QtSelection.Geometry.MonomialChart.Atlas
