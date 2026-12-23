import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedOverlapSections

/-!
# The structural ring map on the actual ordered overlap
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Character Representable

universe u

set_option quotPrecheck false
set_option maxHeartbeats 1700000

private theorem orderedOpenRestriction_appLE {X Y : Scheme.{u}} (π : Y ⟶ X)
    {V U : X.Opens} (hVU : V ≤ U) {W : Y.Opens} (hW : W = π ⁻¹ᵁ U) :
    X.presheaf.map (homOfLE hVU).op ≫ π.app V =
      π.appLE U W hW.le ≫ Y.presheaf.map (homOfLE (show π ⁻¹ᵁ V ≤ W from
        hW.symm ▸ π.preimage_mono hVU)).op := by
  rw [← π.appLE_eq_app, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

private theorem orderedOverlapCoefficientScalar {B S L C : Type u}
    [CommRing B] [CommRing S] [CommRing L] [CommRing C] [Algebra B S] [Algebra B L]
    [Algebra B C] (u : S →ₐ[B] L) (r : S) :
    Algebra.TensorProduct.map u (AlgHom.id B C) (algebraMap S (S ⊗[B] C) r) =
      algebraMap L (L ⊗[B] C) (u r) := by
  change Algebra.TensorProduct.map u (AlgHom.id B C) (r ⊗ₜ[B] (1 : C)) = u r ⊗ₜ[B] (1 : C)
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "R" => nestedChartRing K D E
local notation "T" => nestedChartOverlapRing K D E D' E'
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "Z" => orderedNestedFirstScheme K k
local notation "A₁" => orderedChartFiberRing K D T
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "j'" => nestedChartToGlobal K D' E' hn hm
local notation "c" => orderedNestedTensorChartInclusion K k D E
local notation "p" => orderedNestedFirstToNested K k
local notation "U" => (j).opensRange ⊓ (j').opensRange
local notation "W" => p ⁻¹ᵁ (U)
local notation "σ" => orderedNestedOverlapSectionIso K k D E D' E'
local notation "τ" => nestedChartOverlapSectionIso K (n := k + 1) hn D D' E E'
local notation "f" => orderedNestedOverlapFirstCoeffOverSmaller K k D E D' E'
local notation "f₀" => orderedChartFiberCoefficientHom K D R T (f)
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  (D' : FerrersIndex.{u} (k + 1)) (E' : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

attribute [local instance] nestedChartOverlapAlgebra orderedNestedOverlapFirstSmallerAlgebra

/-- The structural map on the common ordered open agrees with coefficient
extension on functions coming from the first ordinary Ferrers chart. -/
theorem orderedNestedOverlapStructure_baseChartCoefficients (r : R) :
    (σ).hom ((p).app (U) ((τ).inv (algebraMap R T r))) = algebraMap T A₁ (algebraMap R T r) := by
  let hj : (U) ≤ (j).opensRange := inf_le_left
  let hC : (c).opensRange = p ⁻¹ᵁ (j).opensRange := orderedNestedTensorChartInclusion_opensRange K k D E
  let hL : (W) ≤ (c).opensRange := hC.symm ▸ (p).preimage_mono hj
  let rU : Γ(N, (j).opensRange) ⟶ Γ(N, U) := (N).presheaf.map (homOfLE hj).op
  let rW : Γ(Z, (c).opensRange) ⟶ Γ(Z, W) := (Z).presheaf.map (homOfLE hL).op
  let px : Γ(N, (j).opensRange) ⟶ Γ(Z, (c).opensRange) := (p).appLE (j).opensRange (c).opensRange hC.le
  let j₀ := affineSpecOpenCoordinateIso (j)
  let c₀ := affineSpecOpenCoordinateIso (c)
  let x := j₀.inv r
  let y := c₀.inv (algebraMap R A r)
  have hrU := nestedChartOverlapSectionIso_restrict_first K (n := k + 1) hn D D' E E'
  have hrW : rW ≫ (σ).hom = c₀.hom ≫ CommRingCat.ofHom (f₀).toRingHom :=
    orderedNestedOverlapSectionIso_restrict_first K k D E D' E'
  have hPre : rU ≫ (p).app (U) = px ≫ rW := orderedOpenRestriction_appLE p hj hC
  have hReg : px ≫ c₀.hom = j₀.hom ≫ CommRingCat.ofHom (algebraMap R A) :=
    affineSpecOpenCoordinateIso_comp (j) (c) (p) (CommRingCat.ofHom (algebraMap R A))
      (orderedNestedTensorChartInclusion_comp_forget K k D E) hC.le
  have hx : (τ).inv (algebraMap R T r) = rU x := by
    apply (ConcreteCategory.bijective_of_isIso (τ).hom).1
    rw [Iso.inv_hom_id_apply]
    have hv := congrArg (fun m ↦ m x) hrU
    exact (hv.trans (congrArg (algebraMap R T) (j₀.inv_hom_id_apply r))).symm
  have hy : px x = y := by
    apply (ConcreteCategory.bijective_of_isIso c₀.hom).1
    rw [Iso.inv_hom_id_apply]
    have hv := congrArg (fun m : Γ(N, (j).opensRange) ⟶ CommRingCat.of A ↦ m x) hReg
    exact hv.trans (congrArg (algebraMap R A) (j₀.inv_hom_id_apply r))
  have hz : (p).app (U) (rU x) = rW (px x) :=
    congrArg (fun m : Γ(N, (j).opensRange) ⟶ Γ(Z, W) ↦ m x) hPre
  have hv : (σ).hom (rW y) = (f₀) (algebraMap R A r) :=
    (congrArg (fun m : Γ(Z, (c).opensRange) ⟶ CommRingCat.of A₁ ↦ m y) hrW).trans
      (congrArg (f₀) (c₀.inv_hom_id_apply (algebraMap R A r)))
  rw [hx, hz, hy, hv]
  exact orderedOverlapCoefficientScalar (f) r

end QtSelection.Geometry.MonomialChart.Atlas
