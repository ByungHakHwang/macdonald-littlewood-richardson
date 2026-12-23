import QtSelection.Geometry.Polygraph.BlockAlternation
import QtSelection.Geometry.Polygraph.BlockCoordinates

/-!
# Alternation of products in independent added groups
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

private theorem signedProduct_sum {R ι β : Type*} [CommRing R]
    [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    (c : R) (p : β → Equiv.Perm ι → R) :
    (∑ w : β → Equiv.Perm ι, blockLabelSign ι β w • (c * ∏ b, p b (w b))) =
      c * ∏ b, ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • p b σ := by
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  simp only [Units.smul_def, blockLabelSign, zsmul_eq_mul, Int.cast_prod, Finset.prod_mul_distrib]
  ac_rfl

variable (K : Type*) [Field K] (ι β : Type*) [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]

local notation "B" => OrderedRing K ι
local notation "e" => identityBlockRestriction K ι β
local notation "o" => originalCoordinates K ι (β × ι)
local notation "a" => blockCoordinates K ι β

omit [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β] in
private theorem identityBlockRestriction_relabel_blockCoordinates
    (w : β → Equiv.Perm ι) (b : β) (p : B) :
    e (relabelAdded K ι (β × ι) (blockLabelMap ι β w) (a b p)) =
      rename (fun v : ι × Bool ↦ (w b v.1, v.2)) p := by
  have h := DFunLike.congr_fun (relabelAdded_blockCoordinates K ι β w b) p
  change relabelAdded K ι (β × ι) (blockLabelMap ι β w) (a b p) =
    a b (rename (fun v : ι × Bool ↦ (w b v.1, v.2)) p) at h
  rw [h]
  exact identityBlockRestriction_blockCoordinates K ι β b _

/-- Evaluation on the identity assignment turns the joint alternation of
a product into the product of the alternations of the block factors. -/
theorem blockAlternation_restrict_product (c : B) (p : β → B) :
    e (blockAlternation K ι β (o c * ∏ b, a b (p b))) =
      c * ∏ b, ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ •
        rename (fun v : ι × Bool ↦ (σ v.1, v.2)) (p b) := by
  let pol (b : β) (σ : Equiv.Perm ι) : B := rename (fun v : ι × Bool ↦ (σ v.1, v.2)) (p b)
  have hc : e (o c) = c :=
    DFunLike.congr_fun (restrict_originalCoordinates K ι (β × ι) Prod.snd) c
  have he (w : β → Equiv.Perm ι) :
      e (relabelAdded K ι (β × ι) (blockLabelMap ι β w) (o c * ∏ b, a b (p b))) =
        c * ∏ b, pol b (w b) := by
    rw [map_mul, relabelAdded_originalCoordinates, map_mul, hc, map_prod, map_prod]
    congr 1
    exact Finset.prod_congr rfl (fun b _ ↦ identityBlockRestriction_relabel_blockCoordinates K ι β w b (p b))
  rw [blockAlternation, map_sum]
  simp only [map_zsmul, he]
  exact signedProduct_sum c pol

end QtSelection.Geometry.Polygraph
