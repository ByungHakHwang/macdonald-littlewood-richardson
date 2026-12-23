import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedDisjointUnion
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedDisjointSplit

/-!
# Haiman's separated-block factorization of the ordered nested morphism
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u


variable (K : Type u) [Field K] [IsAlgClosed K] [Algebra ℚ K] {n : ℕ} (hn : 0 < n) (k : ℕ)

local notation "r₁" => Nat.succ_pos k
local notation "r₂" => Nat.succ_pos (k + 1)
local notation "h₁" => Nat.add_pos_left hn (k + 1)
local notation "h₂" => Nat.add_pos_left hn (k + 2)
local notation "bL" => isospectralToBase K hn
local notation "PO" => orderedNestedBlockProductOpen K hn k
local notation "P" => (PO : Scheme)
local notation "YO" => orderedNestedBlocksSeparatedOpen K hn k
local notation "Y" => (YO : Scheme)
local notation "s₁" => orderedNestedSplitSmallerPair K hn k
local notation "s₂" => orderedNestedSplitLargerPair K hn k
local notation "R" => orderedNestedSplitRight K hn k
local notation "l₂" => orderedBlockFirstInput K hn r₂ s₂
local notation "D₁" => isospectralPairDisjointOpen K hn r₁
local notation "D₂" => isospectralPairDisjointOpen K hn r₂
local notation "U₁" => isospectralBlocksSeparatedOpen K h₁
local notation "U₂" => isospectralBlocksSeparatedOpen K h₂
local notation "e₁" => isospectralDisjointBlockIso K hn r₁ h₁
local notation "e₂" => isospectralDisjointBlockIso K hn r₂ h₂
local notation "a₁" => orderedNestedBlocksSeparatedToSmallerOpen K hn k
local notation "a₂" => orderedNestedBlocksSeparatedToLargerOpen K hn k
local notation "u₁" => orderedNestedBlockProductOpenToSmallerPair K hn k
local notation "u₂" => orderedNestedBlockProductOpenToLargerPair K hn k
local notation "f" => orderedNestedBlockUnionToSeparatedOpen K hn k

private def orderedNestedSplitToProduct : Y ⟶ orderedNestedBlockProduct K hn k :=
  pullback.lift l₂ R (by
    rw [← Category.assoc R, orderedNestedSplitRight_toLarge]
    have h : pullback.fst bL (isospectralToBase K r₂) ≫ bL =
        pullback.snd bL (isospectralToBase K r₂) ≫ isospectralToBase K r₂ := pullback.condition
    simpa only [Category.assoc, orderedBlockFirstInput, orderedBlockSecondInput] using
      congrArg ((s₂ ≫ (D₂).ι) ≫ ·) h)

local notation "β" => orderedNestedSplitToProduct K hn k

private theorem orderedNestedSplitToProduct_toLarge :
    β ≫ orderedNestedBlockProductToLargerPair K hn k = s₂ ≫ (D₂).ι := by
  apply pullback.hom_ext
  · simp only [Category.assoc, orderedNestedBlockProductToLargerPair_fst,
      orderedNestedSplitToProduct, pullback.lift_fst, orderedBlockFirstInput]
  · simp only [Category.assoc, orderedNestedBlockProductToLargerPair_snd,
      orderedNestedSplitToProduct, pullback.lift_snd_assoc]
    exact orderedNestedSplitRight_toLarge K hn k

private theorem orderedNestedSplitToProduct_toSmall :
    β ≫ orderedNestedBlockProductToSmallerPair K hn k = s₁ ≫ (D₁).ι := by
  apply pullback.hom_ext
  · simp only [Category.assoc, orderedNestedBlockProductToSmallerPair_fst, orderedNestedSplitToProduct,
      pullback.lift_fst, ← orderedNestedSplit_left_eq]
  · simp only [Category.assoc, orderedNestedBlockProductToSmallerPair_snd,
      orderedNestedSplitToProduct, pullback.lift_snd_assoc]
    exact orderedNestedSplitRight_toSmall K hn k

/-- Splitting the two support blocks is a morphism to the open product. -/
def orderedNestedBlockSplit : Y ⟶ P :=
  IsOpenImmersion.lift (PO).ι β (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change (β ≫ orderedNestedBlockProductToLargerPair K hn k ≫ isospectralPairAppendedPoints K hn r₂) x ∈
      orderedBlocksSeparatedOpen K n (k + 2)
    rw [← Category.assoc, orderedNestedSplitToProduct_toLarge, Category.assoc]
    let p : isospectralPair K hn r₂ := (D₂).ι (s₂ x)
    have hx : p ∈ D₂ := (s₂ x).property
    rw [isospectralPairDisjointOpen_eq_orderedPreimage] at hx
    exact hx)

local notation "i" => orderedNestedBlockSplit K hn k

theorem orderedNestedBlockSplit_comp_ι : i ≫ (PO).ι = β :=
  IsOpenImmersion.lift_fac _ _ _

theorem orderedNestedBlockSplit_toSmallerPair : i ≫ u₁ = s₁ := by
  apply (cancel_mono (D₁).ι).mp
  rw [Category.assoc, orderedNestedBlockProductOpenToSmallerPair_comp_ι, ← Category.assoc,
    orderedNestedBlockSplit_comp_ι, orderedNestedSplitToProduct_toSmall]

theorem orderedNestedBlockSplit_toLargerPair : i ≫ u₂ = s₂ := by
  apply (cancel_mono (D₂).ι).mp
  rw [Category.assoc, orderedNestedBlockProductOpenToLargerPair_comp_ι, ← Category.assoc,
    orderedNestedBlockSplit_comp_ι, orderedNestedSplitToProduct_toLarge]

private theorem orderedNestedBlockUnionToSeparatedOpen_comp_smaller : f ≫ a₁ = u₁ ≫ (e₁).hom := by
  apply (cancel_mono (U₁).ι).mp
  rw [Category.assoc, orderedNestedBlocksSeparatedToSmallerOpen_comp_ι, ← Category.assoc f,
    orderedNestedBlockUnionToSeparatedOpen_comp_ι, orderedNestedBlockUnion_toSmall,
    orderedNestedBlockUnionSmall, Category.assoc]

private theorem orderedNestedBlockUnionToSeparatedOpen_comp_larger : f ≫ a₂ = u₂ ≫ (e₂).hom := by
  apply (cancel_mono (U₂).ι).mp
  rw [Category.assoc, orderedNestedBlocksSeparatedToLargerOpen_comp_ι, ← Category.assoc f,
    orderedNestedBlockUnionToSeparatedOpen_comp_ι, orderedNestedBlockUnion_toLarge,
    orderedNestedBlockUnionLarge, Category.assoc]

omit [IsAlgClosed K] in
private theorem orderedNestedBlockProductPair_hom_ext {T : Scheme.{u}}
    {a b : T ⟶ orderedNestedBlockProduct K hn k}
    (hs : a ≫ orderedNestedBlockProductToSmallerPair K hn k =
      b ≫ orderedNestedBlockProductToSmallerPair K hn k)
    (hl : a ≫ orderedNestedBlockProductToLargerPair K hn k =
      b ≫ orderedNestedBlockProductToLargerPair K hn k) : a = b := by
  apply pullback.hom_ext
  · simpa only [Category.assoc, orderedNestedBlockProductToLargerPair_fst] using
      congrArg (· ≫ pullback.fst _ _) hl
  · apply orderedNestedFirst_hom_ext_of_small_large K k
    · simpa only [Category.assoc, orderedNestedBlockProductToSmallerPair_snd] using
        congrArg (· ≫ pullback.snd _ _) hs
    · simpa only [Category.assoc, orderedNestedBlockProductToLargerPair_snd] using
        congrArg (· ≫ pullback.snd _ _) hl

private theorem orderedNestedBlockRoundtripProductSmall : (f ≫ i) ≫ u₁ = u₁ := by
  calc
    _ = f ≫ s₁ := (Category.assoc f i u₁).trans
      (congrArg (f ≫ ·) (orderedNestedBlockSplit_toSmallerPair K hn k))
    _ = (f ≫ a₁) ≫ (e₁).inv := (Category.assoc _ _ _).symm
    _ = (u₁ ≫ (e₁).hom) ≫ (e₁).inv :=
      congrArg (· ≫ (e₁).inv) (orderedNestedBlockUnionToSeparatedOpen_comp_smaller K hn k)
    _ = _ := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem orderedNestedBlockRoundtripProductLarge : (f ≫ i) ≫ u₂ = u₂ := by
  calc
    _ = f ≫ s₂ := (Category.assoc f i u₂).trans
      (congrArg (f ≫ ·) (orderedNestedBlockSplit_toLargerPair K hn k))
    _ = (f ≫ a₂) ≫ (e₂).inv := (Category.assoc _ _ _).symm
    _ = (u₂ ≫ (e₂).hom) ≫ (e₂).inv :=
      congrArg (· ≫ (e₂).inv) (orderedNestedBlockUnionToSeparatedOpen_comp_larger K hn k)
    _ = _ := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem orderedNestedBlockRoundtripSeparatedSmall : (i ≫ f) ≫ a₁ = a₁ := by
  calc
    _ = i ≫ (u₁ ≫ (e₁).hom) :=
      (Category.assoc _ _ _).trans
        (congrArg (i ≫ ·) (orderedNestedBlockUnionToSeparatedOpen_comp_smaller K hn k))
    _ = s₁ ≫ (e₁).hom :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (e₁).hom) (orderedNestedBlockSplit_toSmallerPair K hn k))
    _ = _ := by rw [orderedNestedSplitSmallerPair, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem orderedNestedBlockRoundtripSeparatedLarge : (i ≫ f) ≫ a₂ = a₂ := by
  calc
    _ = i ≫ (u₂ ≫ (e₂).hom) :=
      (Category.assoc _ _ _).trans
        (congrArg (i ≫ ·) (orderedNestedBlockUnionToSeparatedOpen_comp_larger K hn k))
    _ = s₂ ≫ (e₂).hom :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (e₂).hom) (orderedNestedBlockSplit_toLargerPair K hn k))
    _ = _ := by rw [orderedNestedSplitLargerPair, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Haiman §3.5.5 for positive first block and distinguished block of
length at least two, as an actual isomorphism on the separated opens. -/
def orderedNestedDisjointBlockIso : P ≅ Y where
  hom := f
  inv := i
  hom_inv_id := by
    apply (cancel_mono (PO).ι).mp
    apply orderedNestedBlockProductPair_hom_ext K hn k
    · rw [Category.id_comp, Category.assoc, ← orderedNestedBlockProductOpenToSmallerPair_comp_ι,
        ← Category.assoc, orderedNestedBlockRoundtripProductSmall]
    · rw [Category.id_comp, Category.assoc, ← orderedNestedBlockProductOpenToLargerPair_comp_ι,
        ← Category.assoc, orderedNestedBlockRoundtripProductLarge]
  inv_hom_id := by
    apply (cancel_mono (YO).ι).mp
    apply orderedNestedFirst_hom_ext_of_small_large K (n + k)
    · rw [Category.id_comp, Category.assoc, ← orderedNestedBlocksSeparatedToSmallerOpen_comp_ι,
        ← Category.assoc, orderedNestedBlockRoundtripSeparatedSmall]
    · rw [Category.id_comp, Category.assoc, ← orderedNestedBlocksSeparatedToLargerOpen_comp_ι,
        ← Category.assoc, orderedNestedBlockRoundtripSeparatedLarge]

/-- Under the separated factorization the proper projection is the identity
on the first block and the nested proper projection on the larger right member. -/
theorem orderedNestedDisjointBlockIso_hom_comp_toLarger :
    (orderedNestedDisjointBlockIso K hn k).hom ≫ a₂ = u₂ ≫ (e₂).hom :=
  orderedNestedBlockUnionToSeparatedOpen_comp_larger K hn k

end QtSelection.Geometry.MonomialChart.Atlas
