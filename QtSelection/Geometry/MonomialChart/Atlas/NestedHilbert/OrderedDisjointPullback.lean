import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedDisjointFactorization
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedDisjointLengthOne

/-!
# The larger ordered nested projection on the separated opens
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]
variable {n : ℕ} (hn : 0 < n) (k : ℕ)

local notation "h" => Nat.succ_pos (k + 1)
local notation "hN" => Nat.add_pos_left hn (k + 2)
local notation "bL" => isospectralToBase K hn
local notation "bR" => isospectralToBase K h
local notation "g" => orderedNestedFirstToLarge K k
local notation "G" => orderedNestedFirstToLarge K (n + k)
local notation "d" => orderedNestedBlockProductToLargerPair K hn k
local notation "U" => orderedNestedBlockProductOpen K hn k
local notation "D" => isospectralPairDisjointOpen K hn h
local notation "V" => isospectralBlocksSeparatedOpen K hN
local notation "Y" => orderedNestedBlocksSeparatedOpen K hn k
local notation "e" => orderedNestedDisjointBlockIso K hn k
local notation "f" => isospectralDisjointBlockIso K hn h hN
local notation "r" => pullback.snd bL (g ≫ bR)
local notation "q" => pullback.snd bL bR

omit [IsAlgClosed K] in
private theorem orderedNestedBlockProduct_isPullback :
    IsPullback r d g q := by
  apply (IsPullback.paste_vert_iff (IsPullback.of_hasPullback bL bR).flip
    (orderedNestedBlockProductToLargerPair_snd K hn k).symm).mp
  rw [orderedNestedBlockProductToLargerPair_fst]
  exact (IsPullback.of_hasPullback bL (g ≫ bR)).flip

omit [IsAlgClosed K] in
private theorem orderedNestedBlockProductOpen_isPullback :
    IsPullback (orderedNestedBlockProductOpenToLargerPair K hn k) (U).ι (D).ι d := by
  apply IsOpenImmersion.isPullback
  · exact (orderedNestedBlockProductOpenToLargerPair_comp_ι K hn k).symm
  · rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι,
      isospectralPairDisjointOpen_eq_orderedPreimage, ← Scheme.Hom.comp_preimage]

/-- The larger separated family determines the right-hand member of the product. -/
def isospectralBlocksSeparatedToRight : (V : Scheme) ⟶ isospectralHilbertScheme K h :=
  (f).inv ≫ (D).ι ≫ q

instance isospectralBlocksSeparatedToRight_flat :
    Flat (isospectralBlocksSeparatedToRight K hn k) := by
  unfold isospectralBlocksSeparatedToRight
  have : Flat bL := inferInstance
  infer_instance

/-- The separated flag determines the nested flag in the distinguished block. -/
def orderedNestedBlocksSeparatedToRight : (Y : Scheme) ⟶ orderedNestedFirstScheme K k :=
  (e).inv ≫ (U).ι ≫ r

/-- The proper projection on separated flags is the base change of the
proper projection from the distinguished block. -/
theorem orderedNestedBlocksSeparated_isPullback :
    IsPullback (orderedNestedBlocksSeparatedToLargerOpen K hn k)
      (orderedNestedBlocksSeparatedToRight K hn k)
      (isospectralBlocksSeparatedToRight K hn k) g := by
  have H := (orderedNestedBlockProductOpen_isPullback K hn k).paste_vert
    (orderedNestedBlockProduct_isPullback K hn k).flip
  refine H.of_iso e f (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (orderedNestedDisjointBlockIso_hom_comp_toLarger K hn k).symm
  · simp [orderedNestedBlocksSeparatedToRight]
  · simp [isospectralBlocksSeparatedToRight]
  · simp

omit [IsAlgClosed K] in
/-- The separated source is the inverse image of the separated target. -/
theorem orderedNestedBlocksSeparatedOpen_eq_preimage :
    Y = G ⁻¹ᵁ V := by
  rw [← Scheme.Hom.comp_preimage]

omit [IsAlgClosed K] in
/-- The separated proper projection is the restriction to the larger
separated open. -/
theorem orderedNestedBlocksSeparatedToLargerOpen_eq_restrict :
    orderedNestedBlocksSeparatedToLargerOpen K hn k =
      (orderedNestedFirstScheme K (n + k)).homOfLE
        (orderedNestedBlocksSeparatedOpen_eq_preimage K hn k).le ≫ (G ∣_ V) := by
  apply (cancel_mono (V).ι).mp
  rw [orderedNestedBlocksSeparatedToLargerOpen_comp_ι, Category.assoc, morphismRestrict_ι,
    Scheme.homOfLE_ι_assoc]

/-- Restricting to the larger separated open yields the same base-change square. -/
theorem orderedNestedBlocksSeparated_restrict_isPullback :
    ∃ s : (G ⁻¹ᵁ V : Scheme) ⟶ orderedNestedFirstScheme K k,
      IsPullback (G ∣_ V) s (isospectralBlocksSeparatedToRight K hn k) g := by
  let i := (orderedNestedFirstScheme K (n + k)).isoOfEq
    (orderedNestedBlocksSeparatedOpen_eq_preimage K hn k)
  refine ⟨i.inv ≫ orderedNestedBlocksSeparatedToRight K hn k,
    (orderedNestedBlocksSeparated_isPullback K hn k).of_iso i (Iso.refl _) (Iso.refl _)
      (Iso.refl _) ?_ ?_ ?_ ?_⟩
  · rw [Iso.refl_hom, Category.comp_id, Scheme.isoOfEq_hom,
      orderedNestedBlocksSeparatedToLargerOpen_eq_restrict]
  · simp
  · simp
  · simp

/-- If the distinguished block consists only of the last label, the
restricted proper projection is an isomorphism. -/
theorem orderedNestedLengthOneSeparated_restrict_isIso (j : ℕ) :
    IsIso (orderedNestedFirstToLarge K j ∣_
      isospectralBlocksSeparatedOpen (n := j + 1) (m := 1) K (Nat.succ_pos (j + 1))) := by
  let W := isospectralBlocksSeparatedOpen (n := j + 1) (m := 1) K (Nat.succ_pos (j + 1))
  have hEq :
      (orderedNestedFirstToLarge K j ∣_ W) = (orderedNestedDisjointLengthOneToLargeIso K j).hom := by
    apply (cancel_mono W.ι).mp
    rw [morphismRestrict_ι, orderedNestedDisjointLengthOneToLargeIso_comp_ι]
  rw [hEq]
  infer_instance

end QtSelection.Geometry.MonomialChart.Atlas
