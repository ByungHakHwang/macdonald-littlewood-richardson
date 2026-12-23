import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedBlockFamilies
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedBlockFieldData

/-!
# The block splitting of the separated ordered flag
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u


variable (K : Type u) [Field K] [IsAlgClosed K] [Algebra ℚ K] {n : ℕ} (hn : 0 < n) (k : ℕ)

local notation "r₁" => Nat.succ_pos k
local notation "r₂" => Nat.succ_pos (k + 1)
local notation "h₁" => Nat.add_pos_left hn (k + 1)
local notation "h₂" => Nat.add_pos_left hn (k + 2)
local notation "YO" => orderedNestedBlocksSeparatedOpen K hn k
local notation "Y" => (YO : Scheme)
local notation "e₁" => isospectralDisjointBlockIso K hn r₁ h₁
local notation "e₂" => isospectralDisjointBlockIso K hn r₂ h₂
local notation "D₁" => isospectralPairDisjointOpen K hn r₁
local notation "D₂" => isospectralPairDisjointOpen K hn r₂
local notation "a₁" => orderedNestedBlocksSeparatedToSmallerOpen K hn k
local notation "a₂" => orderedNestedBlocksSeparatedToLargerOpen K hn k
local notation "App₁" => isospectralPairAppendedPoints K hn r₁
local notation "App₂" => isospectralPairAppendedPoints K hn r₂
local notation "pr₁" => orderedNestedFirstToSmall K (n + k)
local notation "pr₂" => orderedNestedFirstToLarge K (n + k)
local notation "R₁" => isospectralPairToOrderedPoints K hn r₁
local notation "R₂" => isospectralPairToOrderedPoints K hn r₂
local notation "pre" => orderedFirstBlockMap K (n + (k + 1)) 1

/-- The two ordered blocks of the smaller ideal in a separated flag. -/
def orderedNestedSplitSmallerPair : Y ⟶ (D₁ : Scheme) := a₁ ≫ (e₁).inv

/-- The two ordered blocks of the larger ideal in a separated flag. -/
def orderedNestedSplitLargerPair : Y ⟶ (D₂ : Scheme) := a₂ ≫ (e₂).inv

local notation "s₁" => orderedNestedSplitSmallerPair K hn k
local notation "s₂" => orderedNestedSplitLargerPair K hn k
local notation "l₁" => orderedBlockFirstInput K hn r₁ s₁
local notation "l₂" => orderedBlockFirstInput K hn r₂ s₂
local notation "q₁" => orderedBlockSecondInput K hn r₁ s₁
local notation "q₂" => orderedBlockSecondInput K hn r₂ s₂

private theorem orderedNestedSplitSmaller_ordered :
    s₁ ≫ (D₁).ι ≫ App₁ = (YO).ι ≫ pr₁ ≫ isospectralToOrderedPoints K h₁ := by
  unfold orderedNestedSplitSmallerPair
  rw [Category.assoc a₁, ← isospectralDisjointBlockIso_hom_toOrderedPoints K hn r₁ h₁,
    Iso.inv_hom_id_assoc, orderedNestedBlocksSeparatedToSmallerOpen_comp_ι_assoc]
  rfl

private theorem orderedNestedSplitLarger_ordered :
    s₂ ≫ (D₂).ι ≫ App₂ = (YO).ι ≫ pr₂ ≫ isospectralToOrderedPoints K h₂ := by
  unfold orderedNestedSplitLargerPair
  rw [Category.assoc a₂, ← isospectralDisjointBlockIso_hom_toOrderedPoints K hn r₂ h₂,
    Iso.inv_hom_id_assoc, orderedNestedBlocksSeparatedToLargerOpen_comp_ι_assoc]

private theorem orderedNestedSplit_pairPrefix :
    s₁ ≫ (D₁).ι ≫ R₁ = s₂ ≫ (D₂).ι ≫ R₂ ≫ orderedPairPrefix K n (k + 1) := by
  apply (cancel_mono (orderedAppendMap K n (k + 1))).mp
  calc
    _ = s₁ ≫ (D₁).ι ≫ App₁ := by simp only [Category.assoc, isospectralPairAppendedPoints]
    _ = (YO).ι ≫ pr₁ ≫ isospectralToOrderedPoints K h₁ :=
      orderedNestedSplitSmaller_ordered K hn k
    _ = ((YO).ι ≫ pr₂ ≫ isospectralToOrderedPoints K h₂) ≫ pre :=
      (congrArg ((YO).ι ≫ ·) (orderedNestedFirstToLarge_prefix K (n + k)).symm).trans
        (by simp only [Category.assoc]; rfl)
    _ = (s₂ ≫ (D₂).ι ≫ App₂) ≫ pre :=
      congrArg (· ≫ pre) (orderedNestedSplitLarger_ordered K hn k).symm
    _ = _ := by
      simp only [Category.assoc, isospectralPairAppendedPoints, orderedAppendMap_comp_prefix]

private theorem orderedNestedSplit_leftOrdered :
    l₁ ≫ isospectralToOrderedPoints K hn = l₂ ≫ isospectralToOrderedPoints K hn := by
  have h := congrArg (· ≫ pullback.fst (orderedPointToBase K n) (orderedPointToBase K (k + 1)))
    (orderedNestedSplit_pairPrefix K hn k)
  simpa only [Category.assoc, orderedPairPrefix_fst, isospectralPairToOrderedPoints_fst,
    orderedBlockFirstInput] using h

private theorem orderedNestedSplit_rightPrefix :
    q₁ ≫ isospectralToOrderedPoints K r₁ =
      q₂ ≫ isospectralToOrderedPoints K r₂ ≫ orderedFirstBlockMap K (k + 1) 1 := by
  have h := congrArg (· ≫ pullback.snd (orderedPointToBase K n) (orderedPointToBase K (k + 1)))
    (orderedNestedSplit_pairPrefix K hn k)
  simpa only [Category.assoc, orderedPairPrefix_snd, isospectralPairToOrderedPoints_snd,
    isospectralPairToOrderedPoints_snd_assoc, orderedBlockSecondInput] using h

private theorem orderedNestedSplit_rightBase :
    q₁ ≫ isospectralToBase K r₁ = q₂ ≫ isospectralToBase K r₂ := by
  calc
    _ = (q₁ ≫ isospectralToOrderedPoints K r₁) ≫ orderedPointToBase K (k + 1) :=
      ((Category.assoc _ _ _).trans (congrArg (q₁ ≫ ·)
        (isospectralToOrderedPoints_comp_toBase K r₁))).symm
    _ = (q₂ ≫ isospectralToOrderedPoints K r₂ ≫ orderedFirstBlockMap K (k + 1) 1) ≫
          orderedPointToBase K (k + 1) :=
      congrArg (· ≫ orderedPointToBase K (k + 1)) (orderedNestedSplit_rightPrefix K hn k)
    _ = _ := by
      simpa only [Category.assoc, orderedFirstBlockMap_comp_toBase] using
        congrArg (q₂ ≫ ·) (isospectralToOrderedPoints_comp_toBase K r₂)

private theorem orderedNestedSplit_leftBase :
    l₁ ≫ isospectralToBase K hn = l₂ ≫ isospectralToBase K hn := by
  calc
    _ = (l₁ ≫ isospectralToOrderedPoints K hn) ≫ orderedPointToBase K n :=
      ((Category.assoc _ _ _).trans (congrArg (l₁ ≫ ·)
        (isospectralToOrderedPoints_comp_toBase K hn))).symm
    _ = (l₂ ≫ isospectralToOrderedPoints K hn) ≫ orderedPointToBase K n :=
      congrArg (· ≫ orderedPointToBase K n) (orderedNestedSplit_leftOrdered K hn k)
    _ = _ := (Category.assoc _ _ _).trans (congrArg (l₂ ≫ ·)
      (isospectralToOrderedPoints_comp_toBase K hn))

omit [IsAlgClosed K] in
private theorem comp_disjointUnion {T W : Scheme.{u}} [IsReduced T] [IsReduced W]
    {m : ℕ} (hm : 0 < m) (f : T ⟶ (isospectralPairDisjointOpen K hn hm : Scheme)) (v : W ⟶ T)
    (h : 0 < n + m) :
    v ≫ isospectralPairUnion K hn hm f h = isospectralPairUnion K hn hm (v ≫ f) h := by
  apply isospectral_hom_ext K h <;>
    simp only [Category.assoc, isospectralPairUnion_toHilbert, isospectralPairUnion_toOrderedPoints]

private theorem orderedNestedSplit_unionSmaller :
    isospectralPairUnion K hn r₁ s₁ h₁ = (YO).ι ≫ pr₁ := by
  calc
    _ = s₁ ≫ (e₁).hom ≫ (isospectralBlocksSeparatedOpen K h₁).ι := by
      rw [← isospectralPairUnionToSeparatedOpen_comp_ι K hn r₁ s₁ h₁, ← Category.assoc]
      exact congrArg (· ≫ (isospectralBlocksSeparatedOpen K h₁).ι)
        (by change _ = s₁ ≫ isospectralPairDisjointUnionToSeparatedOpen K hn r₁ h₁
            simpa only [Category.comp_id, isospectralPairDisjointUnionToSeparatedOpen] using
          (comp_isospectralPairUnionToSeparatedOpen K hn r₁ (𝟙 _) s₁ h₁).symm)
    _ = _ := by
      rw [orderedNestedSplitSmallerPair, Category.assoc, Iso.inv_hom_id_assoc,
        orderedNestedBlocksSeparatedToSmallerOpen_comp_ι]

private theorem orderedNestedSplit_unionLarger :
    isospectralPairUnion K hn r₂ s₂ h₂ = (YO).ι ≫ pr₂ := by
  calc
    _ = s₂ ≫ (e₂).hom ≫ (isospectralBlocksSeparatedOpen K h₂).ι := by
      rw [← isospectralPairUnionToSeparatedOpen_comp_ι K hn r₂ s₂ h₂, ← Category.assoc]
      exact congrArg (· ≫ (isospectralBlocksSeparatedOpen K h₂).ι)
        (by change _ = s₂ ≫ isospectralPairDisjointUnionToSeparatedOpen K hn r₂ h₂
            simpa only [Category.comp_id, isospectralPairDisjointUnionToSeparatedOpen] using
          (comp_isospectralPairUnionToSeparatedOpen K hn r₂ (𝟙 _) s₂ h₂).symm)
    _ = _ := by
      rw [orderedNestedSplitLargerPair, Category.assoc, Iso.inv_hom_id_assoc,
        orderedNestedBlocksSeparatedToLargerOpen_comp_ι]

private theorem orderedNestedSplit_fieldContainment
    {L : Type u} [Field L] [IsAlgClosed L] (z : Spec (CommRingCat.of L) ⟶ Y) :
    z ≫ l₁ = z ≫ l₂ ∧
    (familyOfAffineHilbertPoint K (k + 2) ((z ≫ q₂) ≫ isospectralToHilbert K r₂)).ideal ≤
      (familyOfAffineHilbertPoint K (k + 1) ((z ≫ q₁) ≫ isospectralToHilbert K r₁)).ideal := by
  let x₁ := z ≫ s₁
  let x₂ := z ≫ s₂
  let _ : Algebra K L := affinePointAlgebra (x₁ ≫ isospectralPairDisjointOpenToBase K hn r₁)
  have hB₁ : x₁ ≫ isospectralPairDisjointOpenToBase K hn r₁ = Spec.algebraMap K L :=
    (affinePointAlgebra_map (x₁ ≫ isospectralPairDisjointOpenToBase K hn r₁)).symm
  have hB₂ : x₂ ≫ isospectralPairDisjointOpenToBase K hn r₂ = Spec.algebraMap K L := by
    have h := congrArg (z ≫ ·) (orderedNestedSplit_leftBase K hn k)
    exact (by simpa only [x₁, x₂, orderedBlockFirstInput, isospectralPairDisjointOpenToBase,
      isospectralPairToBase, Category.assoc] using h.symm :
        x₂ ≫ isospectralPairDisjointOpenToBase K hn r₂ = x₁ ≫ isospectralPairDisjointOpenToBase K hn r₁).trans hB₁
  obtain ⟨A, B, hAB, hA, hB, hF⟩ := exists_disjointInputFamilies K hn r₁ x₁ hB₁ h₁
  obtain ⟨A', C, hAC, hA', hC, hG⟩ := exists_disjointInputFamilies K hn r₂ x₂ hB₂ h₂
  have hLeft₁ : orderedBlockFirstInput K hn r₁ x₁ = z ≫ l₁ := by
    simp only [orderedBlockFirstInput, x₁, Category.assoc]
  have hLeft₂ : orderedBlockFirstInput K hn r₂ x₂ = z ≫ l₂ := by
    simp only [orderedBlockFirstInput, x₂, Category.assoc]
  have hRight₁ : orderedBlockSecondInput K hn r₁ x₁ = z ≫ q₁ := by
    simp only [orderedBlockSecondInput, x₁, Category.assoc]
  have hRight₂ : orderedBlockSecondInput K hn r₂ x₂ = z ≫ q₂ := by
    simp only [orderedBlockSecondInput, x₂, Category.assoc]
  have toLabels {d : ℕ} (hd : 0 < d) (v : Spec (CommRingCat.of L) ⟶ isospectralHilbertScheme K hd)
      (hv : v ≫ isospectralToBase K hd = Spec.algebraMap K L) :
      ∃ p : OrderedLabel.{u} d → L × L, v ≫ isospectralToOrderedPoints K hd = orderedPointOf K p :=
    exists_orderedPointOf_eq_of_over_base K _
      ((Category.assoc _ _ _).trans ((congrArg (v ≫ ·) (isospectralToOrderedPoints_comp_toBase K hd)).trans hv))
  have hLeftBase : orderedBlockFirstInput K hn r₁ x₁ ≫ isospectralToBase K hn = Spec.algebraMap K L := by
    simpa only [Category.assoc, orderedBlockFirstInput, isospectralPairDisjointOpenToBase,
      isospectralPairToBase] using hB₁
  have rightBase {d : ℕ} (hd : 0 < d) (v : Spec (CommRingCat.of L) ⟶ (isospectralPairDisjointOpen K hn hd : Scheme))
      (hv : v ≫ isospectralPairDisjointOpenToBase K hn hd = Spec.algebraMap K L) :
      orderedBlockSecondInput K hn hd v ≫ isospectralToBase K hd = Spec.algebraMap K L := by
    calc
      _ = (v ≫ (isospectralPairDisjointOpen K hn hd).ι) ≫
          pullback.snd (isospectralToBase K hn) (isospectralToBase K hd) ≫ isospectralToBase K hd :=
        (Category.assoc _ _ _).trans (Category.assoc _ _ _).symm
      _ = (v ≫ (isospectralPairDisjointOpen K hn hd).ι) ≫
          pullback.fst (isospectralToBase K hn) (isospectralToBase K hd) ≫ isospectralToBase K hn :=
        congrArg ((v ≫ (isospectralPairDisjointOpen K hn hd).ι) ≫ ·)
          (pullback.condition (f := isospectralToBase K hn) (g := isospectralToBase K hd)).symm
      _ = _ := (Category.assoc _ _ _).trans hv
  obtain ⟨p, hp⟩ := toLabels hn _ hLeftBase
  obtain ⟨b, hb⟩ := toLabels r₁ _ (rightBase r₁ x₁ hB₁)
  obtain ⟨c, hc⟩ := toLabels r₂ _ (rightBase r₂ x₂ hB₂)
  have hSameLabels :
      orderedBlockFirstInput K hn r₁ x₁ ≫ isospectralToOrderedPoints K hn =
        orderedBlockFirstInput K hn r₂ x₂ ≫ isospectralToOrderedPoints K hn := by
    rw [hLeft₁, hLeft₂]
    simpa only [Category.assoc] using congrArg (z ≫ ·) (orderedNestedSplit_leftOrdered K hn k)
  have hp' := hSameLabels.symm.trans hp
  have hCrossA : IsCoprime A.ideal C.ideal := by
    apply (isCoprime_iff_crossSeparated_of_isospectralPoints hn r₂ A C p c _ _ hA hC hp hc).mpr
    exact (isCoprime_iff_crossSeparated_of_isospectralPoints hn r₂ A' C p c _ _ hA' hC hp' hc).mp hAC
  have hCrossB : IsCoprime B.ideal A'.ideal := by
    apply IsCoprime.symm
    apply (isCoprime_iff_crossSeparated_of_isospectralPoints hn r₁ A' B p b _ _ hA' hB hp' hb).mpr
    exact (isCoprime_iff_crossSeparated_of_isospectralPoints hn r₁ A B p b _ _ hA hB hp hb).mp hAB
  have hNested := orderedNestedFirst_geometric_containment K (n + k) (z ≫ (YO).ι)
  have hFullF :
      ((z ≫ (YO).ι) ≫ pr₁) ≫ isospectralToHilbert K h₁ =
       familyToFerrers (S := K) h₁ (A.disjointUnion B hAB) := by
    have hComp := (Category.assoc z (YO).ι pr₁).trans
      ((congrArg (z ≫ ·) (orderedNestedSplit_unionSmaller K hn k).symm).trans
        (comp_disjointUnion K hn r₁ s₁ z h₁))
    exact (congrArg (· ≫ isospectralToHilbert K h₁) hComp).trans hF
  have hFullG :
      ((z ≫ (YO).ι) ≫ pr₂) ≫ isospectralToHilbert K h₂ =
       familyToFerrers (S := K) h₂ (A'.disjointUnion C hAC) := by
    have hComp := (Category.assoc z (YO).ι pr₂).trans
      ((congrArg (z ≫ ·) (orderedNestedSplit_unionLarger K hn k).symm).trans
        (comp_disjointUnion K hn r₂ s₂ z h₂))
    exact (congrArg (· ≫ isospectralToHilbert K h₂) hComp).trans hG
  have hSmall := familyOfAffineHilbertPoint_eq_of_ferrers K (n + k) _ _ hFullF.symm
  have hLarge := familyOfAffineHilbertPoint_eq_of_ferrers K (n + k + 1) _ _ hFullG.symm
  have hInt : A'.ideal ⊓ C.ideal ≤ A.ideal ⊓ B.ideal := by
    rw [← AffineFamily.disjointUnion_ideal A B hAB, ← AffineFamily.disjointUnion_ideal A' C hAC,
      ← hSmall, ← hLarge]
    exact hNested
  obtain ⟨hSame, hI⟩ := nested_ideals_block_containment A B A' C hCrossA hCrossB hInt
  constructor
  · rw [← hLeft₁, ← hLeft₂]
    apply isospectral_hom_ext K hn
    · rw [hA, hA', hSame]
    · exact hSameLabels
  · rw [← hRight₁, ← hRight₂, familyOfAffineHilbertPoint_eq_of_ferrers K k _ _ hB.symm,
      familyOfAffineHilbertPoint_eq_of_ferrers K (k + 1) _ _ hC.symm]
    exact hI

@[reassoc]
theorem orderedNestedSplit_left_eq : l₁ = l₂ := by
  apply hom_ext_of_geometricResiduePoint (isospectralToBase K hn) (orderedNestedSplit_leftBase K hn k)
  intro x
  exact (orderedNestedSplit_fieldContainment K hn k (geometricResiduePoint Y x)).1

/-- The distinguished block stays an ordered nested flag under the splitting. -/
def orderedNestedSplitRight : Y ⟶ orderedNestedFirstScheme K k :=
  orderedNestedFirstGeometricLift K k q₁ q₂
    (orderedNestedSplit_rightBase K hn k) (orderedNestedSplit_rightPrefix K hn k)
    (fun x ↦ (orderedNestedSplit_fieldContainment K hn k (geometricResiduePoint Y x)).2)

@[reassoc (attr := simp)]
theorem orderedNestedSplitRight_toSmall :
    orderedNestedSplitRight K hn k ≫ orderedNestedFirstToSmall K k = q₁ :=
  orderedNestedFirstGeometricLift_toSmall K k _ _ _ _ _

@[reassoc (attr := simp)]
theorem orderedNestedSplitRight_toLarge :
    orderedNestedSplitRight K hn k ≫ orderedNestedFirstToLarge K k = q₂ :=
  orderedNestedFirstGeometricLift_toLarge K k _ _ _ _ _

end QtSelection.Geometry.MonomialChart.Atlas
