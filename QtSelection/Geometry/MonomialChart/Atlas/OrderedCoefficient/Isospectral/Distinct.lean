import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.DistinctField
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.DistinctOpen
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.Factorization
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.LengthOneOrdered
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.LengthZero

/-!
# The isospectral Hilbert scheme over distinct ordered points
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (K : Type u) [Field K] [Algebra ℚ K]

/-- The open of the isospectral Hilbert scheme lying over distinct labels. -/
abbrev isospectralDistinctOpen {n : ℕ} (hn : 0 < n) : (isospectralHilbertScheme K hn).Opens :=
  isospectralToOrderedPoints K hn ⁻¹ᵁ orderedDistinctOpen K n

/-- The ordered point projection on the distinct locus. -/
abbrev isospectralDistinctToOrdered {n : ℕ} (hn : 0 < n) :
    (isospectralDistinctOpen K hn : Scheme) ⟶ (orderedDistinctOpen K n : Scheme) :=
  (isospectralToOrderedPoints K hn).resLE _ _ le_rfl

@[reassoc (attr := simp)]
theorem isospectralDistinctToOrdered_comp_ι {n : ℕ} (hn : 0 < n) :
    isospectralDistinctToOrdered K hn ≫ (orderedDistinctOpen K n).ι =
      (isospectralDistinctOpen K hn).ι ≫ isospectralToOrderedPoints K hn :=
  Scheme.Hom.resLE_comp_ι _ _

section Step

variable {m : ℕ} (hm : 0 < m)

private abbrev firstInput : isospectralPair K Nat.one_pos hm ⟶ isospectralHilbertScheme K Nat.one_pos :=
  pullback.fst _ _

private abbrev secondInput : isospectralPair K Nat.one_pos hm ⟶ isospectralHilbertScheme K hm :=
  pullback.snd _ _

private abbrev firstOrdered := orderedFirstBlockMap K 1 m
private abbrev secondOrdered := orderedSecondBlockMap K 1 m
private abbrev pairAppended := isospectralPairAppendedPoints K Nat.one_pos hm

private theorem pairAppended_comp_first :
    pairAppended K hm ≫ firstOrdered K (m := m) =
      firstInput K hm ≫ isospectralToOrderedPoints K Nat.one_pos := by
  simp only [pairAppended, isospectralPairAppendedPoints, firstOrdered, Category.assoc,
    orderedAppendMap_comp_orderedFirstBlockMap, isospectralPairToOrderedPoints_fst, firstInput]

private theorem pairAppended_comp_second :
    pairAppended K hm ≫ secondOrdered K (m := m) =
      secondInput K hm ≫ isospectralToOrderedPoints K hm := by
  simp only [pairAppended, isospectralPairAppendedPoints, secondOrdered, Category.assoc,
    orderedAppendMap_comp_orderedSecondBlockMap, isospectralPairToOrderedPoints_snd, secondInput]

private theorem pairDistinctToOrdered_isIso [IsIso (isospectralDistinctToOrdered K hm)] :
    IsIso ((pairAppended K hm).resLE (orderedDistinctOpen K (1 + m)) _ le_rfl) := by
  let f₁ := isospectralToOrderedPoints K Nat.one_pos
  let f₂ := isospectralDistinctToOrdered K hm
  let V := orderedDistinctOpen K (1 + m)
  let U := pairAppended K hm ⁻¹ᵁ V
  let π : (U : Scheme) ⟶ (V : Scheme) := (pairAppended K hm).resLE V U le_rfl
  change IsIso π
  have hπ : π ≫ V.ι = U.ι ≫ pairAppended K hm := Scheme.Hom.resLE_comp_ι _ _
  let q₂ := (secondOrdered K (m := m)).resLE (orderedDistinctOpen K m) V
    (orderedDistinctOpen_le_preimage_orderedSecondBlockMap K 1 m)
  have hq₂ : q₂ ≫ (orderedDistinctOpen K m).ι = V.ι ≫ secondOrdered K (m := m) :=
    Scheme.Hom.resLE_comp_ι _ _
  let s₁ := V.ι ≫ firstOrdered K (m := m) ≫ inv f₁
  let s₂ := q₂ ≫ inv f₂ ≫ (isospectralDistinctOpen K hm).ι
  have h₁ : s₁ ≫ isospectralToOrderedPoints K Nat.one_pos = V.ι ≫ firstOrdered K (m := m) := by
    change (V.ι ≫ firstOrdered K (m := m) ≫ inv f₁) ≫ f₁ = _
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hf₂ : f₂ ≫ (orderedDistinctOpen K m).ι =
      (isospectralDistinctOpen K hm).ι ≫ isospectralToOrderedPoints K hm :=
    isospectralDistinctToOrdered_comp_ι K hm
  have h₂ : s₂ ≫ isospectralToOrderedPoints K hm = V.ι ≫ secondOrdered K (m := m) := by
    simp only [s₂, Category.assoc, ← hf₂, IsIso.inv_hom_id_assoc, hq₂]
  have hsBase : s₁ ≫ isospectralToBase K Nat.one_pos = s₂ ≫ isospectralToBase K hm := by
    calc
      _ = s₁ ≫ (isospectralToOrderedPoints K Nat.one_pos ≫ orderedPointToBase K 1) :=
        congrArg (s₁ ≫ ·) (isospectralToOrderedPoints_comp_toBase K Nat.one_pos).symm
      _ = V.ι ≫ orderedPointToBase K (1 + m) := by
        simpa only [Category.assoc, firstOrdered, orderedFirstBlockMap_comp_toBase] using
          congrArg (· ≫ orderedPointToBase K 1) h₁
      _ = s₂ ≫ (isospectralToOrderedPoints K hm ≫ orderedPointToBase K m) := by
        simpa only [Category.assoc, secondOrdered, orderedSecondBlockMap_comp_toBase] using
          congrArg (· ≫ orderedPointToBase K m) h₂.symm
      _ = _ := congrArg (s₂ ≫ ·) (isospectralToOrderedPoints_comp_toBase K hm)
  let s : (V : Scheme) ⟶ isospectralPair K Nat.one_pos hm := pullback.lift s₁ s₂ hsBase
  have hsPair : s ≫ isospectralPairToOrderedPoints K Nat.one_pos hm = V.ι ≫ orderedBlockSplitMap K 1 m := by
    apply pullback.hom_ext
    · simp only [Category.assoc, isospectralPairToOrderedPoints_fst, orderedBlockSplitMap_fst,
        s, pullback.lift_fst_assoc, h₁, firstOrdered]
    · simp only [Category.assoc, isospectralPairToOrderedPoints_snd, orderedBlockSplitMap_snd,
        s, pullback.lift_snd_assoc, h₂, secondOrdered]
  have hs : s ≫ pairAppended K hm = V.ι := by
    rw [pairAppended, isospectralPairAppendedPoints, ← Category.assoc, hsPair,
      Category.assoc, orderedBlockSplitMap_comp_orderedAppendMap, Category.comp_id]
  let sV := IsOpenImmersion.lift U.ι s (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change (s ≫ pairAppended K hm) x ∈ V
    rw [hs]
    exact x.property)
  have hsV : sV ≫ U.ι = s := IsOpenImmersion.lift_fac _ _ _
  have hSection : sV ≫ π = 𝟙 _ := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc, hπ, ← Category.assoc, hsV, hs, Category.id_comp]
  refine ⟨sV, ?_, hSection⟩
  apply (cancel_mono U.ι).mp
  rw [Category.assoc, hsV, Category.id_comp]
  apply pullback.hom_ext
  · apply (cancel_mono f₁).mp
    calc
      _ = π ≫ (s ≫ firstInput K hm) ≫ f₁ := by simp only [Category.assoc]
      _ = π ≫ s₁ ≫ f₁ := congrArg (fun t ↦ π ≫ t ≫ f₁) (pullback.lift_fst _ _ _)
      _ = π ≫ V.ι ≫ firstOrdered K (m := m) := congrArg (π ≫ ·) h₁
      _ = U.ι ≫ firstInput K hm ≫ f₁ := by
        rw [← Category.assoc π V.ι, hπ, Category.assoc, pairAppended_comp_first K hm]
      _ = _ := (Category.assoc ..).symm
  · have hLe : U ≤ (secondInput K hm) ⁻¹ᵁ isospectralDistinctOpen K hm := by
      rw [isospectralDistinctOpen, ← Scheme.Hom.comp_preimage, ← pairAppended_comp_second K hm,
        Scheme.Hom.comp_preimage]
      exact (pairAppended K hm).preimage_mono
        (orderedDistinctOpen_le_preimage_orderedSecondBlockMap K 1 m)
    let tail := (secondInput K hm).resLE (isospectralDistinctOpen K hm) U hLe
    have hTail : tail ≫ (isospectralDistinctOpen K hm).ι = U.ι ≫ secondInput K hm :=
      Scheme.Hom.resLE_comp_ι _ _
    have hEq : π ≫ q₂ ≫ inv f₂ = tail := by
      apply (cancel_mono (f₂ ≫ (orderedDistinctOpen K m).ι)).mp
      calc
        _ = π ≫ q₂ ≫ (orderedDistinctOpen K m).ι := by
          simp only [Category.assoc, IsIso.inv_hom_id_assoc]
        _ = π ≫ V.ι ≫ secondOrdered K (m := m) := congrArg (π ≫ ·) hq₂
        _ = U.ι ≫ secondInput K hm ≫ isospectralToOrderedPoints K hm := by
          rw [← Category.assoc π V.ι, hπ, Category.assoc, pairAppended_comp_second K hm]
        _ = _ := by rw [hf₂, ← Category.assoc tail, hTail, Category.assoc]
    calc
      _ = π ≫ s₂ := by simp only [Category.assoc, s, pullback.lift_snd]
      _ = tail ≫ (isospectralDistinctOpen K hm).ι := by
        simpa only [Category.assoc] using congrArg (· ≫ (isospectralDistinctOpen K hm).ι) hEq
      _ = _ := hTail

private theorem isOpenImmersion_liftToReduction {X Y : Scheme.{u}} [IsReduced X]
    (f : X ⟶ Y) [IsOpenImmersion f] : IsOpenImmersion (liftToSchemeReduction f) := by
  let j := schemeReductionι X
  let k := liftToSchemeReduction (𝟙 X)
  have hk : k ≫ j = 𝟙 X := liftToSchemeReduction_comp _
  let : IsIso j := ⟨k, (cancel_mono j).mp (by rw [Category.assoc, hk, Category.comp_id,
    Category.id_comp]), hk⟩
  let : IsOpenImmersion (schemeReductionMap f) := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) (schemeReduction_isPullback_of_isOpenImmersion f).flip inferInstance
  have he : inv j ≫ schemeReductionMap f = liftToSchemeReduction f := by
    apply liftToSchemeReduction_unique
    rw [Category.assoc, schemeReductionMap_comp, ← Category.assoc]
    change inv j ≫ j ≫ _ = _
    simp
  rw [← he]
  infer_instance

private theorem isospectralDistinctToOrdered_isIso_step [IsIso (isospectralDistinctToOrdered K hm)]
    (h : 0 < 1 + m) : IsIso (isospectralDistinctToOrdered K h) := by
  let V := orderedDistinctOpen K (1 + m)
  let p := pairAppended K hm
  let g := isospectralToOrderedPoints K h
  let U := p ⁻¹ᵁ V
  let W := isospectralPairDisjointOpen K Nat.one_pos hm
  let O := isospectralBlocksSeparatedOpen K h
  let hV := orderedDistinctOpen_le_orderedBlocksSeparatedOpen K 1 m
  let j : (U : Scheme) ⟶ (W : Scheme) :=
    (isospectralPair K Nat.one_pos hm).homOfLE (preimage_le_isospectralPairDisjointOpen K _ _ V hV)
  let q : (U : Scheme) ⟶ (V : Scheme) := p.resLE V U le_rfl
  let : IsIso q := pairDistinctToOrdered_isIso K hm
  let : IsReduced (U : Scheme) := isReduced_of_isOpenImmersion q
  let : IsOpenImmersion j := by dsimp only [j]; infer_instance
  let : IsOpenImmersion (liftToSchemeReduction j) := isOpenImmersion_liftToReduction j
  let e := reducedIsospectralDisjointBlockIso K Nat.one_pos hm h
  have he : e.hom ≫ O.ι ≫ g = schemeReductionι (W : Scheme) ≫ W.ι ≫ p := by
    change isospectralPairUnionToSeparatedOpen K Nat.one_pos hm (schemeReductionι (W : Scheme)) h ≫
        O.ι ≫ g = _
    rw [isospectralPairUnionToSeparatedOpen_comp_ι_assoc, isospectralPairUnion_toOrderedPoints]
    rfl
  let a := liftToSchemeReduction j ≫ e.hom ≫ O.ι
  have ha : a ≫ g = U.ι ≫ p := by
    simp only [a, Category.assoc, he, liftToSchemeReduction_comp_assoc, j, Scheme.homOfLE_ι_assoc]
  let T := isospectralDistinctOpen K h
  have hRange : Set.range a = Set.range T.ι := by
    rw [Scheme.Opens.range_ι]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      change (a ≫ g) z ∈ V
      rw [ha]
      exact z.property
    · intro hx
      let x' : (O : Scheme) := ⟨x, hV hx⟩
      let y := e.inv x'
      let w := schemeReductionι (W : Scheme) y
      have hy : (e.hom ≫ O.ι) y = x := by
        change (e.inv ≫ e.hom ≫ O.ι) x' = x
        rw [Iso.inv_hom_id_assoc]
        rfl
      have hw : g x = p (W.ι w) := by
        rw [← hy]
        change (e.hom ≫ O.ι ≫ g) y = _
        rw [he]
        rfl
      have hMem : p (W.ι w) ∈ V := by
        rw [← hw]
        exact hx
      let z : (U : Scheme) := ⟨W.ι w, hMem⟩
      have hj : j z = w := by
        apply W.ι.isOpenEmbedding.injective
        change (j ≫ W.ι) z = W.ι w
        rw [show j ≫ W.ι = U.ι from Scheme.homOfLE_ι _ _]
        rfl
      have hLift : liftToSchemeReduction j z = y := by
        apply (schemeReductionι (W : Scheme)).isClosedEmbedding.injective
        change (liftToSchemeReduction j ≫ schemeReductionι (W : Scheme)) z = _
        rw [liftToSchemeReduction_comp, hj]
      refine ⟨z, ?_⟩
      change (e.hom ≫ O.ι) (liftToSchemeReduction j z) = _
      rw [hLift, hy]
  let i := IsOpenImmersion.isoOfRangeEq a T.ι hRange
  have hi : i.hom ≫ isospectralDistinctToOrdered K h = q := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc, isospectralDistinctToOrdered_comp_ι, ← Category.assoc,
      IsOpenImmersion.isoOfRangeEq_hom_fac, ha, Scheme.Hom.resLE_comp_ι]
  let : IsIso (i.hom ≫ isospectralDistinctToOrdered K h) := hi.symm ▸ ‹IsIso q›
  exact IsIso.of_isIso_comp_left i.hom _

end Step

theorem isospectralDistinctToOrdered_isIso {n : ℕ} (hn : 0 < n) :
    IsIso (isospectralDistinctToOrdered K hn) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hnOne : n = 1
    · subst n
      let f := isospectralToOrderedPoints K Nat.one_pos
      let V := orderedDistinctOpen K 1
      have he : isospectralDistinctToOrdered K Nat.one_pos = (f.preimageIso V).hom := by
        apply (cancel_mono V.ι).mp
        exact (isospectralDistinctToOrdered_comp_ι K Nat.one_pos).trans (f.preimageIso_hom_ι V).symm
      rw [he]
      infer_instance
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
      have hm : 0 < m := by omega
      let : IsIso (isospectralDistinctToOrdered K hm) := ih m (by omega) hm
      exact isospectralDistinctToOrdered_isIso_step K hm hn

/-- The isospectral Hilbert scheme projects isomorphically to the locus of distinct ordered points. -/
def isospectralDistinctIso {n : ℕ} (hn : 0 < n) :
    (isospectralDistinctOpen K hn : Scheme) ≅ (orderedDistinctOpen K n : Scheme) :=
  let _ := isospectralDistinctToOrdered_isIso K hn
  asIso (isospectralDistinctToOrdered K hn)

@[simp]
theorem isospectralDistinctIso_hom {n : ℕ} (hn : 0 < n) :
    (isospectralDistinctIso K hn).hom = isospectralDistinctToOrdered K hn := rfl

/-- The family classified by the inverse over a distinct configuration is its reduced union. -/
theorem isospectralDistinctIso_inv_familyIdeal {n : ℕ} (hn : 0 < n)
    {L : Type u} [Field L] [IsAlgClosed L] [Algebra K L]
    (z : Spec (CommRingCat.of L) ⟶ (orderedDistinctOpen K n : Scheme))
    (p : OrderedLabel.{u} n → L × L) (hp : Function.Injective p)
    (hz : z ≫ (orderedDistinctOpen K n).ι = orderedPointOf K p) :
    ∃ F : AffineFamily QuadraticChart.PlaneVar L n,
      familyToFerrers (S := K) hn F = z ≫ (isospectralDistinctIso K hn).inv ≫
        (isospectralDistinctOpen K hn).ι ≫ isospectralToHilbert K hn ∧
      F.ideal = ⨅ i, planePointIdeal (p i) := by
  let e := isospectralDistinctIso K hn
  let x := z ≫ e.inv ≫ (isospectralDistinctOpen K hn).ι
  have he : e.hom ≫ (orderedDistinctOpen K n).ι =
      (isospectralDistinctOpen K hn).ι ≫ isospectralToOrderedPoints K hn :=
    isospectralDistinctToOrdered_comp_ι K hn
  have hx : x ≫ isospectralToOrderedPoints K hn = orderedPointOf K p := by
    simpa only [x, Category.assoc, ← he, Iso.inv_hom_id_assoc] using hz
  obtain ⟨F, hF, hI⟩ := exists_familyToFerrers_eq_of_isospectral_distinct K hn x p hp hx
  exact ⟨F, by simpa only [x, e, Category.assoc] using hF, hI⟩

end QtSelection.Geometry.MonomialChart.Atlas
