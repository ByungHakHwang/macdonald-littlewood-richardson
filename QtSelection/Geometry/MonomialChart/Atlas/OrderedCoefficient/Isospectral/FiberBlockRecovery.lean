import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FiberBlockSelectorOpen
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FiberSplitUniqueness
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.Factorization

/-!
# Recovering fixed Hilbert inputs on the ordered selector open

This comparison holds for arbitrary affine test rings. The common embedded
union determines the disjoint splitting once its geometric supports have
been selected by the ordered labels.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart CycleForm MvPolynomial

universe u

variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "U" => isospectralPairDisjointOpen K hn hm
local notation "Y₁" => isospectralHilbertScheme K hn
local notation "Y₂" => isospectralHilbertScheme K hm
local notation "π₁" => pullback.fst (isospectralToBase K hn) (isospectralToBase K hm)
local notation "π₂" => pullback.snd (isospectralToBase K hn) (isospectralToBase K hm)
local notation "ω" => isospectralPairUnionOrderedMap K hn hm
local notation "β" => isospectralPairUnionHilbertMap K hn hm h

variable {R : Type u} [CommRing R] [Algebra K R]

private theorem exists_disjointAffineInputFamilies
    (t : Spec (CommRingCat.of R) ⟶ (U : Scheme))
    (ht : t ≫ isospectralPairDisjointOpenToBase K hn hm = Spec.algebraMap K R) :
    ∃ (F' : AffineFamily PlaneVar R n) (G' : AffineFamily PlaneVar R m)
      (hC' : IsCoprime F'.ideal G'.ideal),
      t ≫ (U).ι ≫ π₁ ≫ isospectralToHilbert K hn = familyToFerrers (S := K) hn F' ∧
      t ≫ (U).ι ≫ π₂ ≫ isospectralToHilbert K hm = familyToFerrers (S := K) hm G' ∧
      t ≫ β = familyToFerrers (S := K) h (F'.disjointUnion G' hC') := by
  let b := t ≫ isospectralPairDisjointToHilbertOpen K hn hm
  have hb : b ≫ (disjointPairOpen K hn hm).ι ≫ inputPairToBase K hn hm = Spec.algebraMap K R := by
    simpa only [b, Category.assoc, isospectralPairDisjointToHilbertOpen_comp_ι_assoc,
      inputPairToBase, isospectralPairToHilbert_fst_assoc, isospectralPairDisjointOpenToBase,
      isospectralPairToBase, isospectralToBase] using ht
  obtain ⟨F', G', hC', he⟩ := exists_familyPairToDisjointOpen_eq hn hm b hb
  have hHil : familyPairToFerrers (S := K) hn hm F' G' = t ≫ (U).ι ≫ isospectralPairToHilbert K hn hm := by
    simpa only [b, Category.assoc, familyPairToDisjointOpen_comp,
      isospectralPairDisjointToHilbertOpen_comp_ι] using congrArg (· ≫ (disjointPairOpen K hn hm).ι) he
  refine ⟨F', G', hC', ?_, ?_, ?_⟩
  · simpa only [Category.assoc, familyPairToFerrers_fst, isospectralPairToHilbert_fst] using
      congrArg (· ≫ pullback.fst _ _) hHil.symm
  · simpa only [Category.assoc, familyPairToFerrers_snd, isospectralPairToHilbert_snd] using
      congrArg (· ≫ pullback.snd _ _) hHil.symm
  · rw [isospectralPairUnionHilbertMap, ← Category.assoc]
    change b ≫ globalUnionToFerrers K hn hm h = _
    rw [← he, familyPairToDisjointOpen_comp_globalUnionToFerrers]

private theorem exists_geometricPairLabels {L : Type u} [Field L] [Algebra K L]
    (y : Spec (CommRingCat.of L) ⟶ (U : Scheme))
    (hy : y ≫ isospectralPairDisjointOpenToBase K hn hm = Spec.algebraMap K L) :
    ∃ (p : OrderedLabel.{u} n → L × L) (q : OrderedLabel.{u} m → L × L),
      y ≫ (U).ι ≫ π₁ ≫ isospectralToOrderedPoints K hn = orderedPointOf K p ∧
      y ≫ (U).ι ≫ π₂ ≫ isospectralToOrderedPoints K hm = orderedPointOf K q ∧
      y ≫ ω = orderedPointOf K (orderedAppend p q) := by
  let y₁ : Spec (CommRingCat.of L) ⟶ Y₁ := y ≫ (U).ι ≫ π₁
  let y₂ : Spec (CommRingCat.of L) ⟶ Y₂ := y ≫ (U).ι ≫ π₂
  have hy₁ : y₁ ≫ isospectralToBase K hn = Spec.algebraMap K L := by
    simpa only [y₁, Category.assoc, isospectralPairDisjointOpenToBase, isospectralPairToBase] using hy
  have hy₂ : y₂ ≫ isospectralToBase K hm = Spec.algebraMap K L := by
    calc
      y₂ ≫ isospectralToBase K hm = (y ≫ (U).ι) ≫ (π₂ ≫ isospectralToBase K hm) := by
        simp only [y₂, Category.assoc]
      _ = (y ≫ (U).ι) ≫ (π₁ ≫ isospectralToBase K hn) :=
        congrArg ((y ≫ (U).ι) ≫ ·) pullback.condition.symm
      _ = _ := by simpa only [y₁, Category.assoc] using hy₁
  obtain ⟨p, hp⟩ := exists_orderedPointOf_eq_of_over_base K (y₁ ≫ isospectralToOrderedPoints K hn)
    (by rwa [Category.assoc, isospectralToOrderedPoints_comp_toBase])
  obtain ⟨q, hq⟩ := exists_orderedPointOf_eq_of_over_base K (y₂ ≫ isospectralToOrderedPoints K hm)
    (by rwa [Category.assoc, isospectralToOrderedPoints_comp_toBase])
  refine ⟨p, q, by simpa only [y₁, Category.assoc] using hp, by simpa only [y₂, Category.assoc] using hq, ?_⟩
  have e : y ≫ (U).ι ≫ isospectralPairToOrderedPoints K hn hm =
      pullback.lift (orderedPointOf K p) (orderedPointOf K q) (by simp only [orderedPointOf_comp_toBase]) := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, isospectralPairToOrderedPoints_fst, pullback.lift_fst, y₁] using hp
    · simpa only [Category.assoc, isospectralPairToOrderedPoints_snd, pullback.lift_snd, y₂] using hq
  rw [isospectralPairUnionOrderedMap, ← Category.assoc]
  change (y ≫ (U).ι ≫ isospectralPairToOrderedPoints K hn hm) ≫ orderedAppendMap K n m = _
  rw [e, pullback_lift_orderedPoints_comp_orderedAppendMap]

/-- An affine point of the separated product with a fixed embedded union and
prescribed support allocation has the two fixed Hilbert inputs, with their
full scheme structure over the test ring. -/
theorem isospectralPairHilbert_eq_fixed_of_selector
    (F : AffineFamily PlaneVar K n) (G : AffineFamily PlaneVar K m) (hC : IsCoprime F.ideal G.ideal)
    {a b : Plane (R := K)} (ha : a ∈ F.ideal) (hb : b ∈ G.ideal)
    (t : Spec (CommRingCat.of R) ⟶ (U : Scheme))
    (ht : t ≫ isospectralPairDisjointOpenToBase K hn hm = Spec.algebraMap K R)
    (hUnion : t ≫ β = Spec.algebraMap K R ≫ familyToFerrers (S := K) h (F.disjointUnion G hC))
    (hSel : ∀ x, (t ≫ ω) x ∈ orderedBlockSelectorOpen K n m a b) :
    t ≫ (U).ι ≫ π₁ ≫ isospectralToHilbert K hn =
        Spec.algebraMap K R ≫ familyToFerrers (S := K) hn F ∧
      t ≫ (U).ι ≫ π₂ ≫ isospectralToHilbert K hm =
        Spec.algebraMap K R ≫ familyToFerrers (S := K) hm G := by
  let F₀ := F.baseChange (algebraMap K R)
  let G₀ := G.baseChange (algebraMap K R)
  have hC₀ : IsCoprime F₀.ideal G₀.ideal := AffineFamily.baseChange_coprime _ hC
  obtain ⟨F', G', hC', hF', hG', hUnion'⟩ := exists_disjointAffineInputFamilies K hn hm h t ht
  have hSame : F₀.disjointUnion G₀ hC₀ = F'.disjointUnion G' hC' := by
    apply familyToFerrers_injective (S := K) h
    have hBC : (F.disjointUnion G hC).baseChange (algebraMap K R) = F₀.disjointUnion G₀ hC₀ :=
      AffineFamily.baseChange_disjointUnion _ F G hC
    rw [← hBC]
    exact (familyToFerrers_natural h _ (Algebra.ofId K R)).trans (hUnion.symm.trans hUnion')
  have hFields (L : Type u) [Field L] [IsAlgClosed L] (f : R →+* L) :
      F₀.baseChange f = F'.baseChange f := by
    let : Algebra K L := (f.comp (algebraMap K R)).toAlgebra
    let : Algebra ℚ L := ((algebraMap K L).comp (algebraMap ℚ K)).toAlgebra
    let fₐ : R →ₐ[K] L := ⟨f, fun _ ↦ rfl⟩
    let j := Spec.map (CommRingCat.ofHom f)
    let y := j ≫ t
    have hy : y ≫ isospectralPairDisjointOpenToBase K hn hm = Spec.algebraMap K L := by
      rw [Category.assoc, ht]
      exact (Spec.map_comp _ _).symm
    have hp₀ : y ≫ (U).ι ≫ π₁ ≫ isospectralToHilbert K hn =
        familyToFerrers (S := K) hn (F'.baseChange f) := by
      dsimp only [y]
      rw [Category.assoc, hF', familyToFerrers_natural hn F' fₐ]
    have hq₀ : y ≫ (U).ι ≫ π₂ ≫ isospectralToHilbert K hm =
        familyToFerrers (S := K) hm (G'.baseChange f) := by
      dsimp only [y]
      rw [Category.assoc, hG', familyToFerrers_natural hm G' fₐ]
    obtain ⟨p, q, hp, hq, hP⟩ := exists_geometricPairLabels K hn hm y hy
    have hpForm := (hasIsospectralLift_family_iff K hn (F'.baseChange f) p).mp
      ⟨y ≫ (U).ι ≫ π₁, by simpa only [Category.assoc] using hp₀, by simpa only [Category.assoc] using hp⟩
    have hqForm := (hasIsospectralLift_family_iff K hm (G'.baseChange f) q).mp
      ⟨y ≫ (U).ι ≫ π₂, by simpa only [Category.assoc] using hq₀, by simpa only [Category.assoc] using hq⟩
    let z : Spec (CommRingCat.of L) := ⟨⊥, Ideal.isPrime_bot⟩
    have hCut : (y ≫ ω) z ∈ orderedBlockSelectorOpen K n m a b := by
      dsimp only [y]
      rw [Category.assoc, Scheme.Hom.comp_apply]
      exact hSel (j z)
    rw [hP, orderedPointOf_mem_orderedBlockSelectorOpen_iff] at hCut
    have hAlg : (algebraMap K L) = f.comp (algebraMap K R) := rfl
    have haL : MvPolynomial.map (algebraMap K L) a ∈ (F₀.baseChange f).ideal := by
      dsimp only [F₀]
      rw [AffineFamily.baseChange_comp, ← hAlg, AffineFamily.baseChange_ideal]
      exact Ideal.mem_map_of_mem _ ha
    have hbL : MvPolynomial.map (algebraMap K L) b ∈ (G₀.baseChange f).ideal := by
      dsimp only [G₀]
      rw [AffineFamily.baseChange_comp, ← hAlg, AffineFamily.baseChange_ideal]
      exact Ideal.mem_map_of_mem _ hb
    have hSameL : (F₀.baseChange f).disjointUnion (G₀.baseChange f) (AffineFamily.baseChange_coprime f hC₀) =
        (F'.baseChange f).disjointUnion (G'.baseChange f) (AffineFamily.baseChange_coprime f hC') := by
      simpa only [AffineFamily.baseChange_disjointUnion] using congrArg (AffineFamily.baseChange f) hSame
    exact (eq_familyPair_of_disjointUnion_eq_of_selector hn hm _ _ _ _ _ _ hSameL p q hpForm hqForm
      haL hbL hCut.2.1 hCut.2.2).1
  obtain ⟨heF, heG⟩ := AffineFamily.eq_pair_of_disjointUnion_eq_of_geometric_baseChanges_eq
    F₀ F' G₀ G' hC₀ hC' hSame hFields
  rw [hF', hG', ← heF, ← heG]
  exact ⟨familyToFerrers_natural hn F (Algebra.ofId K R), familyToFerrers_natural hm G (Algebra.ofId K R)⟩

/-- Fixed comaximal Hilbert components have their first and second labels in
the matching selector open, even when the source scheme is nonreduced. -/
theorem isospectralPair_mem_selector_of_fixed_hilbert {T : Scheme.{u}}
    (F : AffineFamily PlaneVar K n) (G : AffineFamily PlaneVar K m) (hC : IsCoprime F.ideal G.ideal)
    {a b : Plane (R := K)} (ha : a ∈ F.ideal) (hb : b ∈ G.ideal) (hab : a + b = 1)
    (t : T ⟶ (U : Scheme)) (f : T ⟶ Spec (CommRingCat.of K))
    (ht : t ≫ isospectralPairDisjointOpenToBase K hn hm = f)
    (hF : t ≫ (U).ι ≫ π₁ ≫ isospectralToHilbert K hn = f ≫ familyToFerrers (S := K) hn F)
    (hG : t ≫ (U).ι ≫ π₂ ≫ isospectralToHilbert K hm = f ≫ familyToFerrers (S := K) hm G)
    (x : T) : (t ≫ ω) x ∈ orderedBlockSelectorOpen K n m a b := by
  let L := AlgebraicClosure (T.residueField x)
  let j := geometricResiduePoint T x
  let : Algebra K L := (Spec.preimage (j ≫ f)).hom.toAlgebra
  let y := j ≫ t
  have hBase : j ≫ f = Spec.algebraMap K L := (Spec.map_preimage _).symm
  have hy : y ≫ isospectralPairDisjointOpenToBase K hn hm = Spec.algebraMap K L := by
    dsimp only [y]
    rw [Category.assoc, ht, hBase]
  obtain ⟨p, q, hp, hq, hP⟩ := exists_geometricPairLabels K hn hm y hy
  let F₀ := F.baseChange (algebraMap K L)
  let G₀ := G.baseChange (algebraMap K L)
  have hF₀ : y ≫ (U).ι ≫ π₁ ≫ isospectralToHilbert K hn = familyToFerrers (S := K) hn F₀ := by
    dsimp only [y, F₀]
    rw [Category.assoc, hF, ← Category.assoc, hBase]
    exact (familyToFerrers_natural hn F (Algebra.ofId K L)).symm
  have hG₀ : y ≫ (U).ι ≫ π₂ ≫ isospectralToHilbert K hm = familyToFerrers (S := K) hm G₀ := by
    dsimp only [y, G₀]
    rw [Category.assoc, hG, ← Category.assoc, hBase]
    exact (familyToFerrers_natural hm G (Algebra.ofId K L)).symm
  have hpForm := (hasIsospectralLift_family_iff K hn F₀ p).mp
    ⟨y ≫ (U).ι ≫ π₁, by simpa only [Category.assoc] using hF₀, by simpa only [Category.assoc] using hp⟩
  have hqForm := (hasIsospectralLift_family_iff K hm G₀ q).mp
    ⟨y ≫ (U).ι ≫ π₂, by simpa only [Category.assoc] using hG₀, by simpa only [Category.assoc] using hq⟩
  have haL : MvPolynomial.map (algebraMap K L) a ∈ F₀.ideal := Ideal.mem_map_of_mem _ ha
  have hbL : MvPolynomial.map (algebraMap K L) b ∈ G₀.ideal := Ideal.mem_map_of_mem _ hb
  let z : Spec (CommRingCat.of L) := ⟨⊥, Ideal.isPrime_bot⟩
  have hEval (c : L × L) := congrArg (fun x ↦ blockSelectorEval c (MvPolynomial.map (algebraMap K L) x)) hab
  have ha' (i : OrderedLabel.{u} n) := blockSelectorEval_eq_zero_of_familyForm F₀ p hpForm haL i
  have hb' (i : OrderedLabel.{u} m) := blockSelectorEval_eq_zero_of_familyForm G₀ q hqForm hbL i
  have hx : j z = x := geometricResiduePoint_apply T x z
  rw [← hx]
  change (j ≫ t ≫ ω) z ∈ orderedBlockSelectorOpen K n m a b
  rw [← Category.assoc, show j ≫ t = y from rfl, hP, orderedPointOf_mem_orderedBlockSelectorOpen_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hc₀ := AffineFamily.baseChange_coprime (algebraMap K L) hC
    exact (isCoprime_iff_crossSeparated_of_isospectralPoints hn hm F₀ G₀ p q
      (y ≫ (U).ι ≫ π₁) (y ≫ (U).ι ≫ π₂)
      (by simpa only [Category.assoc] using hF₀) (by simpa only [Category.assoc] using hG₀)
      (by simpa only [Category.assoc] using hp) (by simpa only [Category.assoc] using hq)).mp hc₀
  · intro i
    have h₁ := hEval (p i)
    simp only [map_add, map_one, ha' i, zero_add] at h₁
    exact fun hz ↦ zero_ne_one (hz.symm.trans h₁)
  · intro i
    have h₁ := hEval (q i)
    simp only [map_add, map_one, hb' i, add_zero] at h₁
    exact fun hz ↦ zero_ne_one (hz.symm.trans h₁)

end QtSelection.Geometry.MonomialChart.Atlas
