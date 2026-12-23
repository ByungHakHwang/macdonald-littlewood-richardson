import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FixedFiberBlockRelabel
import QtSelection.Geometry.Character.OrderedLabelAllocation
import QtSelection.Geometry.Character.ChartFiberOrderedOrbits

/-!
# All label allocations in the actual isospectral fibre of a fixed union

The two complementary support selectors partition the full fibre according
to the set of labels in the first component. These opens are disjoint and
cover the fibre, and geometric relabelling gives their precise permutation.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart MvPolynomial CycleForm Character

universe u

variable (K : Type u) [Field K] [Algebra ℚ K]

omit [Algebra ℚ K] in
/-- On a geometric point, a relabelling composes its ordered tuple with the permutation. -/
@[reassoc]
theorem orderedPointOf_comp_relabel {r : ℕ} {L : Type u} [CommRing L] [Algebra K L]
    (p : OrderedLabel.{u} r → L × L) (σ : Equiv.Perm (OrderedLabel.{u} r)) :
    orderedPointOf K p ≫ orderedPointRelabel K σ = orderedPointOf K (p ∘ σ) :=
  orderedPointOf_comp_orderedSelectMap K σ p

variable {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable (F : AffineFamily PlaneVar K n) (G : AffineFamily PlaneVar K m) (hC : IsCoprime F.ideal G.ideal)
variable (a b : Plane (R := K))

private abbrev totalLabels (_ : Type u) (n m : ℕ) := OrderedLabel.{u} (n + m)

local notation "Labels" => totalLabels K n m
local notation "A" => F.disjointUnion G hC
local notation "T" => isospectralFamilyFiber K h A
local notation "ord" => isospectralFamilyFiberToOrderedPoints K h A
local notation "Z" => isospectralUnionFiberSelectorOpen K h F G hC a b
local notation "Alloc" => LabelAllocation Labels n

/-- The open specified by the subset of labels belonging to the first fixed block. -/
def isospectralUnionFiberAllocationOpen (s : Alloc) : (T).Opens :=
  isospectralFamilyFiberRelabelMap K h A (orderedLabelConsecutiveToAllocation s) ⁻¹ᵁ Z

variable {L : Type u} [Field L] [IsAlgClosed L] [Algebra K L]

private abbrev selectorValue (c : Plane (R := K)) (z : L × L) : L :=
  blockSelectorEval z (MvPolynomial.map (algebraMap K L) c)

omit [Algebra ℚ K] [IsAlgClosed L] in
private theorem selector_sum (hab : a + b = 1) (z : L × L) :
    selectorValue K a z + selectorValue K b z = 1 := by
  simpa only [selectorValue, map_add, map_one] using
    congrArg (fun c ↦ blockSelectorEval z (MvPolynomial.map (algebraMap K L) c)) hab

omit [Algebra ℚ K] in
private theorem selector_union_mem (ha : a ∈ F.ideal) (hb : b ∈ G.ideal)
    (p : Labels → L × L)
    (hp : planeFamilyForm ((A).baseChange (algebraMap K L)) = orderedPointForm p) (i : Labels) :
    selectorValue K a (p i) * selectorValue K b (p i) = 0 := by
  have hab : a * b ∈ (A).ideal := ⟨F.ideal.mul_mem_right b ha, G.ideal.mul_mem_left a hb⟩
  have hm : MvPolynomial.map (algebraMap K L) (a * b) ∈ ((A).baseChange (algebraMap K L)).ideal :=
    Ideal.mem_map_of_mem _ hab
  simpa only [map_mul] using blockSelectorEval_eq_zero_of_familyForm _ p hp hm i

omit [Algebra ℚ K] in
private theorem selector_exclusive (ha : a ∈ F.ideal) (hb : b ∈ G.ideal) (hab : a + b = 1)
    (p : Labels → L × L)
    (hp : planeFamilyForm ((A).baseChange (algebraMap K L)) = orderedPointForm p) (i : Labels) :
    selectorValue K a (p i) ≠ 0 ↔ selectorValue K b (p i) = 0 := by
  have hProd := selector_union_mem K F G hC a b ha hb p hp i
  have hSum := selector_sum K a b hab (p i)
  exact ⟨fun h ↦ (mul_eq_zero.mp hProd).resolve_left h,
    fun hz h0 ↦ zero_ne_one (by simpa only [hz, h0, add_zero] using hSum)⟩

omit [IsAlgClosed L] in
private theorem familyFiber_ordered_labels
    (z : Spec (CommRingCat.of L) ⟶ T)
    (hz : z ≫ isospectralFamilyFiberToField K h A = Spec.algebraMap K L) :
    ∃ p : Labels → L × L, z ≫ ord = orderedPointOf K p ∧
      planeFamilyForm ((A).baseChange (algebraMap K L)) = orderedPointForm p := by
  let x := familyToFerrers (S := K) h A
  let π := isospectralToHilbert K h
  let t := z ≫ pullback.snd x π
  have ht : t ≫ π = familyToFerrers (S := K) h ((A).baseChange (algebraMap K L)) := by
    dsimp only [t]
    rw [Category.assoc, ← pullback.condition (f := x) (g := π), ← Category.assoc]
    change (z ≫ isospectralFamilyFiberToField K h A) ≫ x = _
    rw [hz]
    exact (familyToFerrers_natural h A (Algebra.ofId K L)).symm
  have htBase : (t ≫ isospectralToOrderedPoints K h) ≫ orderedPointToBase K (n + m) = Spec.algebraMap K L := by
    rw [Category.assoc, isospectralToOrderedPoints_comp_toBase, isospectralToBase, ← Category.assoc, ht]
    exact familyToFerrers_over_base h _
  obtain ⟨p, hp⟩ := exists_orderedPointOf_eq_of_over_base K _ htBase
  exact ⟨p, by simpa only [t, Category.assoc] using hp,
    (hasIsospectralLift_family_iff K h ((A).baseChange (algebraMap K L)) p).mp ⟨t, ht, hp⟩⟩

omit [Algebra ℚ K] [IsAlgClosed L] in
private theorem selectorOpen_mem_of_labels (s : Alloc)
    (p : Labels → L × L)
    (hEx : ∀ i, selectorValue K a (p i) ≠ 0 ↔ selectorValue K b (p i) = 0) :
    orderedPointOf K (p ∘ orderedLabelConsecutiveToAllocation s) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum L) ∈
      orderedBlockSelectorOpen K n m a b ↔
    ∀ i, selectorValue K b (p i) ≠ 0 ↔ i ∈ s.val := by
  let τ := orderedLabelConsecutiveToAllocation s
  let j₁ (i : OrderedLabel.{u} n) := (orderedLabelAllocationFirstEquiv s i).val
  let j₂ (j : OrderedLabel.{u} m) := (orderedLabelAllocationSecondEquiv s j).val
  have ht : p ∘ τ = orderedAppend (p ∘ j₁) (p ∘ j₂) := by
    funext i
    obtain ⟨k, rfl⟩ := (orderedLabelConsecutiveEquiv.{u} n m).surjective i
    cases k with
    | inl j =>
      change p (orderedLabelConsecutiveToAllocation s (orderedLabelConsecutiveEquiv n m (.inl j))) = _
      rw [orderedLabelConsecutiveToAllocation_apply]
      simp only [orderedLabelAllocationEquiv_inl,
        orderedLabelConsecutiveEquiv_inl, orderedAppend_castAdd, Function.comp_apply, j₁]
    | inr j =>
      change p (orderedLabelConsecutiveToAllocation s (orderedLabelConsecutiveEquiv n m (.inr j))) = _
      rw [orderedLabelConsecutiveToAllocation_apply]
      simp only [orderedLabelAllocationEquiv_inr,
        orderedLabelConsecutiveEquiv_inr, orderedAppend_natAdd, Function.comp_apply, j₂]
  change orderedPointOf K (p ∘ τ) _ ∈ _ ↔ _
  rw [ht, orderedPointOf_mem_orderedBlockSelectorOpen_iff]
  constructor
  · rintro ⟨_, hl, hr⟩ i
    by_cases hi : i ∈ s.val
    · obtain ⟨j, hj⟩ := (orderedLabelAllocationFirstEquiv s).surjective ⟨i, hi⟩
      have hj' : j₁ j = i := congrArg Subtype.val hj
      exact ⟨fun _ ↦ hi, fun _ ↦ hj' ▸ hl j⟩
    · obtain ⟨j, hj⟩ := (orderedLabelAllocationSecondEquiv s).surjective ⟨i, hi⟩
      have hj' : j₂ j = i := congrArg Subtype.val hj
      exact ⟨fun hnz ↦ False.elim (hnz ((hEx i).mp (hj' ▸ hr j))), fun hc ↦ (hi hc).elim⟩
  · intro hS
    have hl (i : OrderedLabel.{u} n) : selectorValue K b (p (j₁ i)) ≠ 0 :=
      (hS _).mpr (orderedLabelAllocationFirstEquiv s i).property
    have hr (j : OrderedLabel.{u} m) : selectorValue K a (p (j₂ j)) ≠ 0 :=
      (hEx _).mpr (not_ne_iff.mp ((hS _).not.mpr (orderedLabelAllocationSecondEquiv s j).property))
    refine ⟨?_, hl, hr⟩
    intro i j he
    exact hl i ((congrArg (selectorValue K b) he).trans ((hEx _).mp (hr j)))

omit [IsAlgClosed L] in
private theorem mem_allocation_of_labels (s : Alloc)
    (z : Spec (CommRingCat.of L) ⟶ T) (p : Labels → L × L)
    (hz : z ≫ ord = orderedPointOf K p)
    (hEx : ∀ i, selectorValue K a (p i) ≠ 0 ↔ selectorValue K b (p i) = 0) :
    z (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum L) ∈ isospectralUnionFiberAllocationOpen K h F G hC a b s ↔
      ∀ i, selectorValue K b (p i) ≠ 0 ↔ i ∈ s.val := by
  let τ := orderedLabelConsecutiveToAllocation s
  change (z ≫ isospectralFamilyFiberRelabelMap K h A τ ≫ ord) _ ∈ orderedBlockSelectorOpen K n m a b ↔ _
  rw [isospectralFamilyFiberRelabelMap_toOrdered, ← Category.assoc, hz, orderedPointOf_comp_relabel]
  exact selectorOpen_mem_of_labels K a b s p hEx

variable (ha : a ∈ F.ideal) (hb : b ∈ G.ideal) (hab : a + b = 1)

include hn hm ha hb hab in
/-- The selected allocation opens cover the actual fibre of the fixed union. -/
theorem isospectralUnionFiberAllocationOpen_cover (x : T) :
    ∃ s : Alloc, x ∈ isospectralUnionFiberAllocationOpen K h F G hC a b s := by
  classical
  let L := AlgebraicClosure ((T).residueField x)
  let z := geometricResiduePoint T x
  let : Algebra K L := (Spec.preimage (z ≫ isospectralFamilyFiberToField K h A)).hom.toAlgebra
  let : Algebra ℚ L := ((algebraMap K L).comp (algebraMap ℚ K)).toAlgebra
  obtain ⟨p, hp, hForm⟩ := familyFiber_ordered_labels K h F G hC z (Spec.map_preimage _).symm
  let F₀ := F.baseChange (algebraMap K L)
  let G₀ := G.baseChange (algebraMap K L)
  obtain ⟨p₀, hp₀⟩ := exists_orderedPointForm_of_planeFamily hn F₀
  obtain ⟨q₀, hq₀⟩ := exists_orderedPointForm_of_planeFamily hm G₀
  have heq : orderedPointForm (orderedAppend p₀ q₀) = orderedPointForm p := by
    rw [← hForm, AffineFamily.baseChange_disjointUnion, planeFamilyForm_disjointUnion,
      orderedPointForm_orderedAppend, hp₀, hq₀]
  obtain ⟨τ, hτ⟩ := exists_perm_of_orderedPointForm_eq _ _ heq
  let j : OrderedLabel.{u} n ↪ Labels :=
    ⟨fun i ↦ τ (orderedLabelConsecutiveEquiv n m (.inl i)),
      fun _ _ he ↦ Sum.inl.inj ((orderedLabelConsecutiveEquiv n m).injective (τ.injective he))⟩
  let s : Alloc := ⟨Finset.univ.map j, by rw [Finset.card_map, Finset.card_univ, Fintype.card_ulift, Fintype.card_fin]⟩
  refine ⟨s, ?_⟩
  let y : Spec (CommRingCat.of L) := ⟨⊥, Ideal.isPrime_bot⟩
  rw [← geometricResiduePoint_apply T x y]
  apply (mem_allocation_of_labels K h F G hC a b s z p hp
    (selector_exclusive K F G hC a b ha hb hab p hForm)).mpr
  have haL : MvPolynomial.map (algebraMap K L) a ∈ F₀.ideal := Ideal.mem_map_of_mem _ ha
  have hbL : MvPolynomial.map (algebraMap K L) b ∈ G₀.ideal := Ideal.mem_map_of_mem _ hb
  have hl (i : OrderedLabel.{u} n) : selectorValue K b (p (j i)) ≠ 0 := by
    have ha₀ : selectorValue K a (p₀ i) = 0 := blockSelectorEval_eq_zero_of_familyForm F₀ p₀ hp₀ haL i
    have hSum := selector_sum K a b hab (p₀ i)
    have he : p (j i) = p₀ i := by
      simpa only [j, Function.Embedding.coeFn_mk, orderedLabelConsecutiveEquiv_inl, orderedAppend_castAdd]
        using hτ (orderedLabelConsecutiveEquiv n m (.inl i))
    rw [he]
    intro hz
    rw [ha₀, hz, add_zero] at hSum
    exact zero_ne_one hSum
  have hr (i : OrderedLabel.{u} m) : selectorValue K b (p (τ (orderedLabelConsecutiveEquiv n m (.inr i)))) = 0 := by
    rw [hτ, orderedLabelConsecutiveEquiv_inr, orderedAppend_natAdd]
    exact blockSelectorEval_eq_zero_of_familyForm G₀ q₀ hq₀ hbL i
  intro i
  change selectorValue K b (p i) ≠ 0 ↔ i ∈ Finset.univ.map j
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · intro hi
    obtain ⟨r, rfl⟩ := ((orderedLabelConsecutiveEquiv n m).trans τ).surjective i
    cases r with
    | inl l => exact ⟨l, rfl⟩
    | inr r => exact (hi (hr r)).elim
  · rintro ⟨l, rfl⟩
    exact hl l

include ha hb hab in
/-- Distinct subsets of first-block labels give disjoint actual opens. -/
theorem isospectralUnionFiberAllocationOpen_pairwise_disjoint :
    Pairwise (fun s t : Alloc ↦ Disjoint (isospectralUnionFiberAllocationOpen K h F G hC a b s)
      (isospectralUnionFiberAllocationOpen K h F G hC a b t)) := by
  classical
  intro s t hst
  rw [← TopologicalSpace.Opens.coe_disjoint]
  apply Set.disjoint_left.mpr
  intro x hs ht
  let L := AlgebraicClosure ((T).residueField x)
  let z := geometricResiduePoint T x
  let : Algebra K L := (Spec.preimage (z ≫ isospectralFamilyFiberToField K h A)).hom.toAlgebra
  obtain ⟨p, hp, hForm⟩ := familyFiber_ordered_labels K h F G hC z (Spec.map_preimage _).symm
  let y : Spec (CommRingCat.of L) := ⟨⊥, Ideal.isPrime_bot⟩
  rw [← geometricResiduePoint_apply T x y] at hs ht
  have hex := selector_exclusive K F G hC a b ha hb hab p hForm
  have hs' := (mem_allocation_of_labels K h F G hC a b s z p hp hex).mp hs
  have ht' := (mem_allocation_of_labels K h F G hC a b t z p hp hex).mp ht
  apply hst
  apply Subtype.ext
  ext i
  exact (hs' i).symm.trans (ht' i)

end QtSelection.Geometry.MonomialChart.Atlas
