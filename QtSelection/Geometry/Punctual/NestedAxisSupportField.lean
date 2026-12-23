import QtSelection.Geometry.Punctual.NestedSupportBlocks
import QtSelection.Geometry.Punctual.AxisSupportField
import QtSelection.Geometry.AffineFamily.Containment

/-!
# Fields of definition of ordered nested families on the horizontal axis
-/

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart CycleForm OrderedSupport Punctual

universe u

noncomputable section

variable {K L : Type u} [Field K] [Infinite K] [Field L] [CharZero L] [IsAlgClosed L] [Algebra K L]

omit [Infinite K] [CharZero L] [IsAlgClosed L] in
private theorem exists_nestedAxisParameters_of_punctual
    {ι : Type u} [Fintype ι]
    (w v : ι → ℕ) (hw : ∀ i, 0 < v i) (c : ι → L × L) (hAxis : ∀ i, (c i).2 = 0)
    (A : ∀ i, AffineFamily PlaneVar L (w i)) (B : ∀ i, AffineFamily PlaneVar L (v i))
    (hP : ∀ i, ∃ (R : CommAlgCat.{u} K), Algebra.FiniteType K R ∧
      ringKrullDim R ≤ (v i - 1 : ℕ) ∧
      ∃ f : R →ₐ[K] L, ∀ E : IntermediateField K L,
        Set.range f ⊆ E → (c i).1 ∈ E → (c i).2 ∈ E →
          (A i).IsDefinedOver E ∧ (B i).IsDefinedOver E) :
    ∃ E : IntermediateField K L, Algebra.trdeg K E ≤ (∑ i, v i : ℕ) ∧
      (∀ i, (c i).1 ∈ E ∧ (c i).2 ∈ E) ∧
      ∀ i, (A i).IsDefinedOver E ∧ (B i).IsDefinedOver E := by
  classical
  choose D hD hDim f hField using hP
  let R : Option ι → CommAlgCat.{u} K
    | none => CommAlgCat.of K (MvPolynomial ι K)
    | some i => D i
  let g : ∀ j, R j →ₐ[K] L
    | none => MvPolynomial.aeval (fun i ↦ (c i).1)
    | some i => f i
  let b : Option ι → ℕ
    | none => Fintype.card ι
    | some i => v i - 1
  let hType : ∀ j, Algebra.FiniteType K (R j) := by
    rintro (_ | i)
    · change Algebra.FiniteType K (MvPolynomial ι K)
      infer_instance
    · exact hD i
  have hB (j : Option ι) : ringKrullDim (R j) ≤ b j := by
    rcases j with _ | i
    · change ringKrullDim (MvPolynomial ι K) ≤ (Fintype.card ι : ℕ)
      simp [Nat.card_eq_fintype_card]
    · exact hDim i
  let T := ⋃ j ∈ (Finset.univ : Finset (Option ι)), Set.range (g j)
  let E := IntermediateField.adjoin K T
  have hRange (j : Option ι) : Set.range (g j) ⊆ E := by
    intro z hz
    exact IntermediateField.subset_adjoin K T
      (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨Finset.mem_univ j, hz⟩⟩)
  have hBudget : Algebra.trdeg K E ≤ (∑ i, v i : ℕ) := by
    have h := trdeg_adjoin_iUnion_finiteType_evaluations_le Finset.univ b g (fun j _ ↦ hB j)
    change Algebra.trdeg K E ≤ (∑ j, b j : ℕ) at h
    rw [Fintype.sum_option] at h
    change Algebra.trdeg K E ≤ (Fintype.card ι + ∑ i, (v i - 1) : ℕ) at h
    have hs : Fintype.card ι + ∑ i, (v i - 1) = ∑ i, v i := calc
      _ = (∑ _ : ι, 1) + ∑ i, (v i - 1) := by simp
      _ = ∑ i, (1 + (v i - 1)) := Finset.sum_add_distrib.symm
      _ = _ := Finset.sum_congr rfl (fun i _ ↦ by have := hw i; omega)
    rwa [hs] at h
  have hCentre (i : ι) : (c i).1 ∈ E ∧ (c i).2 ∈ E := by
    have hFree := hRange none ⟨MvPolynomial.X i, rfl⟩
    change MvPolynomial.aeval (fun j ↦ (c j).1) (MvPolynomial.X i) ∈ E at hFree
    rw [MvPolynomial.aeval_X] at hFree
    exact ⟨hFree, (hAxis i).symm ▸ E.zero_mem⟩
  exact ⟨E, hBudget, hCentre, fun i ↦ hField i E (hRange (some i)) (hCentre i).1 (hCentre i).2⟩

/-- A consecutive nested pair on the horizontal axis descends with budget
equal to the larger length given the punctual bound for consecutive flags. -/
theorem exists_nestedAxisSupport_fieldOfDefinition_of_punctual
    (hP : ∀ {d : ℕ} (F : AffineFamily PlaneVar L d) (G : AffineFamily PlaneVar L (d + 1)),
      G.ideal ≤ F.ideal → ∀ c : L × L,
      planeFamilyForm G = cyclePolynomial (Multiset.replicate (d + 1) c) →
      ∃ (R : CommAlgCat.{u} K), Algebra.FiniteType K R ∧ ringKrullDim R ≤ (d : ℕ) ∧
      ∃ f : R →ₐ[K] L, ∀ E : IntermediateField K L,
        Set.range f ⊆ E → c.1 ∈ E → c.2 ∈ E → F.IsDefinedOver E ∧ G.IsDefinedOver E)
    {ι : Type u} [Fintype ι]
    (w v : ι → ℕ) (hv : ∀ i, 0 < v i) (hw : ∀ i, v i = w i ∨ v i = w i + 1)
    (c : ι → L × L) (hc : Function.Injective c) (hAxis : ∀ i, (c i).2 = 0)
    (F : AffineFamily PlaneVar L (∑ i, w i)) (G : AffineFamily PlaneVar L (∑ i, v i))
    (hFG : G.ideal ≤ F.ideal)
    (hF : planeFamilyForm F = cyclePolynomial (∑ i, Multiset.replicate (w i) (c i)))
    (hG : planeFamilyForm G = cyclePolynomial (∑ i, Multiset.replicate (v i) (c i))) :
    ∃ E : IntermediateField K L, Algebra.trdeg K E ≤ (∑ i, v i : ℕ) ∧
      (∀ i, (c i).1 ∈ E ∧ (c i).2 ∈ E) ∧ F.IsDefinedOver E ∧ G.IsDefinedOver E := by
  classical
  obtain ⟨A, B, hI, hJ, hA, hB, hBlock⟩ :=
    exists_punctualNestedSupportBlocks L w v c hc F G hFG hF hG
  have hParameters (d e : ℕ) (hLen : e = d ∨ e = d + 1)
      (a : AffineFamily PlaneVar L d) (b : AffineFamily PlaneVar L e) (hab : b.ideal ≤ a.ideal)
      (x : L × L) (hx : planeFamilyForm b = cyclePolynomial (Multiset.replicate e x)) :
      ∃ (R : CommAlgCat.{u} K), Algebra.FiniteType K R ∧ ringKrullDim R ≤ (e - 1 : ℕ) ∧
      ∃ f : R →ₐ[K] L, ∀ E : IntermediateField K L,
        Set.range f ⊆ E → x.1 ∈ E → x.2 ∈ E → a.IsDefinedOver E ∧ b.IsDefinedOver E := by
    rcases hLen with rfl | rfl
    · have hSame : b = a := AffineFamily.eq_of_ideal_le b a hab
      obtain ⟨R, hType, hDim, f, hf⟩ :=
        exists_punctualCentre_parameterRing (K := K) b x hx
      exact ⟨R, hType, hDim, f, fun E hE hX hY ↦ ⟨hSame ▸ hf E hE hX hY, hf E hE hX hY⟩⟩
    · simpa only [Nat.add_sub_cancel] using hP a b hab x hx
  obtain ⟨E, hDeg, hCentre, hBlocks⟩ :=
    exists_nestedAxisParameters_of_punctual w v hv c hAxis A B
      (fun i ↦ hParameters (w i) (v i) (hw i) (A i) (B i) (hBlock i).1 (c i) (hBlock i).2.2)
  refine ⟨E, hDeg, hCentre, ?_, ?_⟩
  · have hEq : AffineFamily.finiteDisjointUnion A hA = F := AffineFamily.ext hI
    rw [← hEq]
    exact AffineFamily.finiteDisjointUnion_isDefinedOver A hA E fun i ↦ (hBlocks i).1
  · have hEq : AffineFamily.finiteDisjointUnion B hB = G := AffineFamily.ext hJ
    rw [← hEq]
    exact AffineFamily.finiteDisjointUnion_isDefinedOver B hB E fun i ↦ (hBlocks i).2


omit [Infinite K] [CharZero L] [IsAlgClosed L] in
private theorem transferLength_properties {n m : ℕ} (h : n = m) (F : AffineFamily PlaneVar L n) :
    let G : AffineFamily PlaneVar L m := h ▸ F
    G.ideal = F.ideal ∧ planeFamilyForm G = planeFamilyForm F ∧
      ∀ E : IntermediateField K L, G.IsDefinedOver E ↔ F.IsDefinedOver E := by
  subst m
  exact ⟨rfl, rfl, fun _ ↦ Iff.rfl⟩

/-- A flag with all ordered labels on the horizontal axis descends to the
support budget, once punctual flags satisfy the consecutive bound. -/
theorem exists_nestedAxisOrderedSupport_fieldOfDefinition_of_punctual
    (hP : ∀ {d : ℕ} (F : AffineFamily PlaneVar L d) (G : AffineFamily PlaneVar L (d + 1)),
      G.ideal ≤ F.ideal → ∀ c : L × L,
      planeFamilyForm G = cyclePolynomial (Multiset.replicate (d + 1) c) →
      ∃ (R : CommAlgCat.{u} K), Algebra.FiniteType K R ∧ ringKrullDim R ≤ (d : ℕ) ∧
      ∃ f : R →ₐ[K] L, ∀ E : IntermediateField K L,
        Set.range f ⊆ E → c.1 ∈ E → c.2 ∈ E → F.IsDefinedOver E ∧ G.IsDefinedOver E)
    {n : ℕ} (F : AffineFamily PlaneVar L n) (G : AffineFamily PlaneVar L (n + 1))
    (p : OrderedLabel.{u} n → L × L) (q : OrderedLabel.{u} 1 → L × L)
    (hFG : G.ideal ≤ F.ideal) (hF : planeFamilyForm F = orderedPointForm p)
    (hG : planeFamilyForm G = orderedPointForm (orderedAppend p q))
    (hp : ∀ i, (p i).2 = 0) (hq : ∀ i, (q i).2 = 0) :
    ∃ E : IntermediateField K L, Algebra.trdeg K E ≤ n + 1 ∧ F.IsDefinedOver E ∧ G.IsDefinedOver E := by
  classical
  let a := orderedLeftMultiplicity p q
  let b := orderedRightMultiplicity p q
  let v (i : OrderedCenters p q) := a i + b i
  let c (i : OrderedCenters p q) := i.val
  have ha : (∑ i, a i) = n := sum_orderedLeftMultiplicity p q
  have hb : (∑ i, b i) = 1 := sum_orderedRightMultiplicity p q
  have hv : (∑ i, v i) = n + 1 := by simp only [v, Finset.sum_add_distrib, ha, hb]
  have hPos (i : OrderedCenters p q) : 0 < v i := multiplicity_add_pos _ _ i
  have hOne (i : OrderedCenters p q) : v i = a i ∨ v i = a i + 1 := by
    have hBound : b i ≤ 1 :=
      hb ▸ Finset.single_le_sum (f := b) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    unfold v
    omega
  have hAxis (i : OrderedCenters p q) : (c i).2 = 0 := by
    have h := Multiset.mem_toFinset.mp i.property
    change c i ∈ orderedCycle p + orderedCycle q at h
    rcases Multiset.mem_add.mp h with h | h
    · obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp (show c i ∈ Finset.univ.val.map p from h)
      exact congrArg Prod.snd hj.symm |>.trans (hp j)
    · obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp (show c i ∈ Finset.univ.val.map q from h)
      exact congrArg Prod.snd hj.symm |>.trans (hq j)
  let F' : AffineFamily PlaneVar L (∑ i, a i) := ha.symm ▸ F
  let G' : AffineFamily PlaneVar L (∑ i, v i) := hv.symm ▸ G
  have hPropsF := transferLength_properties (K := K) ha.symm F
  have hPropsG := transferLength_properties (K := K) hv.symm G
  have hI : G'.ideal ≤ F'.ideal := by
    change (hv.symm ▸ G : AffineFamily PlaneVar L (∑ i, v i)).ideal ≤
      (ha.symm ▸ F : AffineFamily PlaneVar L (∑ i, a i)).ideal
    rwa [hPropsF.1, hPropsG.1]
  have hFormsF : planeFamilyForm F' = cyclePolynomial (∑ i, Multiset.replicate (a i) (c i)) :=
    hPropsF.2.1.trans (hF.trans (congrArg cyclePolynomial (orderedCycle_eq_sum_replicate_left p q)))
  have hFormsG : planeFamilyForm G' = cyclePolynomial (∑ i, Multiset.replicate (v i) (c i)) :=
    hPropsG.2.1.trans (hG.trans (congrArg cyclePolynomial (orderedCycle_orderedAppend_eq_sum_replicate p q)))
  obtain ⟨E, hDeg, _, hEF, hEG⟩ := exists_nestedAxisSupport_fieldOfDefinition_of_punctual
    hP a v hPos hOne c Subtype.val_injective hAxis F' G' hI hFormsF hFormsG
  refine ⟨E, ?_, (hPropsF.2.2 E).mp hEF, (hPropsG.2.2 E).mp hEG⟩
  exact_mod_cast (hv ▸ hDeg)

end

end QtSelection.Geometry.MonomialChart.Atlas
