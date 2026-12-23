import QtSelection.Geometry.Punctual.SupportFieldDescent
import QtSelection.Geometry.Punctual.FieldSupportBlocks
import QtSelection.Geometry.Punctual.FiniteParameterFamily
import QtSelection.Geometry.SupportPattern

/-!
# Fields of definition of plane families supported on a coordinate axis
-/

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart CycleForm OrderedSupport Punctual

universe u

noncomputable section

variable {K L ι : Type u} [Field K] [Infinite K] [Field L] [CharZero L] [IsAlgClosed L]
variable [Algebra K L] [Fintype ι]

/-- The distinct points on a coordinate axis contribute one parameter each.
A block of positive length contributes at most its length minus one further
parameters. Consequently the plane family descends with budget its length. -/
theorem exists_axisSupport_fieldOfDefinition (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    (c : ι → L × L) (hc : Function.Injective c)
    (axis : Bool) (hAxis : ∀ i, (if axis then (c i).2 else (c i).1) = 0)
    (F : AffineFamily PlaneVar L (∑ i, w i))
    (hF : planeFamilyForm F = cyclePolynomial (∑ i, Multiset.replicate (w i) (c i))) :
    ∃ E : IntermediateField K L, Algebra.trdeg K E ≤ (∑ i, w i : ℕ) ∧ F.IsDefinedOver E := by
  classical
  obtain ⟨G, hI, hC, hForm⟩ := exists_punctualBlockFamilies_of_planeFamilyForm L w c hc F hF
  choose A hA hDim f hField using fun i ↦
    exists_punctualCentre_parameterRing (K := K) (G i) (c i) (hForm i).1
  let free (i : ι) : L := if axis then (c i).1 else (c i).2
  let R : Option ι → CommAlgCat.{u} K
    | none => CommAlgCat.of K (MvPolynomial ι K)
    | some i => A i
  let g : ∀ j, R j →ₐ[K] L
    | none => MvPolynomial.aeval free
    | some i => f i
  let b : Option ι → ℕ
    | none => Fintype.card ι
    | some i => w i - 1
  let hType : ∀ j, Algebra.FiniteType K (R j) := by
    rintro (_ | i)
    · change Algebra.FiniteType K (MvPolynomial ι K)
      infer_instance
    · exact hA i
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
  have hBudget : Algebra.trdeg K E ≤ (∑ i, w i : ℕ) := by
    have h := trdeg_adjoin_iUnion_finiteType_evaluations_le Finset.univ b g (fun j _ ↦ hB j)
    change Algebra.trdeg K E ≤ (∑ j, b j : ℕ) at h
    rw [Fintype.sum_option] at h
    change Algebra.trdeg K E ≤ (Fintype.card ι + ∑ i, (w i - 1) : ℕ) at h
    have hs : Fintype.card ι + ∑ i, (w i - 1) = ∑ i, w i := calc
      _ = (∑ _ : ι, 1) + ∑ i, (w i - 1) := by simp
      _ = ∑ i, (1 + (w i - 1)) := Finset.sum_add_distrib.symm
      _ = _ := Finset.sum_congr rfl (fun i _ ↦ by have := hw i; omega)
    rwa [hs] at h
  have hCentre (i : ι) : (c i).1 ∈ E ∧ (c i).2 ∈ E := by
    have hFree := hRange none ⟨MvPolynomial.X i, rfl⟩
    change MvPolynomial.aeval free (MvPolynomial.X i) ∈ E at hFree
    rw [MvPolynomial.aeval_X] at hFree
    cases axis with
    | false => exact ⟨by rw [show (c i).1 = 0 from hAxis i]; exact E.zero_mem, hFree⟩
    | true => exact ⟨hFree, by rw [show (c i).2 = 0 from hAxis i]; exact E.zero_mem⟩
  have hEq : AffineFamily.finiteDisjointUnion G hC = F := AffineFamily.ext hI
  refine ⟨E, hBudget, ?_⟩
  rw [← hEq]
  exact AffineFamily.finiteDisjointUnion_isDefinedOver G hC E fun i ↦
    hField i E (hRange (some i)) (hCentre i).1 (hCentre i).2

/-- A family whose ordered support is on a coordinate axis descends with
transcendence degree at most its length. -/
theorem exists_axisOrderedSupport_fieldOfDefinition {n : ℕ}
    (F : AffineFamily PlaneVar L n) (p : OrderedLabel.{u} n → L × L)
    (hF : planeFamilyForm F = orderedPointForm p)
    (axis : Bool) (hAxis : ∀ i, (if axis then (p i).2 else (p i).1) = 0) :
    ∃ E : IntermediateField K L, Algebra.trdeg K E ≤ n ∧ F.IsDefinedOver E := by
  classical
  let q : OrderedLabel.{u} 0 → L × L := fun i ↦ Fin.elim0 i.down
  let w := orderedLeftMultiplicity p q
  let c (i : OrderedCenters p q) := i.val
  have hq : orderedCycle q = 0 := by
    simp [orderedCycle, q]
  have hMem (i : OrderedCenters p q) : c i ∈ orderedCycle p := by
    have h := Multiset.mem_toFinset.mp i.property
    let x := c i
    change x ∈ orderedCycle p + orderedCycle q at h
    change x ∈ orderedCycle p
    rwa [hq, add_zero] at h
  have hw (i : OrderedCenters p q) : 0 < w i := Multiset.count_pos.mpr (hMem i)
  have hAxis' (i : OrderedCenters p q) : (if axis then (c i).2 else (c i).1) = 0 := by
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp (show c i ∈ Finset.univ.val.map p from hMem i)
    rw [← hj]
    exact hAxis j
  have hLen : (∑ i, w i) = n := sum_orderedLeftMultiplicity p q
  have hTransfer {a b : ℕ} (e : a = b) (G : AffineFamily PlaneVar L a) :
      planeFamilyForm (e ▸ G : AffineFamily PlaneVar L b) = planeFamilyForm G ∧
        ∀ E : IntermediateField K L, (e ▸ G : AffineFamily PlaneVar L b).IsDefinedOver E ↔
          G.IsDefinedOver E := by
    subst b
    exact ⟨rfl, fun _ ↦ Iff.rfl⟩
  let F' : AffineFamily PlaneVar L (∑ i, w i) := hLen.symm ▸ F
  have hForm : planeFamilyForm F' = cyclePolynomial (∑ i, Multiset.replicate (w i) (c i)) := by
    rw [(hTransfer hLen.symm F).1, hF, orderedPointForm]
    exact congrArg cyclePolynomial (orderedCycle_eq_sum_replicate_left p q)
  obtain ⟨E, hDegree, hDefined⟩ :=
    exists_axisSupport_fieldOfDefinition (K := K) w hw c Subtype.val_injective axis hAxis' F' hForm
  exact ⟨E, hLen ▸ hDegree, ((hTransfer hLen.symm F).2 E).mp hDefined⟩

end

end QtSelection.Geometry.MonomialChart.Atlas
