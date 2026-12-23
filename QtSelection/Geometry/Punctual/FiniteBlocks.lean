import QtSelection.Geometry.AffineFamily.Small
import QtSelection.Geometry.CycleForm.PlaneBlocks
import QtSelection.Geometry.CycleForm.SupportConverse

/-!
# Finite decompositions of embedded plane families by their characteristic cycles
-/

noncomputable section

namespace QtSelection.Geometry.CycleForm

open QuadraticChart

variable {K ι : Type*} [Field K] [IsAlgClosed K]

private def planeFamilyChangeLength {n m : ℕ} (F : AffineFamily PlaneVar K n) (h : n = m) :
    AffineFamily PlaneVar K m where
  ideal := F.ideal
  finite_quotient := F.finite_quotient
  projective_quotient := F.projective_quotient
  rankAtStalk_eq p := (F.rankAtStalk_eq p).trans h

private theorem exists_planeFamily_blocks_finset [DecidableEq ι] (T : Finset ι)
    (w : ι → ℕ) (D : ι → Multiset (K × K)) (hCard : ∀ i, (D i).card = w i)
    (hDisj : Pairwise fun i j ↦ Disjoint (D i) (D j))
    (F : AffineFamily PlaneVar K (∑ i ∈ T, w i))
    (hForm : planeFamilyForm F = cyclePolynomial (∑ i ∈ T, D i)) :
    ∃ G : ∀ i : T, AffineFamily PlaneVar K (w i.val),
      (⨅ i, (G i).ideal) = F.ideal ∧ ∀ i, planeFamilyForm (G i) = cyclePolynomial (D i.val) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun i ↦ False.elim (Finset.notMem_empty i.val i.prop), ?_, ?_⟩
    · rw [iInf_of_empty]
      exact (AffineFamily.ideal_eq_top_of_length_zero
        (planeFamilyChangeLength F (Finset.sum_empty (f := w)))).symm
    · exact fun i ↦ False.elim (Finset.notMem_empty i.val i.prop)
  | @insert a T ha ih =>
    let F' := planeFamilyChangeLength F (Finset.sum_insert ha)
    have hRestCard : (∑ i ∈ T, D i).card = ∑ i ∈ T, w i := by
      rw [Multiset.card_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hCard i
    have hRestDisjoint : Disjoint (D a) (∑ i ∈ T, D i) :=
      Multiset.disjoint_finsetSum_right.mpr fun b hb ↦ hDisj (fun hab ↦ ha (hab ▸ hb))
    have hF' : planeFamilyForm F' = cyclePolynomial (D a + ∑ i ∈ T, D i) := by
      exact hForm.trans (congrArg cyclePolynomial (Finset.sum_insert ha))
    obtain ⟨⟨G₀, R⟩, ⟨_, hInf, hG₀, hR⟩, _⟩ :=
      existsUnique_planeFamily_blocks F' (hCard a) hRestCard hRestDisjoint hF'
    obtain ⟨G₁, hInf₁, hG₁⟩ := ih R hR
    let G (i : ↥(insert a T)) : AffineFamily PlaneVar K (w i.val) :=
      if h : i.val = a then planeFamilyChangeLength G₀ (congrArg w h.symm)
      else G₁ ⟨i.val, Finset.mem_of_mem_insert_of_ne i.prop h⟩
    have hHead : (G ⟨a, Finset.mem_insert_self a T⟩).ideal = G₀.ideal := by
      simp [G, planeFamilyChangeLength]
    have hTail (i : T) : (G ⟨i.val, Finset.mem_insert_of_mem i.prop⟩).ideal = (G₁ i).ideal := by
      have hi : i.val ≠ a := fun e ↦ ha (e ▸ i.prop)
      simp only [G, hi]
      rfl
    refine ⟨G, ?_, ?_⟩
    · change _ = F'.ideal
      rw [← hInf, ← hInf₁]
      refine le_antisymm (le_inf ?_ (le_iInf fun i ↦ ?_)) ?_
      · rw [← hHead]
        exact iInf_le _ _
      · rw [← hTail i]
        exact iInf_le _ _
      · refine le_iInf fun i ↦ ?_
        by_cases hi : i.val = a
        · have h : i = ⟨a, Finset.mem_insert_self a T⟩ := Subtype.ext hi
          rw [h, hHead]
          exact inf_le_left
        · let j : T := ⟨i.val, Finset.mem_of_mem_insert_of_ne i.prop hi⟩
          have h : i = ⟨j.val, Finset.mem_insert_of_mem j.prop⟩ := Subtype.ext rfl
          rw [h, hTail j]
          exact inf_le_right.trans (iInf_le _ j)
    · intro i
      by_cases hi : i.val = a
      · have h : i = ⟨a, Finset.mem_insert_self a T⟩ := Subtype.ext hi
        rw [h]
        change planeFamilyForm (G ⟨a, Finset.mem_insert_self a T⟩) = cyclePolynomial (D a)
        simpa [G, planeFamilyChangeLength] using hG₀
      · simp only [G, hi]
        exact hG₁ _

/-- A finite disjoint decomposition of the characteristic cycle splits the
embedded family into blocks of the prescribed ranks, with pairwise comaximal
ideals and those exact characteristic forms. -/
theorem exists_planeFamily_finite_blocks [Fintype ι]
    (w : ι → ℕ) (D : ι → Multiset (K × K)) (hCard : ∀ i, (D i).card = w i)
    (hDisj : Pairwise fun i j ↦ Disjoint (D i) (D j))
    (F : AffineFamily PlaneVar K (∑ i, w i))
    (hForm : planeFamilyForm F = cyclePolynomial (∑ i, D i)) :
    ∃ G : ∀ i, AffineFamily PlaneVar K (w i),
      (⨅ i, (G i).ideal) = F.ideal ∧
      (∀ i, planeFamilyForm (G i) = cyclePolynomial (D i)) ∧
      Pairwise (fun i j ↦ IsCoprime (G i).ideal (G j).ideal) := by
  classical
  obtain ⟨H, hInf, hH⟩ := exists_planeFamily_blocks_finset Finset.univ w D hCard hDisj F hForm
  let G i := H ⟨i, Finset.mem_univ _⟩
  refine ⟨G, ?_, fun i ↦ hH ⟨i, Finset.mem_univ _⟩, ?_⟩
  · rw [← hInf]
    exact le_antisymm (le_iInf fun i ↦ iInf_le _ i.val)
      (le_iInf fun i ↦ iInf_le _ (⟨i, Finset.mem_univ _⟩ : (Finset.univ : Finset ι)))
  · intro i j hij
    exact (MonomialChart.isCoprime_iff_disjoint_cycles (G i).ideal (G j).ideal
      (Module.finBasis K _) (Module.finBasis K _) (hH ⟨i, Finset.mem_univ _⟩)
      (hH ⟨j, Finset.mem_univ _⟩)).mpr (hDisj hij)

omit [IsAlgClosed K] in
/-- The Chinese remainder equivalence of an embedded disjoint decomposition,
as an equivalence of coefficient algebras. -/
def planeFamilyFiniteBlocksAlgEquiv [Fintype ι] {n : ℕ} {w : ι → ℕ}
    (F : AffineFamily PlaneVar K n) (G : ∀ i, AffineFamily PlaneVar K (w i))
    (hInf : (⨅ i, (G i).ideal) = F.ideal)
    (hCop : Pairwise fun i j ↦ IsCoprime (G i).ideal (G j).ideal) :
    (Plane (R := K) ⧸ F.ideal) ≃ₐ[K] ∀ i, Plane (R := K) ⧸ (G i).ideal where
  __ := (Ideal.quotientEquivAlgOfEq K hInf.symm).toRingEquiv.trans
    (Ideal.quotientInfRingEquivPiQuotient (fun i ↦ (G i).ideal) hCop)
  commutes' k := by
    funext i
    rfl

omit [IsAlgClosed K] in
@[simp]
theorem planeFamilyFiniteBlocksAlgEquiv_mk [Fintype ι] {n : ℕ} {w : ι → ℕ}
    (F : AffineFamily PlaneVar K n) (G : ∀ i, AffineFamily PlaneVar K (w i))
    (hInf : (⨅ i, (G i).ideal) = F.ideal)
    (hCop : Pairwise fun i j ↦ IsCoprime (G i).ideal (G j).ideal)
    (p : Plane (R := K)) (i : ι) :
    planeFamilyFiniteBlocksAlgEquiv F G hInf hCop (Ideal.Quotient.mk F.ideal p) i =
      Ideal.Quotient.mk (G i).ideal p := rfl

end QtSelection.Geometry.CycleForm
