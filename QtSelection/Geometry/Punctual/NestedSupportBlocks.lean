import QtSelection.Geometry.Punctual.FieldSupportBlocks

/-!
# A nested flag split across finitely many support centres
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart CycleForm Representable MvPolynomial

universe u v

private theorem finite_ideal_comparison {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] {I J : ι → Ideal R}
    (h : (⨅ i, J i) ≤ ⨅ i, I i) (hCop : ∀ i j, i ≠ j → IsCoprime (I i) (J j)) (i : ι) :
    J i ≤ I i := by
  classical
  let others := (Finset.univ : Finset ι).erase i
  let J₀ := ⨅ j ∈ others, J j
  have hc : IsCoprime (I i) J₀ := Ideal.isCoprime_biInf (fun j hj ↦
    hCop i j (Finset.ne_of_mem_erase hj).symm)
  obtain ⟨a, ha, b, hb, hab⟩ := hc.exists
  intro x hx
  rw [← mul_one x, ← hab, mul_add]
  refine (I i).add_mem ((I i).mul_mem_left _ ha) ((h.trans (iInf_le _ i)) ?_)
  apply Ideal.mem_iInf.mpr
  intro j
  by_cases e : j = i
  · exact e ▸ (J i).mul_mem_right b hx
  · have hj : j ∈ others := Finset.mem_erase.mpr ⟨e, Finset.mem_univ j⟩
    have hJ : J₀ ≤ J j := iInf_le_of_le j (iInf_le (fun _ : j ∈ others ↦ J j) hj)
    exact (J j).mul_mem_left x (hJ hb)

/-- The embedded ideals of finite families with disjoint cycles are comaximal. -/
theorem planeFamily_isCoprime_of_disjoint_forms {K : Type u} [Field K] [IsAlgClosed K]
    {n m : ℕ} (F : AffineFamily PlaneVar K n) (G : AffineFamily PlaneVar K m)
    {D E : Multiset (K × K)} (hF : planeFamilyForm F = cyclePolynomial D)
    (hG : planeFamilyForm G = cyclePolynomial E) (hDisj : Disjoint D E) :
    IsCoprime F.ideal G.ideal := by
  let b := Module.finBasis K (Plane (R := K) ⧸ F.ideal)
  let e := Module.finBasis K (Plane (R := K) ⧸ G.ideal)
  apply (MonomialChart.isCoprime_iff_disjoint_cycles F.ideal G.ideal b e ?_ ?_).mpr hDisj
  · exact (planeQuotientForm_eq_of_basis F.ideal b).symm.trans hF
  · exact (planeQuotientForm_eq_of_basis G.ideal e).symm.trans hG

/-- A nested pair decomposes into nested pairs supported at common distinct
centres. Zero-length components of the shorter family are allowed. -/
theorem exists_punctualNestedSupportBlocks (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    {ι : Type v} [Fintype ι] (w v : ι → ℕ) (c : ι → K × K) (hc : Function.Injective c)
    (F : AffineFamily PlaneVar K (∑ i, w i)) (G : AffineFamily PlaneVar K (∑ i, v i))
    (hFG : G.ideal ≤ F.ideal)
    (hF : planeFamilyForm F = cyclePolynomial (∑ i, Multiset.replicate (w i) (c i)))
    (hG : planeFamilyForm G = cyclePolynomial (∑ i, Multiset.replicate (v i) (c i))) :
    ∃ (A : ∀ i, AffineFamily PlaneVar K (w i)) (B : ∀ i, AffineFamily PlaneVar K (v i)),
      (⨅ i, (A i).ideal) = F.ideal ∧ (⨅ i, (B i).ideal) = G.ideal ∧
      Pairwise (fun i j ↦ IsCoprime (A i).ideal (A j).ideal) ∧
      Pairwise (fun i j ↦ IsCoprime (B i).ideal (B j).ideal) ∧
      ∀ i, (B i).ideal ≤ (A i).ideal ∧
        planeFamilyForm (A i) = cyclePolynomial (Multiset.replicate (w i) (c i)) ∧
        planeFamilyForm (B i) = cyclePolynomial (Multiset.replicate (v i) (c i)) := by
  obtain ⟨A, hA, hAc, hAv⟩ := exists_punctualBlockFamilies_of_planeFamilyForm K w c hc F hF
  obtain ⟨B, hB, hBc, hBv⟩ := exists_punctualBlockFamilies_of_planeFamilyForm K v c hc G hG
  have hCop (i j : ι) (hij : i ≠ j) : IsCoprime (A i).ideal (B j).ideal := by
    apply planeFamily_isCoprime_of_disjoint_forms (A i) (B j) (hAv i).1 (hBv j).1
    apply Multiset.disjoint_left.mpr
    intro x hx hy
    exact hij (hc ((Multiset.mem_replicate.mp hx).2.symm.trans (Multiset.mem_replicate.mp hy).2))
  have hCom : (⨅ i, (B i).ideal) ≤ ⨅ i, (A i).ideal := hB.trans_le (hFG.trans_eq hA.symm)
  exact ⟨A, B, hA, hB, hAc, hBc, fun i ↦ ⟨finite_ideal_comparison hCom hCop i, (hAv i).1, (hBv i).1⟩⟩

end QtSelection.Geometry.MonomialChart.Atlas
