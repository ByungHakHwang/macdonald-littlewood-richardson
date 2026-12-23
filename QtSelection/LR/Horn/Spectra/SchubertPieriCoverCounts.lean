import QtSelection.LR.Horn.Spectra.SchubertChevalleyExactSpecialization

/-!
# Counts and regularity of the horizontal cover fibres

A common principal open certifies the generic count and the regular
local charts of all terminal horizontal covers. Exact middle positions
make their sets of solutions disjoint.
-/

noncomputable section

open Set
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p d : ℕ}

private abbrev FrameTuple (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ

/-- The rectangular labels occurring in horizontal Pieri degree `d`. -/
abbrev SchubertHorizontalCover (B : SchubertLabel n p) (d : ℕ) :=
  {M : SchubertLabel n p // HorizontalStrip B.val M.val ∧ M.val.card = B.val.card + d}

/-- Pieri multiplicities reduce the convolution to the sum over
horizontal covers with the correct number of boxes. -/
theorem sum_schubertIntersectionNumber_horizontalCover [Fintype (SchubertLabel n p)]
    (hp : p ≤ n) (hp₀ : 0 < p) (hq : p < n) (A B R C : SchubertLabel n p) (hR : R.val = rowShape d)
    [Fintype (SchubertHorizontalCover B d)] :
    ∑ M : SchubertHorizontalCover B d, schubertIntersectionNumber hp A M.val C =
      ∑ M, schubertIntersectionNumber hp B R M * schubertIntersectionNumber hp A M C := by
  classical
  let P (M : SchubertLabel n p) : Prop := HorizontalStrip B.val M.val ∧ M.val.card = B.val.card + d
  have hNum (M : SchubertLabel n p) : schubertIntersectionNumber hp B R M = if P M then 1 else 0 := by
    rw [schubertIntersectionNumber_eq_coefficient_of_row hp hp₀ hq B R M hR, hR, coefficient_rowShape_eq_ite]
  rw [← Finset.sum_subtype (p := P) (Finset.univ.filter P) (by simp) (fun M ↦ schubertIntersectionNumber hp A M C),
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro M _
  rw [hNum]
  change (if P M then schubertIntersectionNumber hp A M C else 0) =
    (if P M then 1 else 0) * schubertIntersectionNumber hp A M C
  by_cases h : P M
  · rw [ite_eq_left h, ite_eq_left h, one_mul]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

private theorem schubertTripleHeadIndices_degree_eq (hp : p ≤ n) (A M C : SchubertLabel n p)
    (hD : C.val.card = A.val.card + M.val.card) :
    p*(n-p) + ∑ j, (pi (schubertTripleHeadIndices hp A M C j)).card =
      Fintype.card (Fin 3) * (p*(n-p)) := by
  rw [Fin.sum_univ_three, Fintype.card_fin]
  change p*(n-p) + ((pi (schubertLabelSlots hp (schubertLabelDual hp A))).card +
      (pi (schubertLabelSlots hp (schubertLabelDual hp M))).card +
      (pi (schubertLabelSlots hp C)).card) = 3 * (p*(n-p))
  simp only [pi_schubertLabelSlots]
  have hA := card_schubertLabel_add_dual hp A
  have hM := card_schubertLabel_add_dual hp M
  omega

private theorem exists_principal_open_cover_data (hp : p ≤ n) (A M C : SchubertLabel n p)
    (hD : C.val.card = A.val.card + M.val.card) :
    let K := schubertTripleHeadIndices hp A M C
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
      Finite (HeadFlagIncidenceFiber K p x) ∧
      Nat.card (HeadFlagIncidenceFiber K p x) = schubertIntersectionNumber hp A M C ∧
      SchubertCoverExactReferenceCertificate hp A M C x ∧
      SchubertCoverStrictDerivativeCertificate hp A M C x := by
  let K := schubertTripleHeadIndices hp A M C
  have hK := card_schubertTripleHeadIndices hp A M C
  have hTop := schubertTripleHeadIndices_degree_eq hp A M C hD
  obtain ⟨f, _, hf, hF⟩ := exists_principal_open_regular_headFlagIncidence_and_reference_degree K hK hp hTop.le
  obtain ⟨g, hg, hG⟩ := exists_card_eq_headFlagIntersectionNumber K hK hp hTop.le
  obtain ⟨l, hl, hL⟩ := exists_principal_open_invertible_strictFDeriv_schubertFrameProjection K hK hp hTop
  refine ⟨f*g*l, mul_ne_zero (mul_ne_zero hf hg) hl, fun x hx ↦ ?_⟩
  simp only [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨_, hFin, _, hExact⟩ := hF x hx.1.1
  refine ⟨hFin, (hG x hx.1.2).2.2.trans (headFlagIntersectionNumber_schubertTriple hp A M C hD), ?_, hL x hx.2⟩
  intro W
  obtain ⟨hDegree, hPositions, _⟩ := hExact W
  have hS : (flagPosition (n := n) W.val (coordinateHead n)).card = p :=
    (card_flagPosition W.val (coordinateHead n) (Module.finrank_fin_fun ℂ)
      (monotone_coordinateHead n) finrank_coordinateHead).trans W.property.1
  exact ⟨eq_terminalCoordinatePosition_of_card_pi_eq _ hS hDegree, hPositions⟩

/-- All terminal triples have their regular enumerative fibres on a
single principal open of the retained frame tuple. -/
theorem exists_principal_open_schubertHorizontalCoverData [Finite (SchubertLabel n p)]
    (hp : p ≤ n) (A B C : SchubertLabel n p) (hD : C.val.card = A.val.card + B.val.card + d) :
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
      (∀ j, (parameterFrameMatrix x j).det ≠ 0) ∧
      ∀ M : SchubertHorizontalCover B d,
        let K := schubertTripleHeadIndices hp A M.val C
        Finite (HeadFlagIncidenceFiber K p x) ∧
        Nat.card (HeadFlagIncidenceFiber K p x) = schubertIntersectionNumber hp A M.val C ∧
        SchubertCoverExactReferenceCertificate hp A M.val C x ∧
        SchubertCoverStrictDerivativeCertificate hp A M.val C x := by
  classical
  let _ : Fintype (SchubertHorizontalCover B d) := Fintype.ofFinite _
  have hEach (M : SchubertHorizontalCover B d) := exists_principal_open_cover_data hp A M.val C
    (by rw [M.property.2, ← Nat.add_assoc, ← hD])
  choose f hf hF using hEach
  let dets := ∏ j : Fin 3, frameDetPolynomial (n := n) j
  have hDets : dets ≠ 0 := by
    intro h
    let x : FrameTuple n := fun (_,i,k) ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i k
    have hEval : MvPolynomial.eval x dets = 1 := by
      simp only [dets, map_prod, eval_frameDetPolynomial]
      have hMat (j : Fin 3) : parameterFrameMatrix x j = 1 := rfl
      simp [hMat]
    simp [h] at hEval
  refine ⟨dets * ∏ M, f M, mul_ne_zero hDets (Finset.prod_ne_zero_iff.mpr (fun M _ ↦ hf M)), fun x hx ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hx
  refine ⟨?_, fun M ↦ hF M x (Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using hx.2) M (Finset.mem_univ M))⟩
  intro j
  have h := hx.1
  simp only [dets, map_prod, eval_frameDetPolynomial] at h
  exact Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ j)

end QtSelection.LR.Horn
