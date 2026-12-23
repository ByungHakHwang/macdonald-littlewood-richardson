import QtSelection.LR.Horn.Spectra.SchubertChevalleyFiber
import QtSelection.LR.Horn.Spectra.SchubertHeadIncidenceSpecialization

/-!
# Counting the special one-box Schubert fibre

The same generic triple frames work for every cover. The complementary
row step then gives a finite special four-flag fibre with the sum prescribed
by Pieri. `SchubertChevalleyExactSpecialization.lean` identifies this count
with the generic four-flag count.
-/

noncomputable section

open Set
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private abbrev FrameTuple (m n : ℕ) := Fin m × Fin n × Fin n → ℂ

private theorem degree_oneBoxCover (A B R C : SchubertLabel n p) (hR : R.val = rowShape 1)
    (hD : C.val.card = A.val.card + B.val.card + R.val.card) (M : SchubertOneBoxCover B) :
    C.val.card = A.val.card + M.val.val.card := by
  have hm := M.property.2
  rw [hR, rowShape_card] at hD
  omega

private theorem horizontalStrip_of_single_box {X Y : YoungDiagram} (hXY : X ≤ Y) (hD : Y.card = X.card+1) :
    HorizontalStrip X Y := by
  refine ⟨hXY, fun j ↦ ?_⟩
  have hCol : X.col j ⊆ Y.col j := by
    intro x hx
    obtain ⟨hm, hj⟩ := YoungDiagram.mem_col_iff.mp hx
    exact YoungDiagram.mem_col_iff.mpr ⟨hXY hm, hj⟩
  have hDiff : Y.col j \ X.col j ⊆ Y.cells \ X.cells := by
    intro x hx
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hy, hj⟩ := YoungDiagram.mem_col_iff.mp hm
    exact Finset.mem_sdiff.mpr ⟨hy, fun hx' ↦ hn (YoungDiagram.mem_col_iff.mpr ⟨hx', hj⟩)⟩
  have h := Finset.card_le_card hDiff
  rw [Finset.card_sdiff_of_subset hCol, Finset.card_sdiff_of_subset hXY,
    ← YoungDiagram.colLen_eq_card, ← YoungDiagram.colLen_eq_card] at h
  change Y.colLen j - X.colLen j ≤ Y.card - X.card at h
  omega

private theorem sum_over_oneBoxCovers [Fintype (SchubertLabel n p)] (hp : p ≤ n) (hp₀ : 0 < p) (hq : p < n)
    (A B R C : SchubertLabel n p) (hR : R.val = rowShape 1)
    [Fintype (SchubertOneBoxCover B)] :
    ∑ M : SchubertOneBoxCover B, schubertIntersectionNumber hp A M.val C =
      ∑ M, schubertIntersectionNumber hp B R M * schubertIntersectionNumber hp A M C := by
  classical
  let P (M : SchubertLabel n p) : Prop := B.val ≤ M.val ∧ M.val.card = B.val.card + 1
  have hNum (M : SchubertLabel n p) : schubertIntersectionNumber hp B R M = if P M then 1 else 0 := by
    rw [schubertIntersectionNumber_eq_coefficient_of_row hp hp₀ hq B R M hR, hR, coefficient_rowShape_eq_ite]
    congr 1
    exact propext ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨horizontalStrip_of_single_box h.1 h.2, h.2⟩⟩
  rw [← Finset.sum_subtype (p := P) (Finset.univ.filter P) (by simp) (fun M ↦ schubertIntersectionNumber hp A M C),
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro M _
  rw [hNum]
  by_cases h : P M
  · rw [ite_eq_left h, ite_eq_left h, one_mul]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

private theorem exists_open_oneBoxCover (hp : p ≤ n) (A B R C : SchubertLabel n p)
    (hR : R.val = rowShape 1) (hD : C.val.card = A.val.card + B.val.card + R.val.card)
    (M : SchubertOneBoxCover B) :
    let K := schubertTripleHeadIndices hp A M.val C
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
      Finite (HeadFlagIncidenceFiber K p x) ∧
      Nat.card (HeadFlagIncidenceFiber K p x) = schubertIntersectionNumber hp A M.val C ∧
      (∀ W : HeadFlagIncidenceFiber K p x,
        flagPosition (W.val.map (parameterFrameMatrix x 1).mulVecLin) (coordinateHead n) =
          schubertLabelSlots hp (schubertLabelDual hp M.val)) ∧
      ∀ z : headFlagIncidenceSet K p, z.val.2 = x →
        ∃ U : OpenPartialHomeomorph (headFlagIncidenceSet K p) (FrameTuple 3 n),
          z ∈ U.source ∧ EqOn U (fun w : headFlagIncidenceSet K p ↦ w.val.2) U.source := by
  let K := schubertTripleHeadIndices hp A M.val C
  have hDeg := degree_oneBoxCover A B R C hR hD M
  have hK := card_schubertTripleHeadIndices hp A M.val C
  have hBound := schubertTripleHeadIndices_degree_bound hp A M.val C hDeg
  obtain ⟨f, _, hf, hF⟩ := exists_principal_open_regular_headFlagIncidence_and_reference_degree K hK hp hBound
  obtain ⟨g, hg, hG⟩ := exists_compact_card_eq_headFlagIntersectionNumber K hK hp hBound
  refine ⟨f*g, mul_ne_zero hf hg, fun x hx ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨_, hFin, _, hReg⟩ := hF x hx.1
  obtain ⟨_, _, hCount, hLocal⟩ := hG x hx.2
  refine ⟨hFin, ?_, fun W ↦ (hReg W).2.1 1, hLocal⟩
  exact (Nat.card_congr (headFlagIncidenceFiberEquiv K p x)).symm.trans
    (hCount.trans (headFlagIntersectionNumber_schubertTriple hp A M.val C hDeg))

/-- One principal open of the three retained frames gives simultaneously
the disjoint special fibre count and the cover-specific local inverse charts. -/
theorem exists_principal_open_chevalleySpecialCount [Fintype (SchubertLabel n p)]
    (hp : p ≤ n) (hp₀ : 0 < p) (hq : p < n) (A B R C : SchubertLabel n p) (hR : R.val = rowShape 1)
    (hD : C.val.card = A.val.card + B.val.card + R.val.card) :
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
      (∀ j, (parameterFrameMatrix x j).det ≠ 0) ∧
      (∀ M : SchubertOneBoxCover B,
        let K := schubertTripleHeadIndices hp A M.val C
        (∀ W : HeadFlagIncidenceFiber K p x,
          flagPosition (W.val.map (parameterFrameMatrix x 1).mulVecLin) (coordinateHead n) =
            schubertLabelSlots hp (schubertLabelDual hp M.val)) ∧
        ∀ z : headFlagIncidenceSet K p, z.val.2 = x →
          ∃ U : OpenPartialHomeomorph (headFlagIncidenceSet K p) (FrameTuple 3 n),
            z ∈ U.source ∧ EqOn U (fun w : headFlagIncidenceSet K p ↦ w.val.2) U.source) ∧
      ∀ G : Matrix (Fin n) (Fin n) ℂ, G.det ≠ 0 →
        (coordinateHead n (n-p)).comap G.mulVecLin =
          (flagCoordinateSubspace (schubertLabelSlots hp (schubertLabelDual hp B))ᶜ).comap
            (parameterFrameMatrix x 1).mulVecLin →
        let K := schubertQuadrupleHeadIndices hp A B R C
        let X := CompactIncidenceFiber (headFlagIncidenceSet K p) (insertThirdIncidenceFrame x G)
        Finite X ∧ Nat.card X = ∑ M, schubertIntersectionNumber hp B R M * schubertIntersectionNumber hp A M C := by
  classical
  let _ : Fintype (SchubertOneBoxCover B) := Fintype.ofFinite _
  choose f hf hF using exists_open_oneBoxCover hp A B R C hR hD
  let D := ∏ j : Fin 3, frameDetPolynomial (n := n) j
  have hD0 : D ≠ 0 := by
    intro h
    let x : FrameTuple 3 n := fun (_,i,k) ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i k
    have hEval : MvPolynomial.eval x D = 1 := by
      simp only [D, map_prod, eval_frameDetPolynomial]
      have hMat (j : Fin 3) : parameterFrameMatrix x j = 1 := rfl
      simp [hMat]
    simp [h] at hEval
  refine ⟨D * ∏ M, f M, mul_ne_zero hD0 (Finset.prod_ne_zero_iff.mpr (fun M _ ↦ hf M)), fun x hx ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hx
  have hDet (j : Fin 3) : (parameterFrameMatrix x j).det ≠ 0 := by
    rw [← eval_frameDetPolynomial]
    have hd := hx.1
    change MvPolynomial.eval x (∏ j : Fin 3, frameDetPolynomial (n := n) j) ≠ 0 at hd
    rw [map_prod] at hd
    exact Finset.prod_ne_zero_iff.mp hd j (Finset.mem_univ _)
  have hProd := hx.2
  rw [map_prod] at hProd
  have hData (M : SchubertOneBoxCover B) := hF M x (Finset.prod_ne_zero_iff.mp hProd M (Finset.mem_univ _))
  refine ⟨hDet, fun M ↦ (hData M).2.2, fun G hG hSpecial ↦ ?_⟩
  let K := schubertQuadrupleHeadIndices hp A B R C
  let y := insertThirdIncidenceFrame x G
  let e := (chevalleySpecialFiberEquiv hp hp₀ A B R C hR x G (hDet 1) hG hSpecial (fun M ↦ (hData M).2.2.1)).trans
    (headFlagIncidenceFiberEquiv K p y).symm
  let _ (M : SchubertOneBoxCover B) : Finite (HeadFlagIncidenceFiber (schubertTripleHeadIndices hp A M.val C) p x) :=
    (hData M).1
  refine ⟨Finite.of_equiv _ e, ?_⟩
  rw [← Nat.card_congr e, Nat.card_sigma, ← sum_over_oneBoxCovers hp hp₀ hq A B R C hR]
  exact Finset.sum_congr rfl (fun M _ ↦ (hData M).2.1)

end QtSelection.LR.Horn
