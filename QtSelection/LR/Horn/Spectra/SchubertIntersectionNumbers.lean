import QtSelection.LR.Horn.Spectra.SchubertHornGenericCount
import QtSelection.LR.Horn.Spectra.SchubertRowPieriCount

/-!
# Schubert intersection numbers in a rectangle

The structure constants are defined by the finite generic fibres of the
geometric incidence. The horizontal Pieri computation determines their
values when the second input is a row.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p q : ℕ}

/-- Diagrams fitting the rectangle indexing `p`-planes in dimension `n`. -/
abbrev SchubertLabel (n p : ℕ) :=
  {D : YoungDiagram // D.colLen 0 ≤ p ∧ D.rowLen 0 ≤ n - p}

/-- The rectangle of labels is finite. -/
@[instance_reducible] def schubertLabelFintype (hp : p ≤ n) : Fintype (SchubertLabel n p) :=
  Fintype.ofEquiv _ (piRectangleEquiv hp)

private def labelSplit (hp : p ≤ n) (A : SchubertLabel n p) : Fin p ⊕ Fin (n-p) ≃ Fin n :=
  let I := (piRectangleEquiv hp).symm A
  orderedSplit I.val p (n-p) I.property (by simp [Finset.card_compl, I.property])

private theorem strictMono_labelSplit (hp : p ≤ n) (A : SchubertLabel n p) :
    StrictMono (fun i ↦ labelSplit hp A (.inl i)) :=
  strictMono_orderedSplit_inl _ _ _

private theorem pi_selectedSpectralSlots_labelSplit (hp : p ≤ n) (A : SchubertLabel n p) :
    pi (selectedSpectralSlots (labelSplit hp A)) = A.val := by
  rw [labelSplit, selectedSpectralSlots_orderedSplit]
  exact congrArg Subtype.val ((piRectangleEquiv hp).apply_symm_apply A)

private theorem splitMatrixFlagPlanes_eq_of_inl_eq
    {eA eB eC eA' eB' eC' : Fin p ⊕ Fin q ≃ Fin n}
    (hA : (fun i ↦ eA (.inl i)) = (fun i ↦ eA' (.inl i)))
    (hB : (fun i ↦ eB (.inl i)) = (fun i ↦ eB' (.inl i)))
    (hC : (fun i ↦ eC (.inl i)) = (fun i ↦ eC' (.inl i)))
    (x : Fin 3 × Fin n × Fin n → ℂ) :
    splitMatrixFlagPlanes eA eB eC x = splitMatrixFlagPlanes eA' eB' eC' x := by
  have hSteps : splitCoordinateFlagSteps eA eB eC = splitCoordinateFlagSteps eA' eB' eC' := by
    funext j i
    fin_cases j <;>
      simp [splitCoordinateFlagSteps, congrFun hA i, congrFun hB i, congrFun hC i]
  let planes (steps : Fin 3 → Fin p → Finset (Fin n)) : Set (Submodule ℂ (Fin n → ℂ)) :=
    {W | Module.finrank ℂ W = p ∧ ∀ (j : Fin 3) (i : Fin p),
      splitCoordinateFlagDimensions p j i ≤ Module.finrank ℂ
        ↥(W ⊓ matrixFlagKernel (steps j i) (schubertFrameMatrix x j))}
  change planes (splitCoordinateFlagSteps eA eB eC) = planes (splitCoordinateFlagSteps eA' eB' eC')
  exact congrArg planes hSteps

private theorem labelSplit_inl_of_selectedSpectralSlots (hp : p ≤ n)
    (e : Fin p ⊕ Fin (n-p) ≃ Fin n) (he : StrictMono fun i ↦ e (.inl i)) :
    (fun i ↦ labelSplit hp (piRectangleEquiv hp
      ⟨selectedSpectralSlots e, card_selectedSpectralSlots e⟩) (.inl i)) = fun i ↦ e (.inl i) := by
  rw [split_inl_eq_orderEmb e he]
  funext i
  simp [labelSplit]

private theorem exists_count_labelSplits (hp : p ≤ n) (A B C : SchubertLabel n p)
    (hD : C.val.card = A.val.card + B.val.card) :
    ∃ (m : ℕ) (f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ), f ≠ 0 ∧
      ∀ x, MvPolynomial.eval x f ≠ 0 →
        Finite (splitMatrixFlagPlanes (labelSplit hp A) (labelSplit hp B) (labelSplit hp C) x) ∧
          Nat.card (splitMatrixFlagPlanes (labelSplit hp A) (labelSplit hp B) (labelSplit hp C) x) = m := by
  obtain ⟨f, m, hf, hF⟩ := exists_principal_open_const_card_splitMatrixFlagPlanes
    (labelSplit hp A) (labelSplit hp B) (labelSplit hp C)
    (strictMono_labelSplit hp A) (strictMono_labelSplit hp B) (strictMono_labelSplit hp C)
    (by simpa only [pi_selectedSpectralSlots_labelSplit] using hD)
  exact ⟨m, f, hf, hF⟩

/-- The actual generic Schubert plane count for three labels of the expected
degree, extended by zero away from that degree. -/
def schubertIntersectionNumber (hp : p ≤ n) (A B C : SchubertLabel n p) : ℕ :=
  if hD : C.val.card = A.val.card + B.val.card then
    Classical.choose (exists_count_labelSplits hp A B C hD)
  else 0

theorem schubertIntersectionNumber_eq_zero_of_card_ne (hp : p ≤ n) (A B C : SchubertLabel n p)
    (hD : C.val.card ≠ A.val.card + B.val.card) : schubertIntersectionNumber hp A B C = 0 :=
  dite_eq_right hD

private theorem exists_card_eq_schubertIntersectionNumber_labelSplits (hp : p ≤ n)
    (A B C : SchubertLabel n p) (hD : C.val.card = A.val.card + B.val.card) :
    ∃ (f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ), f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
      Finite (splitMatrixFlagPlanes (labelSplit hp A) (labelSplit hp B) (labelSplit hp C) x) ∧
        Nat.card (splitMatrixFlagPlanes (labelSplit hp A) (labelSplit hp B) (labelSplit hp C) x) =
          schubertIntersectionNumber hp A B C := by
  rw [schubertIntersectionNumber, dite_eq_left hD]
  exact Classical.choose_spec (exists_count_labelSplits hp A B C hD)

/-- Any ordered choice of the three inverse frames has the same finite
generic count determined by the three diagrams. -/
theorem exists_card_eq_schubertIntersectionNumber (hp : p ≤ n)
    (eA eB eC : Fin p ⊕ Fin q ≃ Fin n)
    (hA : StrictMono fun i ↦ eA (.inl i)) (hB : StrictMono fun i ↦ eB (.inl i))
    (hC : StrictMono fun i ↦ eC (.inl i))
    (hD : (pi (selectedSpectralSlots eC)).card =
      (pi (selectedSpectralSlots eA)).card + (pi (selectedSpectralSlots eB)).card) :
    ∃ (f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ), f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
      Finite (splitMatrixFlagPlanes eA eB eC x) ∧
        Nat.card (splitMatrixFlagPlanes eA eB eC x) = schubertIntersectionNumber hp
          (piRectangleEquiv hp ⟨_, card_selectedSpectralSlots eA⟩)
          (piRectangleEquiv hp ⟨_, card_selectedSpectralSlots eB⟩)
          (piRectangleEquiv hp ⟨_, card_selectedSpectralSlots eC⟩) := by
  have hDim : p+q = n := by simpa using Fintype.card_congr eA
  have hq : q = n-p := by omega
  subst q
  obtain ⟨f, hf, hF⟩ := exists_card_eq_schubertIntersectionNumber_labelSplits hp
    (piRectangleEquiv hp ⟨_, card_selectedSpectralSlots eA⟩)
    (piRectangleEquiv hp ⟨_, card_selectedSpectralSlots eB⟩)
    (piRectangleEquiv hp ⟨_, card_selectedSpectralSlots eC⟩) hD
  refine ⟨f, hf, fun x hx ↦ ?_⟩
  have heq := splitMatrixFlagPlanes_eq_of_inl_eq (labelSplit_inl_of_selectedSpectralSlots hp eA hA)
    (labelSplit_inl_of_selectedSpectralSlots hp eB hB) (labelSplit_inl_of_selectedSpectralSlots hp eC hC) x
  simpa only [heq] using hF x hx

/-- The actual intersection number agrees with the LR coefficient when
the second argument is one row. -/
theorem schubertIntersectionNumber_eq_coefficient_of_row (hp : p ≤ n) (hp₀ : 0 < p)
    (hq : p < n) (A B C : SchubertLabel n p) {d : ℕ} (hB : B.val = rowShape d) :
    schubertIntersectionNumber hp A B C = coefficient A.val B.val C.val := by
  by_cases hD : C.val.card = A.val.card + B.val.card
  · obtain ⟨f, hf, hF⟩ := exists_card_eq_schubertIntersectionNumber_labelSplits hp A B C hD
    obtain ⟨g, hg, hG⟩ := exists_principal_open_card_row_pieri_incidence
      (labelSplit hp A) (labelSplit hp B) (labelSplit hp C) hp₀ (by omega)
      (strictMono_labelSplit hp A) (strictMono_labelSplit hp B) (strictMono_labelSplit hp C)
      (by simpa only [pi_selectedSpectralSlots_labelSplit] using hB)
      (by simpa only [pi_selectedSpectralSlots_labelSplit, hB, rowShape_card] using hD)
    obtain ⟨x, hx⟩ := (dense_eval_ne_zero (mul_ne_zero hf hg)).nonempty
    change MvPolynomial.eval x (f*g) ≠ 0 at hx
    rw [map_mul, mul_ne_zero_iff] at hx
    rw [← (hF x hx.1).2]
    have hCount := hG x hx.2
    change Nat.card (splitMatrixFlagPlanes (labelSplit hp A) (labelSplit hp B) (labelSplit hp C) x) = _ at hCount
    simpa only [pi_selectedSpectralSlots_labelSplit] using hCount
  · rw [schubertIntersectionNumber_eq_zero_of_card_ne hp A B C hD, coefficient_eq_zero_of_card_ne hD]

/-- Equality of the actual and tableau constants on all proper rectangles
implies the generic top-degree intersection formula. -/
theorem topDegreeSchubertIntersectionFormula_of_numbers
    (h : ∀ {p : ℕ} (_ : 0 < p) (hq : p < n) (A B C : SchubertLabel n p),
      schubertIntersectionNumber hq.le A B C = coefficient A.val B.val C.val) :
    TopDegreeSchubertIntersectionFormula n := by
  intro p q eA eB eC hp₀ hq₀ hA hB hC hD
  have hDim : p+q = n := by simpa using Fintype.card_congr eA
  have hq : p < n := by omega
  obtain ⟨f, hf, hF⟩ := exists_card_eq_schubertIntersectionNumber hq.le eA eB eC hA hB hC hD
  exact ⟨f, hf, fun x hx ↦ (hF x hx).2.trans (h hp₀ hq _ _ _)⟩

end QtSelection.LR.Horn
