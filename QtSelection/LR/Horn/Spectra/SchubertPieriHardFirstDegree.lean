import QtSelection.LR.Horn.Spectra.SchubertPieriHardFirstSupport
import QtSelection.LR.Horn.Spectra.SchubertPieriWordDegree
import QtSelection.LR.Horn.Spectra.SchubertPieriPivotGaps

/-!
# Degree and pivot gaps of a hard first Pieri branch

Moving only the greatest tail pivot past the omitted rows uses one
degree per crossed row. Under reversal those rows are precisely the
gap coordinates of the horizontal pivot chart.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p : ℕ}

theorem strictAnti_pieriHardFirstWord (b : Fin p → Fin n) (z : Fin p)
    (hz : z.val = 0) (q : ℕ) (hFit : (b z).val + q + 1 < n) (hb : StrictAnti b) :
    StrictAnti (pieriHardFirstWord b z q hFit) := by
  have hInter : PieriInterlacing (Fin.val ∘ b) (Fin.val ∘ b) :=
    ⟨fun _ ↦ le_rfl, fun _ _ hij ↦ hb hij⟩
  exact fun _ _ hij ↦ (pieriInterlacing_hardFirstWord b b z hz q hFit hInter).1.strictAnti hij

theorem sum_displacement_pieriHardFirstWord (b : Fin p → Fin n) (z : Fin p) (q : ℕ)
    (hFit : (b z).val + q + 1 < n) :
    ∑ i, ((pieriHardFirstWord b z q hFit i).val - (b i).val) = q + 1 := by
  rw [Finset.sum_eq_single z]
  · rw [pieriHardFirstWord_self]
    omega
  · intro i _ hi
    rw [pieriHardFirstWord_of_ne b q hFit hi, Nat.sub_self]
  · simp

/-- The strengthened first step loses exactly one degree for each
omitted row, together with the ordinary successor degree. -/
theorem card_pi_pieriHardFirstWord_add (b : Fin p → Fin n) (z : Fin p)
    (hz : z.val = 0) (q : ℕ) (hFit : (b z).val + q + 1 < n) (hb : StrictAnti b) :
    (pi (pieriWordHeadPositions (pieriHardFirstWord b z q hFit))).card + (q+1) =
      (pi (pieriWordHeadPositions b)).card := by
  rw [← sum_displacement_pieriHardFirstWord b z q hFit]
  exact card_pi_pieriWordHeadPositions_add_displacement b _ hb
    (strictAnti_pieriHardFirstWord b z hz q hFit hb) (le_pieriHardFirstWord b z q hFit)

/-- Changing the distinguished middle positions to the hard first word
subtracts exactly the hard displacement from the full frame dimension. -/
theorem card_schubertFrameVariable_hardFirstWord_add (S : Finset (Fin n))
    (K : Fin 3 → Finset (Fin n)) (hK : ∀ t, (K t).card = p)
    (b : Fin p → Fin n) (hb : StrictAnti b) (hB : K 1 = pieriWordHeadPositions b)
    (z : Fin p) (hz : z.val = 0) (q : ℕ) (hFit : (b z).val + q + 1 < n) :
    Fintype.card (SchubertFrameVariable S
      (Function.update K 1 (pieriWordHeadPositions (pieriHardFirstWord b z q hFit)))) + (q+1) =
      Fintype.card (SchubertFrameVariable S K) := by
  let D := pieriWordHeadPositions (pieriHardFirstWord b z q hFit)
  have hD : D.card = p := card_pieriWordHeadPositions _ (strictAnti_pieriHardFirstWord b z hz q hFit hb)
  have hMiddle : (pi D).card + (q+1) = (pi (K 1)).card := by
    rw [hB]
    exact card_pi_pieriHardFirstWord_add b z hz q hFit hb
  have h₀ : (0 : Fin 3) ≠ 1 := by decide
  have h₂ : (2 : Fin 3) ≠ 1 := by decide
  change Fintype.card (SchubertFrameVariable S (Function.update K 1 D)) + (q+1) = _
  simp only [card_schubertFrameVariable, Fin.sum_univ_three, Function.update_self,
    Function.update_of_ne h₀, Function.update_of_ne h₂, Finset.card_compl, Fintype.card_fin, hK, hD]
  omega

/-- A parent frame chart of the relative degree becomes a top-degree
ordinary chart on the hard first branch. -/
theorem card_schubertFrameVariable_hardFirstWord_eq (S : Finset (Fin n))
    (K : Fin 3 → Finset (Fin n)) (hK : ∀ t, (K t).card = p)
    (b : Fin p → Fin n) (hb : StrictAnti b) (hB : K 1 = pieriWordHeadPositions b)
    (z : Fin p) (hz : z.val = 0) (q : ℕ) (hFit : (b z).val + q + 1 < n)
    (hDegree : Fintype.card (SchubertFrameVariable S K) = Fintype.card (Fin 3 × Fin n × Fin n) + (q+1)) :
    Fintype.card (SchubertFrameVariable S
      (Function.update K 1 (pieriWordHeadPositions (pieriHardFirstWord b z q hFit)))) =
      Fintype.card (Fin 3 × Fin n × Fin n) := by
  have h := card_schubertFrameVariable_hardFirstWord_add S K hK b hb hB z hz q hFit
  omega

theorem card_update_hardFirstWord (K : Fin 3 → Finset (Fin n)) (hK : ∀ t, (K t).card = p)
    (b : Fin p → Fin n) (hb : StrictAnti b) (z : Fin p) (hz : z.val = 0) (q : ℕ)
    (hFit : (b z).val + q + 1 < n) (i : Fin 3) :
    (Function.update K 1 (pieriWordHeadPositions (pieriHardFirstWord b z q hFit)) i).card = p := by
  by_cases hi : i = 1
  · subst i
    rw [Function.update_self]
    exact card_pieriWordHeadPositions _ (strictAnti_pieriHardFirstWord b z hz q hFit hb)
  · rw [Function.update_of_ne hi]
    exact hK i

/-- The ordinary three-frame incidence on the hard branch is top
degree whenever the parent has the relative successor degree. -/
theorem pieriHardFirstWord_topDegree (K : Fin 3 → Finset (Fin n)) (hK : ∀ i, (K i).card = p) (hp : p ≤ n)
    (b : Fin p → Fin n) (hb : StrictAnti b) (hB : K 1 = pieriWordHeadPositions b)
    (z : Fin p) (hz : z.val = 0) (q : ℕ) (hFit : (b z).val + q + 1 < n)
    (hDegree : Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) K) =
      Fintype.card (Fin 3 × Fin n × Fin n) + (q+1)) :
    let T := Function.update K 1 (pieriWordHeadPositions (pieriHardFirstWord b z q hFit))
    p*(n-p) + ∑ i, (pi (T i)).card = Fintype.card (Fin 3) * (p*(n-p)) := by
  let T := Function.update K 1 (pieriWordHeadPositions (pieriHardFirstWord b z q hFit))
  have hT : ∀ i, (T i).card = p := card_update_hardFirstWord K hK b hb z hz q hFit
  have hVar : Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) T) =
      Fintype.card (Fin 3 × Fin n × Fin n) :=
    card_schubertFrameVariable_hardFirstWord_eq _ K hK b hb hB z hz q hFit hDegree
  have hSub := Nat.add_sub_of_le (Nat.mul_le_mul hp (Nat.sub_le n p) :
    p*(n-p) ≤ n*n)
  simp only [card_schubertFrameVariable, card_terminalSchubertReference hp, card_pi_terminalSchubertReference hp,
    Finset.card_compl, Fintype.card_prod, Fintype.card_fin, hT, Fin.sum_univ_three, mul_comm (n-p) p] at hVar
  change p*(n-p) + ∑ i, (pi (T i)).card = _
  simp only [Fintype.card_fin, Fin.sum_univ_three]
  omega

/-- The parent and hard reversed words are separated slots for the
horizontal multi-frame chart. -/
theorem pieriHardFirstWord_headGapBounds (b : Fin p → Fin n) (z : Fin p)
    (hz : z.val = 0) (q : ℕ) (hFit : (b z).val + q + 1 < n) (hb : StrictAnti b) :
    (∀ i, (pieriHardFirstWord b z q hFit i).rev ≤ (b i).rev) ∧
      ∀ i j, i < j → (b i).rev < (pieriHardFirstWord b z q hFit j).rev := by
  refine ⟨fun i ↦ Fin.rev_le_rev.mpr (le_pieriHardFirstWord b z q hFit i), ?_⟩
  intro i j hij
  have hj : j ≠ z := by
    intro h
    have hi : i.val < j.val := hij
    rw [h,hz] at hi
    exact (Nat.not_lt_zero _) hi
  rw [pieriHardFirstWord_of_ne b q hFit hj]
  exact Fin.rev_lt_rev.mpr (hb hij)

/-- Gap entry (k) is the reversed row at offset (k) from the old
greatest tail pivot. -/
def pieriHardFirstGapRow (b : Fin p → Fin n) (z : Fin p) (q : ℕ)
    (hFit : (b z).val + q + 1 < n) (k : Fin (q+1)) : Fin n :=
  (⟨(b z).val+k.val, (Nat.add_lt_add_left k.isLt _).trans hFit⟩ : Fin n).rev

@[simp] theorem rev_val_pieriHardFirstGapRow (b : Fin p → Fin n) (z : Fin p) (q : ℕ)
    (hFit : (b z).val + q + 1 < n) (k : Fin (q+1)) :
    (pieriHardFirstGapRow b z q hFit k).rev.val = (b z).val+k.val := by
  simp [pieriHardFirstGapRow]

private theorem hardFirstGapRow_memGap (b : Fin p → Fin n) (z : Fin p) (q : ℕ)
    (hFit : (b z).val + q + 1 < n) (k : Fin (q+1)) :
    (pieriHardFirstWord b z q hFit z).rev < pieriHardFirstGapRow b z q hFit k ∧
      pieriHardFirstGapRow b z q hFit k ≤ (b z).rev := by
  have hk := k.isLt
  simp only [pieriHardFirstGapRow, Fin.rev_lt_rev, Fin.rev_le_rev]
  change (b z).val+k.val < (pieriHardFirstWord b z q hFit z).val ∧ (b z).val ≤ (b z).val+k.val
  rw [pieriHardFirstWord_self]
  omega

/-- All hard first gap coordinates occur in the first column and their
rows are the reversed positions from the old pivot through the omitted
interval. -/
def pieriHardFirstGapEquiv (b : Fin p → Fin n) (z : Fin p) (q : ℕ)
    (hFit : (b z).val + q + 1 < n) :
    Fin (q+1) ≃ PieriPivotGap (fun i ↦ (b i).rev) (fun i ↦ (pieriHardFirstWord b z q hFit i).rev) := by
  refine Equiv.ofBijective (fun k ↦ ⟨(z,pieriHardFirstGapRow b z q hFit k),hardFirstGapRow_memGap b z q hFit k⟩)
    ⟨?_,?_⟩
  · intro i j h
    have h' := congrArg (fun u : PieriPivotGap (fun i ↦ (b i).rev)
      (fun i ↦ (pieriHardFirstWord b z q hFit i).rev) ↦ u.val.2.rev.val) h
    simp only [rev_val_pieriHardFirstGapRow] at h'
    exact Fin.ext (Nat.add_left_cancel h')
  · intro u
    have hu : u.val.1 = z := by
      by_contra hne
      have h := u.property
      change (pieriHardFirstWord b z q hFit u.val.1).rev < u.val.2 ∧ u.val.2 ≤ (b u.val.1).rev at h
      rw [pieriHardFirstWord_of_ne b q hFit hne] at h
      exact (not_lt_of_ge h.2) h.1
    have hp := u.property
    change (pieriHardFirstWord b z q hFit u.val.1).rev < u.val.2 ∧ u.val.2 ≤ (b u.val.1).rev at hp
    rw [hu] at hp
    obtain ⟨hl, hr⟩ := hp
    have hlo : b z ≤ u.val.2.rev :=
      Fin.rev_le_rev.mp (by simpa only [Fin.rev_rev] using hr)
    have hup : u.val.2.rev < pieriHardFirstWord b z q hFit z :=
      Fin.rev_lt_rev.mp (by simpa only [Fin.rev_rev] using hl)
    have hlo' : (b z).val ≤ u.val.2.rev.val := hlo
    have hup' : u.val.2.rev.val < (b z).val + q+1 := by
      change u.val.2.rev.val < (pieriHardFirstWord b z q hFit z).val at hup
      rwa [pieriHardFirstWord_self] at hup
    let k : Fin (q+1) := ⟨u.val.2.rev.val-(b z).val, by omega⟩
    refine ⟨k, Subtype.ext (Prod.ext hu.symm ?_)⟩
    apply Fin.rev_injective
    apply Fin.ext
    rw [rev_val_pieriHardFirstGapRow]
    exact Nat.add_sub_of_le hlo'

@[simp] theorem pieriHardFirstGapEquiv_slot (b : Fin p → Fin n) (z : Fin p) (q : ℕ)
    (hFit : (b z).val + q + 1 < n) (k : Fin (q+1)) :
    (pieriHardFirstGapEquiv b z q hFit k).val.1 = z := rfl

@[simp] theorem pieriHardFirstGapEquiv_row (b : Fin p → Fin n) (z : Fin p) (q : ℕ)
    (hFit : (b z).val + q + 1 < n) (k : Fin (q+1)) :
    (pieriHardFirstGapEquiv b z q hFit k).val.2 = pieriHardFirstGapRow b z q hFit k := rfl

end QtSelection.LR.Horn
