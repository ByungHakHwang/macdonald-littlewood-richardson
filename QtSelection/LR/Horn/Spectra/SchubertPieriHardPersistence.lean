import QtSelection.LR.Horn.Spectra.SchubertPieriStageFiberPartition
import QtSelection.LR.Horn.Spectra.SchubertPieriBranchIndexing
import QtSelection.LR.Horn.Spectra.SchubertPieriHardFirstSupport

/-!
# Persistence of a hard first-pivot branch

Once the first changed pivot is at index zero it has one successor.
If the omitted interval starts at that pivot, deleting its first row
as the pivot advances preserves the relative incidence exactly.
-/

noncomputable section

open Set
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- The first-pivot branch can advance only at the first position. -/
def firstPieriStageSuccessor (a b : Fin p → Fin n) (z : Fin p) (hz : z.val = 0)
    (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b)) (hBound : (b z).val+1 < n) :
    PieriStageSuccessor a b z := by
  let c := Function.update b z (⟨(b z).val+1,hBound⟩ : Fin n)
  have hInc : Fin.val ∘ c = pieriIncrement (Fin.val ∘ b) z := by
    funext i
    by_cases hi : i = z
    · subst i
      simp [c,pieriIncrement]
    · simp [c,pieriIncrement,hi]
  have hNone (i : Fin p) (hi : i < z) : False := by
    have h := (show i.val < z.val from hi)
    omega
  refine ⟨(c,z),le_rfl,hInc,?_⟩
  rw [hInc]
  exact ⟨(pieriInterlacing_increment_iff hInter z).mpr (fun i hi ↦ (hNone i hi).elim),
    firstPieriChange_increment hInter (fun i hi ↦ (hNone i hi).elim)⟩

theorem pieriStageSuccessor_eq_first (a b : Fin p → Fin n) (z : Fin p) (hz : z.val = 0)
    (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b)) (hBound : (b z).val+1 < n)
    (s : PieriStageSuccessor a b z) :
    s = firstPieriStageSuccessor a b z hz hInter hBound := by
  let c := firstPieriStageSuccessor a b z hz hInter hBound
  have hIndex : s.val.2 = z := by
    apply Fin.ext
    omega
  have hWords : Fin.val ∘ s.val.1 = Fin.val ∘ c.val.1 := by
    rw [s.property.2.1, hIndex, c.property.2.1]
    rfl
  exact Subtype.ext (Prod.ext (funext fun i ↦ Fin.ext (congrFun hWords i)) hIndex)

/-- The first-pivot chain has no successor past the ambient endpoint. -/
theorem isEmpty_pieriStageSuccessor_first_of_bound_le (a b : Fin p → Fin n) (z : Fin p)
    (hz : z.val = 0) (hBound : n ≤ (b z).val+1) : IsEmpty (PieriStageSuccessor a b z) := by
  refine ⟨fun s ↦ ?_⟩
  have hIndex : s.val.2 = z := by
    apply Fin.ext
    omega
  have h := congrFun s.property.2.1 z
  simp only [Function.comp_apply,pieriIncrement,hIndex,ite_true] at h
  omega

/-- A hard first branch contributes the count of its unique successor. -/
theorem sum_pieriStageSuccessor_first (a b : Fin p → Fin n) (z : Fin p) (hz : z.val = 0)
    (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b)) (hBound : (b z).val+1 < n)
    [Fintype (PieriStageSuccessor a b z)] (f : PieriStageSuccessor a b z → ℕ) :
    (∑ s : PieriStageSuccessor a b z, f s) = f (firstPieriStageSuccessor a b z hz hInter hBound) := by
  classical
  rw [Finset.sum_eq_single (firstPieriStageSuccessor a b z hz hInter hBound)]
  · intro s _ hs
    exact (hs (pieriStageSuccessor_eq_first a b z hz hInter hBound s)).elim
  · simp

/-- The effective tail cut is constant even if it lies beyond the
ambient range. -/
theorem firstPieriEffectiveCut_succ_eq (b c : Fin p → Fin n) (z : Fin p) (q : ℕ) (hq : 0 < q)
    (hInc : Fin.val ∘ c = pieriIncrement (Fin.val ∘ b) z) :
    (c z).val+(q-1) = (b z).val+q := by
  have h := congrFun hInc z
  simp only [Function.comp_apply,pieriIncrement,ite_true] at h
  omega

/-- Advance the first pivot by all remaining boxes, to obtain its
ordinary terminal label in degree `d`. -/
def completeFirstPieriWord {t d : ℕ} (a : Fin p → Fin n) (b : BoundedPieriWord (Fin.val ∘ a) n t)
    (z : Fin p) (hz : z.val = 0) (ht : t ≤ d) (hFit : (b.val z).val + (d-t) < n) :
    BoundedPieriWord (Fin.val ∘ a) n d := by
  let c := Function.update b.val z (⟨(b.val z).val+(d-t),hFit⟩ : Fin n)
  have hEntries (i : Fin p) : (c i).val = (b.val i).val + if i = z then d-t else 0 := by
    by_cases hi : i = z
    · subst i
      simp [c]
    · simp [c,hi]
  refine ⟨c,⟨fun i ↦ ?_,fun i j hij ↦ ?_⟩,?_⟩
  · change (a i).val ≤ (c i).val
    rw [hEntries]
    exact (b.property.1.1 i).trans (Nat.le_add_right _ _)
  · have hj : j ≠ z := fun h ↦ by
      omega
    change (c j).val < (a i).val
    simpa only [hEntries, ite_eq_right hj, Nat.add_zero, Function.comp_apply] using b.property.1.2 i j hij
  · simp_rw [hEntries]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ z), b.property.2,
        Nat.add_assoc, Nat.add_sub_of_le ht]

/-- The completed hard label is constant along its first-pivot chain. -/
theorem completeFirstPieriWord_succ_eq {t d : ℕ} (a : Fin p → Fin n)
    (b : BoundedPieriWord (Fin.val ∘ a) n t) (c : BoundedPieriWord (Fin.val ∘ a) n (t+1))
    (z : Fin p) (hz : z.val = 0) (ht : t < d)
    (hInc : Fin.val ∘ c.val = pieriIncrement (Fin.val ∘ b.val) z)
    (hFit : (b.val z).val + (d-t) < n) (hFit' : (c.val z).val + (d-(t+1)) < n) :
    completeFirstPieriWord a b z hz ht.le hFit =
      completeFirstPieriWord a c z hz (Nat.succ_le_of_lt ht) hFit' := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  change (Function.update b.val z (⟨(b.val z).val+(d-t),hFit⟩ : Fin n) i).val =
    (Function.update c.val z (⟨(c.val z).val+(d-(t+1)),hFit'⟩ : Fin n) i).val
  have h := congrFun hInc i
  by_cases hi : i = z
  · subst i
    simp only [Function.update_self]
    simp only [Function.comp_apply,pieriIncrement,ite_true] at h
    omega
  · simp only [Function.update_of_ne hi]
    simpa only [Function.comp_apply,pieriIncrement,ite_eq_right hi,Nat.add_zero] using h.symm

@[simp] theorem completeFirstPieriWord_terminal {d : ℕ} (a : Fin p → Fin n)
    (b : BoundedPieriWord (Fin.val ∘ a) n d) (z : Fin p) (hz : z.val = 0)
    (hFit : (b.val z).val+(d-d) < n) :
    completeFirstPieriWord a b z hz le_rfl hFit = b := by
  apply Subtype.ext
  funext i
  change Function.update b.val z (⟨(b.val z).val+(d-d),hFit⟩ : Fin n) i = b.val i
  by_cases hi : i = z
  · subst i
    simp
  · exact Function.update_of_ne hi _ _

/-- The hard word used to count a newly created first branch is its
completed word in the final bounded layer. -/
theorem pieriHardFirstWord_eq_completeFirstPieriWord {t d : ℕ} (a : Fin p → Fin n)
    (b : BoundedPieriWord (Fin.val ∘ a) n t) (c : BoundedPieriWord (Fin.val ∘ a) n (t+1))
    (z : Fin p) (hz : z.val = 0) (ht : t < d)
    (hInc : Fin.val ∘ c.val = pieriIncrement (Fin.val ∘ b.val) z)
    (hFit : (b.val z).val+(d-(t+1))+1 < n) (hFit' : (c.val z).val+(d-(t+1)) < n) :
    pieriHardFirstWord b.val z (d-(t+1)) hFit =
      (completeFirstPieriWord a c z hz (Nat.succ_le_of_lt ht) hFit').val := by
  funext i
  have h := congrFun hInc i
  change pieriHardFirstWord b.val z (d-(t+1)) hFit i =
    Function.update c.val z (⟨(c.val z).val+(d-(t+1)),hFit'⟩ : Fin n) i
  by_cases hi : i = z
  · subst i
    apply Fin.ext
    rw [pieriHardFirstWord_self, Function.update_self]
    simp only [Function.comp_apply,pieriIncrement,ite_true] at h
    change (b.val z).val + (d-(t+1)) + 1 = (c.val z).val + (d-(t+1))
    omega
  · rw [pieriHardFirstWord_of_ne _ _ _ hi, Function.update_of_ne hi]
    apply Fin.ext
    simpa only [Function.comp_apply,pieriIncrement,ite_eq_right hi,Nat.add_zero] using h.symm

end QtSelection.LR.Horn
