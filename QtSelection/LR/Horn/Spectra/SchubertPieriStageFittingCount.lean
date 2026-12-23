import QtSelection.LR.Horn.Spectra.SchubertPieriHardStageRegularity
import QtSelection.LR.Horn.Spectra.SchubertPieriStageGenericCount

/-!
# Generic one-step count in an unsaturated omitted window

Successors after the first coordinate retain the relative row condition.
The first successor is the ordinary hard intersection and has its own
pivot-gap chart. Both occur in the same conserved central sum.
-/

noncomputable section

open Filter Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ
private abbrev Gr (n p : ℕ) := GrassmannianSpace (EuclideanSpace ℂ (Fin n)) p

variable {n p : ℕ}

private theorem stageSuccessors_eq_of_index_eq {a b : Fin p → Fin n} {j : Fin p}
    {u v : PieriStageSuccessor a b j} (h : u.val.2 = v.val.2) : u = v := by
  have he : Fin.val ∘ u.val.1 = Fin.val ∘ v.val.1 := u.property.2.1.trans (h.symm ▸ v.property.2.1.symm)
  exact Subtype.ext (Prod.ext (funext fun i ↦ Fin.ext (congrFun he i)) h)

/-- Generic conservation for the fitting one-step pencil, including
the hard first successor. -/
theorem exists_principal_open_pieriStage_fitting_count
    (L : Fin 3 → Finset (Fin n)) (hL : ∀ i, (L i).card = p) (hp : p ≤ n)
    (a b : Fin p → Fin n) (ha : StrictAnti a)
    (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b)) (hWord : L 1 = pieriWordHeadPositions b)
    (z j : Fin p) (hz : z.val = 0) (hzj : z < j)
    (hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b) j)
    (O : Finset (Fin n)) (hO : ∀ i : Fin n, i ∈ O ↔ a z < i ∧ i.val ≤ (a z).val+O.card)
    (hFit : (b z).val+O.card+1 < n)
    (l : ℕ) (hSurvive : b j ∈ ((Finset.univ.image a) ∪ O)ᶜ)
    (hi : pieriCoordinateCut ((Finset.univ.image a) ∪ O)ᶜ (b j).val < l)
    (hl : l ≤ (((Finset.univ.image a) ∪ O)ᶜ).card)
    (hDim : Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) L) =
      Fintype.card (Fin 3 × Fin n × Fin n) + O.card + 1) :
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧
      ∀ y : Frames n, MvPolynomial.eval y f ≠ 0 →
        (∀ i, (parameterFrameMatrix y i).det ≠ 0) ∧
        (∀ s : PieriStageSuccessor a b j,
          Finite (schubertPieriRelativeFiber (pieriStageChildPositions L s.val.1) a s.val.1 s.val.2 O y)) ∧
        ∀ᶠ v in 𝓝 (y,0),
          Finite (CompactIncidenceFiber (schubertPieriStageIncidenceSet L p a b j O l) v) ∧
          Nat.card (CompactIncidenceFiber (schubertPieriStageIncidenceSet L p a b j O l) v) =
            ∑ s : PieriStageSuccessor a b j,
              Nat.card (schubertPieriRelativeFiber (pieriStageChildPositions L s.val.1) a s.val.1 s.val.2 O y) := by
  classical
  let β := PieriStageSuccessor a b j
  let Later := {s : β // s.val.2 ≠ z}
  let _ : Fintype Later := Fintype.ofFinite _
  let K (s : β) := pieriStageChildPositions L s.val.1
  let d := pieriHardFirstWord b z O.card hFit
  let T := pieriStageChildPositions L d
  have hb : StrictAnti b := fun _ _ h ↦ hInter.strictAnti h
  have hd : StrictAnti d := strictAnti_pieriHardFirstWord b z hz O.card hFit hb
  have hc (s : β) : StrictAnti s.val.1 := fun _ _ h ↦ s.property.2.2.1.strictAnti h
  let hK (s : β) := card_pieriStageChildPositions L hL s.val.1 (hc s)
  have hzLe (i : Fin p) : z ≤ i := by change z.val ≤ i.val; rw [hz]; exact Nat.zero_le _
  have hzEq : b z = a z := Fin.ext (hFirst.2 z hzj).symm
  have hDisjO : Disjoint (Finset.univ.image a) O := by
    apply Finset.disjoint_left.mpr
    intro r hr ho
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hr
    have hLe : r ≤ a z := he ▸ ha.antitone (hzLe i)
    exact hLe.not_gt ((hO r).mp ho).1
  have hLaterZ (s : Later) : s.val.val.1 z = b z := by
    apply Fin.ext
    have h : z ≠ s.val.val.2 := s.property.symm
    simpa only [Function.comp_apply,pieriIncrement,ite_eq_right h,Nat.add_zero] using congrFun s.val.property.2.1 z
  have hOAbove (s : Later) (i : Fin p) (o : Fin n) (ho : o ∈ O) : s.val.val.1 i < o := by
    apply ((hc s.val).antitone (hzLe i)).trans_lt
    rw [hLaterZ s,hzEq]
    exact ((hO o).mp ho).1
  have hSize (s : Later) : Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) (K s.val)) =
      Fintype.card (Fin 3 × Fin n × Fin n) + O.card := by
    have h := card_schubertFrameVariable_pieriStageChild_add_one L hL a b hb hWord j s.val hp
    rw [hDim] at h
    exact Nat.add_right_cancel h
  obtain ⟨f,hf,hF⟩ := exists_principal_open_pieriRelativeFamilyRegularity hp a ha (fun s : Later ↦ K s.val)
    (fun s ↦ hK s.val) (fun s ↦ s.val.val.1) (fun s ↦ s.val.val.2) (fun _ ↦ O)
    (fun s ↦ pieriStageChildPositions_middle L s.val.val.1) (fun s ↦ s.val.property.2.2.1)
    (fun s ↦ s.val.property.2.2.2) (fun _ ↦ hDisjO) (fun s i _ _ _ ↦ hOAbove s i) hSize
  obtain ⟨g,hg,hG⟩ := exists_principal_open_regular_pieriStageHardFirst L hL hp a b ha hInter hWord
    z j hz hzj hFirst O hO hFit l hSurvive hi hl (by simpa only [Nat.add_assoc] using hDim)
  refine ⟨f*g,mul_ne_zero hf hg,fun y hy ↦ ?_⟩
  rw [map_mul,mul_ne_zero_iff] at hy
  obtain ⟨hInv,hHardPositions,hHardLocal⟩ := hG y hy.2
  let B (s : β) := schubertPieriRelativeFiber (K s) a s.val.1 s.val.2 O y
  have hHard (s : β) (hs : s.val.2 = z) (w : Gr n p) : w ∈ B s ↔ (w,y) ∈ headFlagIncidenceSet T p :=
    mem_schubertPieriRelativeFiber_iff_hardHeadIncidence L a b ha hInter z j hz hzj hFirst O hO hFit s hs y (hInv 1) w
  have hCover := mem_schubertPieriStageFiber_zero_iff_exists_successor L a b hInter hWord j hFirst O l hSurvive hi hl y (hInv 1)
  let actualWord (s : β) := if s.val.2 = z then d else s.val.1
  have hExact (s : β) (w : Gr n p) (hw : w ∈ B s) :
      flagPosition (((grassmannianCoordinatePlane w).map (parameterFrameMatrix y 1).mulVecLin)) (coordinateHead n) =
        pieriWordHeadPositions (actualWord s) := by
    by_cases hs : s.val.2 = z
    · rw [show actualWord s = d from ite_eq_left hs, ← pieriStageChildPositions_middle L d]
      exact (hHardPositions w ((hHard s hs w).mp hw)).2 1
    · rw [show actualWord s = s.val.1 from ite_eq_right hs, ← pieriStageChildPositions_middle L s.val.1]
      exact ((hF y hy.1 ⟨s,hs⟩).2.1 w hw.1 hw.2).2 1
  have hAnti (s : β) : StrictAnti (actualWord s) := by
    by_cases hs : s.val.2 = z
    · simpa only [actualWord,ite_eq_left hs] using hd
    · simpa only [actualWord,ite_eq_right hs] using hc s
  have hLate (s : β) (hs : s.val.2 ≠ z) : actualWord s z = b z := by
    change (if s.val.2 = z then d else s.val.1) z = b z
    rw [ite_eq_right hs]
    exact hLaterZ ⟨s,hs⟩
  have hHead : d z ≠ b z := by
    intro h
    have hShift : (d z).val = (b z).val + O.card + 1 := pieriHardFirstWord_self _ _ _ _
    omega
  have hInj : Function.Injective actualWord := by
    intro u v he
    by_cases hu : u.val.2 = z
    · by_cases hv : v.val.2 = z
      · exact stageSuccessors_eq_of_index_eq (hu.trans hv.symm)
      · have h' := congrFun he z
        change (if u.val.2 = z then d else u.val.1) z = actualWord v z at h'
        rw [ite_eq_left hu,hLate v hv] at h'
        exact (hHead h').elim
    · by_cases hv : v.val.2 = z
      · have h' := congrFun he z
        change actualWord u z = (if v.val.2 = z then d else v.val.1) z at h'
        rw [hLate u hu,ite_eq_left hv] at h'
        exact (hHead h'.symm).elim
      · have h' : u.val.1 = v.val.1 := by simpa only [actualWord,ite_eq_right hu,ite_eq_right hv] using he
        have hv' : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ u.val.1) v.val.2 := h'.symm ▸ v.property.2.2.2
        exact stageSuccessors_eq_of_index_eq (u.property.2.2.2.index_eq hv')
  have hDisj : Pairwise fun s t : β ↦ Disjoint (B s) (B t) := by
    intro s t hn
    apply Set.disjoint_left.mpr
    intro w hs ht
    exact hn (hInj (pieriWord_eq_of_headPositions_eq _ _ (hAnti s) (hAnti t) ((hExact s w hs).symm.trans (hExact t w ht))))
  refine ⟨hInv,eventually_card_schubertPieriStageFiber_eq_sum_of_localBranches L a b j O l y hInv B hDisj hCover ?_⟩
  intro w hw
  have hw' : (w.val.1,(y,0)) ∈ schubertPieriStageIncidenceSet L p a b j O l := hw ▸ w.property
  obtain ⟨s,hs⟩ := (hCover w.val.1).mp hw'
  by_cases hIndex : s.val.2 = z
  · exact hHardLocal w hw ((hHard s hIndex w.val.1).mp hs)
  · have hy' : w.val.2.1 = y := congrArg Prod.fst hw
    have hz' : w.val.2.2 = 0 := congrArg Prod.snd hw
    have hC : w.val.1 ∈ schubertPieriRelativeFiber (K s) a s.val.1 s.val.2 O w.val.2.1 := hy'.symm ▸ hs
    have hR := hF y hy.1 ⟨s,hIndex⟩
    obtain ⟨hAt,hEx⟩ := hR.2.1 w.val.1 hs.1 hs.2
    have hInv' : ∀ i, (parameterFrameMatrix w.val.2.1 i).det ≠ 0 := hy'.symm ▸ hInv
    exact exists_openPartialHomeomorph_at_pieriStageSuccessor L hL a b ha hInter hWord j hFirst O l
      hSurvive hi hl hp w hz' hInv' s hC hAt (hy'.symm ▸ hEx) (hy'.symm ▸ hR.2.2)

end QtSelection.LR.Horn
