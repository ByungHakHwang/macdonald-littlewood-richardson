import QtSelection.LR.Horn.Spectra.SchubertPieriHardStageTransport
import QtSelection.LR.Horn.Spectra.SchubertPieriStageSuccessorRegularity
import QtSelection.LR.Horn.Spectra.SchubertPieriHardFirstGapTags
import QtSelection.LR.Horn.Spectra.SchubertHeadFlagLocalInversion

/-!
# Generic regularity of the hard first successor

In an unsaturated omitted interval, the first successor is the ordinary
hard position. Its exact weak solutions have local inverse charts in the
full pencil on one retained-frame principal open.
-/

noncomputable section

open Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ
private abbrev Gr (n p : ℕ) := GrassmannianSpace (EuclideanSpace ℂ (Fin n)) p

variable {n p : ℕ}

/-- The first relative successor branch is the ordinary hard incidence
when the omitted rows fill the prescribed interval. -/
theorem mem_schubertPieriRelativeFiber_iff_hardHeadIncidence
    (L : Fin 3 → Finset (Fin n)) (a b : Fin p → Fin n) (ha : StrictAnti a)
    (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b))
    (z j : Fin p) (hz : z.val = 0) (hzj : z < j)
    (hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b) j)
    (O : Finset (Fin n)) (hO : ∀ i : Fin n, i ∈ O ↔ a z < i ∧ i.val ≤ (a z).val+O.card)
    (hFit : (b z).val+O.card+1 < n)
    (s : PieriStageSuccessor a b j) (hs : s.val.2 = z)
    (y : Frames n) (hInv : (parameterFrameMatrix y 1).det ≠ 0) (w : Gr n p) :
    w ∈ schubertPieriRelativeFiber (pieriStageChildPositions L s.val.1) a s.val.1 s.val.2 O y ↔
      (w,y) ∈ headFlagIncidenceSet (pieriStageChildPositions L (pieriHardFirstWord b z O.card hFit)) p := by
  let W := grassmannianCoordinatePlane w
  let F := parameterFrameMatrix y 1
  let V := (W.map F.mulVecLin).map (pieriReverseRead n)
  let c := s.val.1
  have hc : StrictAnti c := fun _ _ h ↦ s.property.2.2.1.strictAnti h
  have hStep : Fin.val ∘ c = pieriIncrement (Fin.val ∘ b) z := hs ▸ s.property.2.1
  have hRow : (c z).val = (b z).val+1 := by
    simpa only [Function.comp_apply,pieriIncrement,ite_true] using congrFun hStep z
  have hOrd := pieriTailBounds_iff_headFrameBounds c hc W F hInv
  have hHard := pieri_stage_firstBranch_iff_hardHeadFrameBounds a b ha hInter z j hz hzj hFirst O hO hFit W F hInv
  constructor
  · rintro ⟨hFlag,hMeet⟩
    have hWeak : ∀ i : Fin p, i.val+1 ≤ Module.finrank ℂ ↥(V ⊓ pieriTail ℂ n (pieriIncrement (Fin.val ∘ b) z i)) := by
      intro i
      rw [← congrFun hStep i]
      exact (hOrd.mpr (fun k hk ↦ by rw [← pieriStageChildPositions_middle L c]; exact hFlag 1 k hk)) i
    have hRelative : (V ⊓ pieriTail ℂ n ((b z).val+1)) ⊓ flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ ≠ ⊥ := by
      change (V ⊓ pieriTail ℂ n (c s.val.2).val) ⊓ flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ ≠ ⊥ at hMeet
      rwa [hs,hRow] at hMeet
    intro i k hk
    by_cases hi : i = 1
    · subst i
      rw [pieriStageChildPositions_middle]
      exact hHard.mp ⟨hWeak,hRelative⟩ k hk
    · simpa only [pieriStageChildPositions,Function.update_of_ne hi] using hFlag i k hk
  · intro h
    have hInc : ∀ k ≤ n, (pieriWordHeadPositions (pieriHardFirstWord b z O.card hFit) ∩ spectralPrefix n k).card ≤
        Module.finrank ℂ ↥(W ⊓ (coordinateHead n k).comap F.mulVecLin) := by
      intro k hk
      rw [← pieriStageChildPositions_middle L (pieriHardFirstWord b z O.card hFit)]
      exact h 1 k hk
    obtain ⟨hRank,hMeet⟩ := hHard.mpr hInc
    refine ⟨fun i k hk ↦ ?_,?_⟩
    · by_cases hi : i = 1
      · subst i
        rw [pieriStageChildPositions_middle]
        apply hOrd.mp _ k hk
        intro i
        have hInc := congrFun hStep i
        change (c i).val = _ at hInc
        rw [hInc]
        exact hRank i
      · simpa only [pieriStageChildPositions,Function.update_of_ne hi] using h i k hk
    · change (V ⊓ pieriTail ℂ n (c s.val.2).val) ⊓ flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ ≠ ⊥
      rw [hs,hRow]
      exact hMeet

/-- A common principal open makes all first hard solutions exact and
regular in the ambient intermediate pencil. -/
theorem exists_principal_open_regular_pieriStageHardFirst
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
      Fintype.card (Fin 3 × Fin n × Fin n) + (O.card+1)) :
    let K := pieriStageChildPositions L (pieriHardFirstWord b z O.card hFit)
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧
      ∀ y : Frames n, MvPolynomial.eval y f ≠ 0 →
        (∀ i, (parameterFrameMatrix y i).det ≠ 0) ∧
        (∀ w : Gr n p, (w,y) ∈ headFlagIncidenceSet K p →
          flagPosition (grassmannianCoordinatePlane w) (coordinateHead n) = terminalSchubertReference n p ∧
          ∀ i, flagPosition ((grassmannianCoordinatePlane w).map (parameterFrameMatrix y i).mulVecLin)
            (coordinateHead n) = K i) ∧
        ∀ w : schubertPieriStageIncidenceSet L p a b j O l, w.val.2 = (y,0) →
          (w.val.1,y) ∈ headFlagIncidenceSet K p →
          ∃ U : OpenPartialHomeomorph (schubertPieriStageIncidenceSet L p a b j O l) (Frames n × ℂ),
            w ∈ U.source ∧ EqOn U (fun v : schubertPieriStageIncidenceSet L p a b j O l ↦ v.val.2) U.source := by
  dsimp only
  let d := pieriHardFirstWord b z O.card hFit
  let K := pieriStageChildPositions L d
  let S := terminalSchubertReference n p
  have hb : StrictAnti b := fun _ _ h ↦ hInter.strictAnti h
  have hd : StrictAnti d := strictAnti_pieriHardFirstWord b z hz O.card hFit hb
  let hK := card_pieriStageChildPositions L hL d hd
  have hWord' : K 1 = pieriWordHeadPositions d := pieriStageChildPositions_middle L d
  have hDeg := pieriHardFirstWord_topDegree L hL hp b hb hWord z hz O.card hFit hDim
  obtain ⟨f,m,hf,hF⟩ := exists_principal_open_regular_headFlagIncidence_and_reference_degree K hK hp hDeg.le
  obtain ⟨g,hg,hG⟩ := exists_principal_open_invertible_strictFDeriv_schubertFrameProjection K hK hp hDeg
  refine ⟨f*g,mul_ne_zero hf hg,fun y hy ↦ ?_⟩
  rw [map_mul,mul_ne_zero_iff] at hy
  obtain ⟨hInv,_,_,hF'⟩ := hF y hy.1
  have hExactly (w : Gr n p) (hw : (w,y) ∈ headFlagIncidenceSet K p) :
      flagPosition (grassmannianCoordinatePlane w) (coordinateHead n) = S ∧
      ∀ i, flagPosition ((grassmannianCoordinatePlane w).map (parameterFrameMatrix y i).mulVecLin)
        (coordinateHead n) = K i := by
    have hRank : Module.finrank ℂ (grassmannianCoordinatePlane w) = p :=
      ((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).finrank_map_eq w.val).trans w.property
    let W : HeadFlagIncidenceFiber K p y := ⟨grassmannianCoordinatePlane w,hRank,hw⟩
    have h := hF' W
    exact ⟨eq_terminalCoordinatePosition_of_card_pi_eq _
      ((card_flagPosition W.val (coordinateHead n) (Module.finrank_fin_fun ℂ)
        (monotone_coordinateHead n) finrank_coordinateHead).trans hRank) h.1,h.2.1⟩
  refine ⟨hInv,hExactly,fun w hw hwK ↦ ?_⟩
  have hY : w.val.2.1 = y := congrArg Prod.fst hw
  have hZ : w.val.2.2 = 0 := congrArg Prod.snd hw
  obtain ⟨hRef,hPos⟩ := hExactly w.val.1 hwK
  have hOrder := orderEmbOfFin_eq_pieriHardFirstWord (K 1) (hK 1) b hb z hz O.card hFit hWord'
  obtain ⟨hLe₀,hSep₀⟩ := pieriHardFirstWord_headGapBounds b z hz O.card hFit hb
  have hLe (i : Fin p) : (K 1).orderEmbOfFin (hK 1) i ≤ (b i).rev :=
    (congrFun hOrder i).trans_le (hLe₀ i)
  have hSep (i k : Fin p) (hik : i < k) : (b i).rev < (K 1).orderEmbOfFin (hK 1) k :=
    (hSep₀ i k hik).trans_eq (congrFun hOrder k).symm
  have hs : StrictMono (fun i ↦ (b i).rev) := fun _ _ h ↦ Fin.rev_lt_rev.mpr (hb h)
  obtain ⟨k,hk⟩ := (mem_range_pieriTerminalPrefix_iff j z).mpr hzj.le
  obtain ⟨e,c,hc,hAlign⟩ := exists_pieriStageBlockOrders k
  have hBefore (i : Fin p) (hij : i < j) : b i = a i := Fin.ext (hFirst.2 i hij).symm
  have hSame : ∀ i, i ≠ z → (K 1).orderEmbOfFin (hK 1) i = (b i).rev := by
    intro i hi'
    rw [congrFun hOrder i,pieriHardFirstWord_of_ne b O.card hFit hi']
  have hO' : ∀ i : Fin n, i ∈ O ↔ b z < i ∧ i.val ≤ (b z).val+O.card := by
    simpa only [hBefore z hzj] using hO
  let E := pieriHardFirstGapTaggedEquiv (K 1) (hK 1) b hb z hz O hO' hFit hWord'
  have hE₀ : (E (.inl ())).val = (pieriTerminalPrefix j k,(b (pieriTerminalPrefix j k)).rev) := by
    rw [hk]
    exact pieriHardFirstGapTaggedEquiv_old (K 1) (hK 1) b hb z hz O hO' hFit hWord'
  have hE₁ (r : O) : (E (.inr r)).val = (pieriTerminalPrefix j k,r.val.rev) := by
    rw [hk]
    exact pieriHardFirstGapTaggedEquiv_omitted (K 1) (hK 1) b hb z hz O hO' hFit hWord' r
  exact exists_openPartialHomeomorph_at_schubertPieriHardStage S K (card_terminalSchubertReference hp) hK a b j O l e c
    hs hLe hSep ha hb (fun i hij ↦ hSame i (ne_of_gt (hzj.trans hij))) hBefore hFirst.1
    L hp rfl (Function.update_of_ne (by decide) _ _).symm hWord (Function.update_of_ne (by decide) _ _).symm
    hSurvive hi hl k hc hAlign (fun i hi' ↦ hSame i (hk ▸ hi')) E hE₀ hE₁ w hZ
    (hY.symm ▸ hInv) hRef (hY.symm ▸ hPos) (fun x hx ↦ hG y hy.2 x (hx.trans hY))

end QtSelection.LR.Horn
