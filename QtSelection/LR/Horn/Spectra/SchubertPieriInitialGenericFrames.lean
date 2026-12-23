import QtSelection.LR.Horn.Spectra.SchubertPieriInitialDegree
import QtSelection.LR.Horn.Spectra.SchubertPieriStageOmissions

/-!
# Generic retained frames at the initial stage

A principal open gives exact positions and invertible derivatives
simultaneously for every relative initial successor. The fitted hard
successor uses the ordinary top-degree frame certificate.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p d : ℕ}

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ

/-- Bounded one-step successors strictly after the initial hard index. -/
abbrev InitialPieriRelativeSuccessor (a : Fin p → Fin n) (z : Fin p) :=
  {s : PieriStageSuccessor a a (⟨p-1, Nat.sub_lt (Nat.zero_lt_of_lt z.isLt) Nat.one_pos⟩ : Fin p) //
    z < s.val.2}

noncomputable instance (a : Fin p → Fin n) (z : Fin p) : Fintype (InitialPieriRelativeSuccessor a z) :=
  Fintype.ofFinite _

/-- Nonfirst initial successors simultaneously satisfy the exact and
regular relative certificates for their canonical omitted window. -/
theorem exists_principal_open_initialPieriRelativeRegularity
    (hp : p ≤ n) (hd : 0 < d) (hdN : d ≤ n-p)
    (A B R C : SchubertLabel n p) (hR : R.val = rowShape d)
    (hDeg : C.val.card = A.val.card + B.val.card + R.val.card)
    (a : Fin p → Fin n) (ha : StrictAnti a)
    (hSlots : pieriWordHeadPositions a = schubertLabelSlots hp (schubertLabelDual hp B))
    (z : Fin p) (hz : z.val = 0) :
    let L := schubertQuadrupleHeadIndices hp A B R C
    let S := terminalSchubertReference n p
    let O := pieriStageOmissions a ha z (d-1) ((Nat.sub_le _ _).trans hdN)
    let K (s : InitialPieriRelativeSuccessor a z) := initialPieriSuccessorPositions L s.val.val.1
    let hK (s : InitialPieriRelativeSuccessor a z) := card_initialPieriSuccessorPositions L
      (card_schubertQuadrupleHeadIndices hp A B R C) s.val.val.1
      (fun _ _ h ↦ s.val.property.2.2.1.strictAnti h)
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧
      ∀ x : Frames n, MvPolynomial.eval x f ≠ 0 → ∀ s : InitialPieriRelativeSuccessor a z,
        (∀ j, (parameterFrameMatrix x j).det ≠ 0) ∧
        (∀ w : schubertPieriRelativeFiber (K s) a s.val.val.1 s.val.val.2 O x,
          flagPosition (grassmannianCoordinatePlane w.val) (coordinateHead n) = S ∧
          ∀ j, flagPosition ((grassmannianCoordinatePlane w.val).map (parameterFrameMatrix x j).mulVecLin)
            (coordinateHead n) = K s j) ∧
        (∀ u : SchubertFrameVariable S (K s) → ℂ,
          schubertPieriChildProjection S (K s) (hK s) s.val.val.2 O u = (x,0) →
          ∃ D : (SchubertFrameVariable S (K s) → ℂ) ≃L[ℂ] (Frames n × (O → ℂ)),
            HasStrictFDerivAt (schubertPieriChildProjection S (K s) (hK s) s.val.val.2 O)
              (D : (SchubertFrameVariable S (K s) → ℂ) →L[ℂ] (Frames n × (O → ℂ))) u) := by
  dsimp only
  let L := schubertQuadrupleHeadIndices hp A B R C
  let S := terminalSchubertReference n p
  let β := InitialPieriRelativeSuccessor a z
  let hQ := (Nat.sub_le d 1).trans hdN
  let O := pieriStageOmissions a ha z (d-1) hQ
  let b (s : β) := s.val.val.1
  let j (s : β) := s.val.val.2
  let K (s : β) := initialPieriSuccessorPositions L (b s)
  have hI (s : β) : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b s) := s.val.property.2.2.1
  have hFirst (s : β) : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b s) (j s) := s.val.property.2.2.2
  have hb (s : β) : StrictAnti (b s) := fun _ _ hi ↦ (hI s).strictAnti hi
  let hK (s : β) := card_initialPieriSuccessorPositions L (card_schubertQuadrupleHeadIndices hp A B R C) _ (hb s)
  have hAbove (s : β) (i : Fin p) (r : Fin n) (hr : b s i ≤ r)
      (hn : r ∉ (Finset.univ.image a) ∪ O) (o : Fin n) (ho : o ∈ O) : b s i < o :=
    stageOmissions_above_for_relativeBranch a (b s) ha (hI s) z (j s) hz s.property
      (hFirst s) (d-1) hQ i r hr hn o ho
  have hDim (s : β) : Fintype.card (SchubertFrameVariable S (K s)) =
      Fintype.card (Fin 3 × Fin n × Fin n) + O.card := by
    rw [show O.card = d-1 from card_pieriStageOmissions _ _ _ _ _]
    exact card_schubertFrameVariable_initialPieri_successor hp hd A B R C hR hDeg a (b s) ha hSlots (j s)
      s.val.property.2.1 (hI s) (hFirst s)
  obtain ⟨f,hf,hCert⟩ := exists_principal_open_pieriRelativeFamilyRegularity hp a ha K hK b j (fun _ ↦ O)
    (fun _ ↦ rfl) hI hFirst (fun _ ↦ disjoint_pieriStageOmissions _ _ _ _ _) hAbove hDim
  refine ⟨f,hf,fun x hx s ↦ ?_⟩
  obtain ⟨hInv,hPos,hReg⟩ := hCert x hx s
  exact ⟨hInv,fun w ↦ hPos w.val w.property.1 w.property.2,hReg⟩

/-- When the first hard word fits, one principal open gives all its
exact positions and invertible ordinary derivatives. -/
theorem exists_principal_open_initialPieriHardRegularity
    (hp : p ≤ n) (hd : 0 < d)
    (A B R C : SchubertLabel n p) (hR : R.val = rowShape d)
    (hDeg : C.val.card = A.val.card + B.val.card + R.val.card)
    (a : Fin p → Fin n) (ha : StrictAnti a)
    (hSlots : pieriWordHeadPositions a = schubertLabelSlots hp (schubertLabelDual hp B))
    (z : Fin p) (hz : z.val = 0) (hFit : (a z).val+(d-1)+1 < n) :
    let L := schubertQuadrupleHeadIndices hp A B R C
    let S := terminalSchubertReference n p
    let K := initialPieriSuccessorPositions L (pieriHardFirstWord a z (d-1) hFit)
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧
      ∀ x : Frames n, MvPolynomial.eval x f ≠ 0 →
        (∀ j, (parameterFrameMatrix x j).det ≠ 0) ∧
        (∀ w : HeadFlagIncidenceFiber K p x,
          flagPosition w.val (coordinateHead n) = S ∧
          ∀ j, flagPosition (w.val.map (parameterFrameMatrix x j).mulVecLin) (coordinateHead n) = K j) ∧
        (∀ u : SchubertFrameVariable S K → ℂ, schubertFrameProjection S K u = x →
          ∃ D : (SchubertFrameVariable S K → ℂ) ≃L[ℂ] Frames n,
            HasStrictFDerivAt (schubertFrameProjection S K)
              (D : (SchubertFrameVariable S K → ℂ) →L[ℂ] Frames n) u) := by
  dsimp only
  let L := schubertQuadrupleHeadIndices hp A B R C
  let b := pieriHardFirstWord a z (d-1) hFit
  let K := initialPieriSuccessorPositions L b
  have hCard := card_initialPieriSuccessorPositions L (card_schubertQuadrupleHeadIndices hp A B R C) b
    (strictAnti_pieriHardFirstWord a z hz (d-1) hFit ha)
  have hD := initialPieriHardSuccessor_topDegree hp hd A B R C hR hDeg a ha hSlots z hz hFit
  obtain ⟨f,_,hf,hF⟩ := exists_principal_open_regular_headFlagIncidence_and_reference_degree K hCard hp hD.le
  obtain ⟨g,hg,hG⟩ := exists_principal_open_invertible_strictFDeriv_schubertFrameProjection K hCard hp hD
  refine ⟨f*g,mul_ne_zero hf hg,fun x hx ↦ ?_⟩
  rw [map_mul,mul_ne_zero_iff] at hx
  obtain ⟨hi,_,_,hPos⟩ := hF x hx.1
  refine ⟨hi,fun w ↦ ?_,hG x hx.2⟩
  have h := hPos w
  have hc : (flagPosition w.val (coordinateHead n)).card = p :=
    (card_flagPosition _ _ (Module.finrank_fin_fun ℂ) (monotone_coordinateHead n) finrank_coordinateHead).trans w.property.1
  exact ⟨eq_terminalCoordinatePosition_of_card_pi_eq _ hc h.1,h.2.1⟩

end QtSelection.LR.Horn
