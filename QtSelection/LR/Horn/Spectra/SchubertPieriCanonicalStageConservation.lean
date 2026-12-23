import QtSelection.LR.Horn.Spectra.SchubertPieriHardFirstWindow
import QtSelection.LR.Horn.Spectra.SchubertPieriStageFittingCount
import QtSelection.LR.Horn.Spectra.SchubertPieriStageOmissions

/-!
# Count conservation for the canonical active Pieri pencil

The canonical omitted window gives the hard first successor before
saturation. At and after saturation every surviving row is below the
omitted rows, so the relative successor charts give the same conservation
statement on the full moving frame base.
-/

noncomputable section

open Filter Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ

/-- On one principal open, an active canonical pencil conserves the sum
of the exact finite successor counts. -/
theorem exists_principal_open_pieriStage_canonical_count
    (L : Fin 3 → Finset (Fin n)) (hL : ∀ i, (L i).card = p) (hp : p ≤ n)
    (a b : Fin p → Fin n) (ha : StrictAnti a)
    (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b)) (hWord : L 1 = pieriWordHeadPositions b)
    (z j : Fin p) (hz : z.val = 0) (hzj : z < j)
    (hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b) j)
    (q : ℕ) (hq : q ≤ n-p) (l : ℕ)
    (hSurvive : b j ∈ ((Finset.univ.image a) ∪ pieriStageOmissions a ha z q hq)ᶜ)
    (hi : pieriCoordinateCut ((Finset.univ.image a) ∪ pieriStageOmissions a ha z q hq)ᶜ (b j).val < l)
    (hl : l ≤ (((Finset.univ.image a) ∪ pieriStageOmissions a ha z q hq)ᶜ).card)
    (hDim : Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) L) =
      Fintype.card (Fin 3 × Fin n × Fin n) + q + 1) :
    let O := pieriStageOmissions a ha z q hq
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
  dsimp only
  let O := pieriStageOmissions a ha z q hq
  have hDegree : Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) L) =
      Fintype.card (Fin 3 × Fin n × Fin n) + O.card + 1 := by
    rw [show O.card = q from card_pieriStageOmissions _ _ _ _ _]
    exact hDim
  by_cases hFit : q < n-1-(a z).val
  · have hQ : q ≤ ((Finset.univ.image a)ᶜ).card := by
      rw [Finset.card_compl,Fintype.card_fin,Finset.card_image_of_injective _ ha.injective,
        Finset.card_univ,Fintype.card_fin]
      exact hq
    have hWindow (i : Fin n) : i ∈ O ↔ a z < i ∧ i.val ≤ (a z).val+O.card :=
      mem_pieriOmittedRows_pivotComplement_iff_of_fit a ha z hz q hQ hFit.le i
    have hHead : b z = a z := Fin.ext (hFirst.2 z hzj).symm
    have hRoom : (b z).val+O.card+1 < n :=
      pieriHardFirstWord_fits_of_unsaturatedWindow a b z hHead q hQ hFit
    exact exists_principal_open_pieriStage_fitting_count L hL hp a b ha hInter hWord z j hz hzj
      hFirst O hWindow hRoom l hSurvive hi hl hDegree
  · have hSat : n-1-(a z).val ≤ q := le_of_not_gt hFit
    have hAbove (s : PieriStageSuccessor a b j) (i : Fin p) (r : Fin n) (hLe : s.val.1 i ≤ r)
        (hr : r ∉ (Finset.univ.image a) ∪ O) (o : Fin n) (ho : o ∈ O) : s.val.1 i < o :=
      hLe.trans_lt (stageSupported_lt_of_omitted_at_saturation a ha z hz q hq hSat (Finset.mem_compl.mpr hr) ho)
    exact exists_principal_open_pieriStage_relative_count L hL a b ha hInter hWord j hFirst O l
      hSurvive hi hl hp (disjoint_pieriStageOmissions a ha z q hq) hAbove hDegree

end QtSelection.LR.Horn
