import QtSelection.LR.Horn.Spectra.SchubertPieriStageConservation

/-!
# Conservation with moving retained frames

The full incidence is closed over the open invertible frame base. Local
inverses at the special fibre preserve its finite count as both the scalar
and the retained frames vary in a neighborhood.
-/

noncomputable section

open Filter Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p r : ℕ}

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ

/-- The full base version of intermediate incidence count conservation. -/
theorem eventually_card_schubertPieriStageFiber_eq_of_localInverses_full
    (L : Fin 3 → Finset (Fin n)) (a b : Fin r → Fin n) (j : Fin r) (O : Finset (Fin n)) (l : ℕ)
    (z₀ : Frames n × ℂ) (hInv : ∀ i, (parameterFrameMatrix z₀.1 i).det ≠ 0)
    (hLocal : ∀ z : schubertPieriStageIncidenceSet L p a b j O l, z.val.2 = z₀ →
      ∃ U : OpenPartialHomeomorph (schubertPieriStageIncidenceSet L p a b j O l) (Frames n × ℂ),
        z ∈ U.source ∧ EqOn U (fun w : schubertPieriStageIncidenceSet L p a b j O l ↦ w.val.2) U.source) :
    ∀ᶠ z in 𝓝 z₀,
      Finite (CompactIncidenceFiber (schubertPieriStageIncidenceSet L p a b j O l) z) ∧
      Nat.card (CompactIncidenceFiber (schubertPieriStageIncidenceSet L p a b j O l) z) =
        Nat.card (CompactIncidenceFiber (schubertPieriStageIncidenceSet L p a b j O l) z₀) := by
  let C := schubertPieriStageIncidenceSet L p a b j O l
  let F := compactIncidenceBaseChange C (Subtype.val : SchubertInvertibleTerminalBase n → Frames n × ℂ)
  let w₀ : SchubertInvertibleTerminalBase n := ⟨z₀,hInv⟩
  have hClosed : IsClosed F := isClosed_schubertPieriStageIncidenceSet_invertible L p a b j O l
  have hRegular : ∀ w : F, w.val.2 = w₀ → ∃ V : OpenPartialHomeomorph F (SchubertInvertibleTerminalBase n),
      w ∈ V.source ∧ EqOn V (fun q : F ↦ q.val.2) V.source := by
    intro w hw
    let q : C := ⟨(w.val.1,w.val.2.val),w.property⟩
    have hq : q.val.2 = z₀ := congrArg Subtype.val hw
    obtain ⟨U,hU,hEq⟩ := hLocal q hq
    exact exists_openPartialHomeomorph_compactIncidenceBaseChange C Subtype.val continuous_subtype_val w U hU hEq
  have hFin : Finite (CompactIncidenceFiber F w₀) :=
    finite_compactIncidenceFiber_of_localInverses F hClosed w₀ hRegular
  have hCount := eventually_card_compactIncidenceFiber_eq F hClosed w₀ hFin hRegular
  have hOpen : IsOpen {z : Frames n × ℂ | ∀ i, (parameterFrameMatrix z.1 i).det ≠ 0} := by
    rw [show {z : Frames n × ℂ | ∀ i, (parameterFrameMatrix z.1 i).det ≠ 0} =
      ⋂ i : Fin 3, {z : Frames n × ℂ | (parameterFrameMatrix z.1 i).det ≠ 0} from by
        ext z
        simp only [Set.mem_ofPred_eq,Set.mem_iInter]]
    apply isOpen_iInter_of_finite
    intro i
    have hF : Continuous (fun z : Frames n × ℂ ↦ parameterFrameMatrix z.1 i) :=
      continuous_matrix fun j k ↦ (continuous_apply (i,j,k)).comp continuous_fst
    exact isOpen_ne.preimage hF.matrix_det
  have hMap : Filter.map (Subtype.val : SchubertInvertibleTerminalBase n → Frames n × ℂ) (𝓝 w₀) = 𝓝 z₀ :=
    hOpen.isOpenEmbedding_subtypeVal.map_nhds_eq w₀
  rw [← hMap]
  exact hCount

end QtSelection.LR.Horn
