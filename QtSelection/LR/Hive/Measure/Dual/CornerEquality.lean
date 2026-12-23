import QtSelection.LR.Hive.Measure.Dual.AttachmentSurjective

/-!
# The corner count for a multiplicity-one triple

The signed attachment equations cut out the exact image of the dual
position map. Counting their independent rows gives the dimension of
the two capped boundary faces.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone

variable {m n : ℕ} {g : Hive m ℝ} {h : Hive n ℝ}

private theorem trace_of_basis {J : Type*} (hn : 0 < n)
    (b : Module.Basis J ℝ (activeKernel (hiveConstraint n) h.val))
    (s : ℝ) (z : ActualAttachment h → ℝ)
    (hb : ∀ j, (∑ a, attachmentDirectionMap h (b j) a * z a) =
      (LatticeDensities.fromLabels (b j).val).weight n * s)
    (v : activeKernel (hiveConstraint n) h.val) :
    (∑ a, attachmentDirectionMap h v a * z a) =
      (LatticeDensities.fromLabels v.val).weight n * s := by
  let W := activeKernel (hiveConstraint n) h.val
  let k : Fin n := ⟨0, hn⟩
  let mass : W →ₗ[ℝ] ℝ := (boundaryRowPartLinear .diagonal k).comp W.subtype
  let moments : W →ₗ[ℝ] ℝ :=
    ∑ a : ActualAttachment h, z a • ((LinearMap.proj a).comp (attachmentDirectionMap h))
  have hWeight (w : W) : mass w = (LatticeDensities.fromLabels w.val).weight n := by
    change boundaryRowPartLinear .diagonal k w.val = _
    rw [boundaryRowPartLinear_apply, weight_fromLabels_eq_outputPart]
    rfl
  have hMoment (w : W) : moments w = ∑ a, attachmentDirectionMap h w a * z a := by
    dsimp only [moments]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, smul_eq_mul, mul_comm]
  have he : moments = s • mass := by
    apply b.ext
    intro j
    rw [hMoment, LinearMap.smul_apply, smul_eq_mul, hWeight, mul_comm]
    exact hb j
  have hv := congrArg (fun F : W →ₗ[ℝ] ℝ ↦ F v) he
  rw [hMoment, LinearMap.smul_apply, smul_eq_mul, hWeight, mul_comm] at hv
  exact hv

namespace ReflectedBoundaryMatch

variable (B : ReflectedBoundaryMatch g h)

/-- The active boundary dimensions of an actual reflected LR-one pair
sum to one plus the number of attachments. -/
theorem finrank_boundaryDirections_add_eq_attachments
    (hm : 0 < m) (hn : 0 < n)
    (hG : g.val ∈ positiveHiveLabels m) (hH : h.val ∈ positiveHiveLabels n)
    (huG : Subsingleton (Fibre (boundary g))) (huH : Subsingleton (Fibre (boundary h)))
    (hOne : coefficient B.lam B.mu B.nu = 1) :
    Module.finrank ℝ ((activeKernel (hiveConstraint n) h.val).map (boundaryLinearMap n)) +
      Module.finrank ℝ ((activeKernel (hiveConstraint m) g.val).map (boundaryLinearMap m)) =
      (LatticeDensities.fromLabels h.val).attachmentCount n + 1 := by
  classical
  let b := Module.finBasis ℝ (activeKernel (hiveConstraint n) h.val)
  let α j := attachmentDirectionMap h (b j)
  let ω j := (LatticeDensities.fromLabels (b j).val).weight n
  let Φ := B.attachmentPositionMap hm
  have hIndependent : LinearIndependent ℝ α :=
    linearIndependent_attachmentDirections hn hH huH b b.linearIndependent
  have hInjective : Function.Injective Φ := B.attachmentPositionMap_injective hm hG huG
  have hTrace (w) (j) : (∑ a, α j a * (Φ w).2 a) = ω j * (Φ w).1 :=
    B.attachmentPositionMap_trace hm hG hH hOne (b j) w
  have hFull : Φ.range = (attachmentTraceMap α ω).ker := by
    apply le_antisymm ((range_le_attachmentTraceKernel_iff α ω Φ).mpr hTrace)
    intro z hz
    have hb (j) : (∑ a, α j a * z.2 a) = ω j * z.1 := by
      have hAt := congrFun (LinearMap.mem_ker.mp hz) j
      rw [attachmentTraceMap_apply, Pi.zero_apply] at hAt
      exact sub_eq_zero.mp hAt
    obtain ⟨w, hw⟩ := B.exists_attachmentPositionMap_eq_of_trace hm hG hH hOne z.1 z.2
      (fun v ↦ trace_of_basis hn b z.1 z.2 hb v)
    exact ⟨w, hw⟩
  have hDim := (finrank_add_card_eq_iff_full_trace_range hIndependent ω Φ hInjective hTrace).mpr hFull
  rw [finrank_boundaryDirections_of_unique hH huH, finrank_boundaryDirections_of_unique hG huG,
    Nat.add_comm]
  simpa only [Fintype.card_fin, Fintype.card_coe, LatticeDensities.attachmentCount] using hDim

end ReflectedBoundaryMatch

/-- The original and reflected capped face dimensions add up to the
three corner counts for every nonempty LR-one output. -/
theorem finrank_cappedBoundaryDirections_add_reflected_eq_cornerCounts_of_output_pos
    {lam mu nu : YoungDiagram} (hOne : coefficient lam mu nu = 1)
    (hNu : 0 < nu.colLen 0) :
    Module.finrank ℝ (cappedBoundaryDirectionSubmodule lam mu nu) +
      Module.finrank ℝ (cappedBoundaryDirectionSubmodule
        mu.transpose lam.transpose nu.transpose) =
      cornerCount lam + cornerCount mu + cornerCount nu := by
  have hOne' := (coefficient_transpose_inputSwap lam mu nu).trans hOne
  have hPos : 0 < coefficient lam mu nu := hOne.symm ▸ Nat.one_pos
  have hPos' : 0 < coefficient mu.transpose lam.transpose nu.transpose := hOne'.symm ▸ Nat.one_pos
  obtain ⟨hLam, hMu⟩ := input_height_le_output_of_coefficient_pos hPos
  obtain ⟨hLam', hMu'⟩ := input_height_le_output_of_coefficient_pos hPos'
  obtain ⟨h, hb, hh, huH, hDim⟩ := exists_paddedBoundaryDirection_finrank_eq_of_coefficient_eq_one hOne
  obtain ⟨g, gb, hg, huG, gDim⟩ := exists_paddedBoundaryDirection_finrank_eq_of_coefficient_eq_one hOne'
  have hm : 0 < nu.transpose.colLen 0 := by
    have hMem : (0, 0) ∈ nu := YoungDiagram.mem_iff_lt_colLen.mpr hNu
    simpa using YoungDiagram.mem_iff_lt_rowLen.mp hMem
  have hb' : boundaryMap h.val = realBoundary (shapeBoundary (nu.colLen 0) lam mu nu) := hb
  let B : ReflectedBoundaryMatch g h :=
    ⟨mu.transpose, lam.transpose, nu.transpose, hLam', hMu', rfl,
      by simpa using hLam, by simpa using hMu, by simp,
      gb, by simpa only [YoungDiagram.transpose_transpose] using hb'⟩
  have hEquality := B.finrank_boundaryDirections_add_eq_attachments hm hNu hg hh huG huH hOne'
  have hSupport := finrank_projectedBoundaryFace_eq_supportedSubmodule hh huH
  have gSupport := finrank_projectedBoundaryFace_eq_supportedSubmodule hg huG
  rw [projectedBoundaryFace, ← Submodule.map_span, span_activeFace_eq_activeKernel _ hh] at hSupport
  rw [projectedBoundaryFace, ← Submodule.map_span, span_activeFace_eq_activeKernel _ hg] at gSupport
  change Module.finrank ℝ (cappedBoundaryDirectionSubmodule lam mu nu) = _ at hDim
  change Module.finrank ℝ (cappedBoundaryDirectionSubmodule mu.transpose lam.transpose nu.transpose) = _ at gDim
  rw [hDim, gDim, ← hSupport, ← gSupport]
  have hCount := attachmentCount_add_one_eq_cornerCounts (f := h.val) hb' hLam hMu rfl hNu
  rwa [hCount] at hEquality

private theorem finrank_capped_eq_zero_of_height_eq_zero {lam mu nu : YoungDiagram}
    (hLam : lam.colLen 0 = 0) (hMu : mu.colLen 0 = 0) :
    Module.finrank ℝ (cappedBoundaryDirectionSubmodule lam mu nu) = 0 := by
  have : Subsingleton (HiveBoundary (lam.colLen 0 + mu.colLen 0) ℝ) := by
    rw [hLam, hMu, Nat.add_zero]
    infer_instance
  exact Module.finrank_zero_of_subsingleton

private theorem transpose_height_eq_zero_of_height_eq_zero {lam : YoungDiagram}
    (hLam : lam.colLen 0 = 0) : lam.transpose.colLen 0 = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hPos
  have hm : (0, 0) ∈ lam.transpose := YoungDiagram.mem_iff_lt_colLen.mpr hPos
  have hm' : (0, 0) ∈ lam := by simpa using hm
  have hContradiction : 0 < lam.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp hm'
  rw [hLam] at hContradiction
  exact (Nat.not_lt_zero 0) hContradiction

/-- The corner count for the two capped face dimensions with reflected inputs. -/
theorem finrank_cappedBoundaryDirections_add_reflected_eq_cornerCounts
    {lam mu nu : YoungDiagram} (hOne : coefficient lam mu nu = 1) :
    Module.finrank ℝ (cappedBoundaryDirectionSubmodule lam mu nu) +
      Module.finrank ℝ (cappedBoundaryDirectionSubmodule
        mu.transpose lam.transpose nu.transpose) =
      cornerCount lam + cornerCount mu + cornerCount nu := by
  rcases Nat.eq_zero_or_pos (nu.colLen 0) with hNu | hNu
  · have hPos : 0 < coefficient lam mu nu := hOne.symm ▸ Nat.one_pos
    obtain ⟨hLam, hMu⟩ := input_height_le_output_of_coefficient_pos hPos
    have hl := Nat.eq_zero_of_le_zero (hNu ▸ hLam)
    have hm := Nat.eq_zero_of_le_zero (hNu ▸ hMu)
    rw [finrank_capped_eq_zero_of_height_eq_zero hl hm,
      finrank_capped_eq_zero_of_height_eq_zero (transpose_height_eq_zero_of_height_eq_zero hm)
        (transpose_height_eq_zero_of_height_eq_zero hl)]
    simp [cornerCount, YoungDiagram.rowLens, hl, hm, hNu]
  · exact finrank_cappedBoundaryDirections_add_reflected_eq_cornerCounts_of_output_pos hOne hNu

/-- The sum of the two capped face dimensions of a multiplicity-one triple
and its conjugate equals the sum of the three corner counts. -/
theorem finrank_cappedBoundaryDirections_add_conjugate_eq_cornerCounts
    {lam mu nu : YoungDiagram} (hOne : coefficient lam mu nu = 1) :
    Module.finrank ℝ (cappedBoundaryDirectionSubmodule lam mu nu) +
      Module.finrank ℝ (cappedBoundaryDirectionSubmodule
        lam.transpose mu.transpose nu.transpose) =
      cornerCount lam + cornerCount mu + cornerCount nu := by
  rw [← finrank_cappedBoundaryDirectionSubmodule_swapInputs lam.transpose mu.transpose nu.transpose]
  exact finrank_cappedBoundaryDirections_add_reflected_eq_cornerCounts hOne

end QtSelection.LR.Hive.Measure.Inflation
