import QtSelection.LR.Horn.Spectra.SchubertPieriStageIncidenceTopology
import QtSelection.LR.Horn.Spectra.SchubertPieriTerminalClosedness

/-!
# Closed intermediate Pieri incidence

The additional omitted rows simply replace the supporting coordinate
subspace. The closedness of the moving supported pencil then applies
on the invertible retained frame locus.
-/

noncomputable section

open Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Vec (n : ℕ) := Fin n → ℂ
private abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Gr (n r : ℕ) := GrassmannianSpace (Space n) r

variable {n : ℕ}

private def stageFrameMap (x : SchubertInvertibleTerminalBase n) : Space n →ₗ[ℂ] Vec n :=
  (pieriReverseRead n).comp ((parameterFrameMatrix x.val.1 1).mulVecLin.comp
    (WithLp.linearEquiv 2 ℂ (Vec n)).toLinearMap)

private theorem continuous_stageFrameMap_eval :
    Continuous (fun z : SchubertInvertibleTerminalBase n × Space n ↦ stageFrameMap z.1 z.2) := by
  let e := WithLp.linearEquiv 2 ℂ (Vec n)
  have hF : Continuous (fun z : SchubertInvertibleTerminalBase n × Space n ↦ parameterFrameMatrix z.1.val.1 1) :=
    continuous_matrix (fun i j ↦ (continuous_apply (1,i,j)).comp
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))
  have hV : Continuous (fun z : SchubertInvertibleTerminalBase n × Space n ↦ e z.2) :=
    e.toLinearMap.continuous_of_finiteDimensional.comp continuous_snd
  exact (pieriReverseRead n).continuous_of_finiteDimensional.comp (hF.matrix_mulVec hV)

private theorem injective_stageFrameMap (x : SchubertInvertibleTerminalBase n) :
    Function.Injective (stageFrameMap x) := by
  have hRev : Function.Injective (pieriReverseRead n) := by
    intro v w h
    funext i
    have he : v i.rev.rev = w i.rev.rev := congrFun h i.rev
    simpa only [Fin.rev_rev] using he
  exact hRev.comp ((Matrix.mulVec_injective_of_det_ne_zero (x.property 1)).comp
    (WithLp.linearEquiv 2 ℂ (Vec n)).injective)

/-- The full intermediate normalized incidence is closed over its
invertible retained frame parameters. -/
theorem isClosed_schubertPieriStageIncidenceSet_invertible
    (L : Fin 3 → Finset (Fin n)) (p : ℕ) {q : ℕ} (a b : Fin q → Fin n) (j : Fin q)
    (O : Finset (Fin n)) (l : ℕ) :
    IsClosed {z : Gr n p × SchubertInvertibleTerminalBase n |
      (z.1,z.2.val) ∈ schubertPieriStageIncidenceSet L p a b j O l} := by
  let S := ((Finset.univ.image a) ∪ O)ᶜ
  have hHead : IsClosed {z : Gr n p × SchubertInvertibleTerminalBase n | (z.1,z.2.val.1) ∈ headFlagIncidenceSet L p} :=
    (isClosed_headFlagIncidenceSet L p).preimage (continuous_fst.prodMk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
  have hRow := isClosed_map_inf_coordinatePieriSection_ne_bot S (pieriCoordinateCut S (b j).val) l p
    (stageFrameMap (n := n)) continuous_stageFrameMap_eval injective_stageFrameMap
    (fun x ↦ x.val.2) (continuous_snd.comp continuous_subtype_val)
  convert hHead.inter hRow using 1
  ext z
  change ((z.1,z.2.val.1) ∈ headFlagIncidenceSet L p ∧
    (((grassmannianCoordinatePlane z.1).map (parameterFrameMatrix z.2.val.1 1).mulVecLin).map
      (pieriReverseRead n)) ⊓ coordinatePieriSection S (pieriCoordinateCut S (b j).val) l z.2.val.2 ≠ ⊥) ↔
    (z.1,z.2.val.1) ∈ headFlagIncidenceSet L p ∧
    z.1.val.map (stageFrameMap z.2) ⊓ coordinatePieriSection S (pieriCoordinateCut S (b j).val) l z.2.val.2 ≠ ⊥
  simp only [grassmannianCoordinatePlane, stageFrameMap, Submodule.map_comp]

end QtSelection.LR.Horn
