import QtSelection.LR.Horn.Spectra.SchubertPieriInitialCount
import QtSelection.LR.Horn.Spectra.CompactIncidenceRegularity

/-!
# Finiteness from local initial regularity

An initial fibre with local inverse charts at all its points is compact
and discrete. Its finiteness also gives finiteness of every disjoint
initial branch.
-/

noncomputable section

open Set
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p d : ℕ}

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Frames (k n : ℕ) := Fin k × Fin n × Fin n → ℂ

/-- Pointwise local initial regularity suffices to count the fibre
without a separate finiteness hypothesis. -/
theorem headFlagIntersectionNumber_eq_sum_initialPieriBranches_of_local
    (hp : p ≤ n) (hp₀ : 0 < p)
    (A B R C : SchubertLabel n p) (hR : R.val = rowShape d)
    (hDeg : C.val.card = A.val.card + B.val.card + R.val.card)
    (x : Frames 3 n) (G : Square n) (hG : G.det ≠ 0)
    (hF : (parameterFrameMatrix x 1).det ≠ 0)
    (a : Fin p → Fin n) (ha : StrictAnti a)
    (hSlots : pieriWordHeadPositions a = schubertLabelSlots hp (schubertLabelDual hp B))
    (O : Finset (Fin n))
    (hSpec : (coordinateHead n (n-p+1-d)).comap G.mulVecLin =
      (flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ).comap
        ((pieriReverseRead n).comp (parameterFrameMatrix x 1).mulVecLin))
    (hSep : InitialPieriBranchesSeparate (schubertQuadrupleHeadIndices hp A B R C) x a O)
    (hLocal :
      let K := schubertQuadrupleHeadIndices hp A B R C
      ∀ z : headFlagIncidenceSet K p, z.val.2 = insertThirdIncidenceFrame x G →
        ∃ U : OpenPartialHomeomorph (headFlagIncidenceSet K p) (Frames 4 n),
          z ∈ U.source ∧ EqOn U (fun w : headFlagIncidenceSet K p ↦ w.val.2) U.source) :
    headFlagIntersectionNumber (schubertQuadrupleHeadIndices hp A B R C)
      (card_schubertQuadrupleHeadIndices hp A B R C) hp
      (schubertQuadrupleHeadIndices_degree_bound hp A B R C hDeg) =
        ∑ j : Fin p, Nat.card (InitialPieriBranchFiber (schubertQuadrupleHeadIndices hp A B R C) x a O j) := by
  let K := schubertQuadrupleHeadIndices hp A B R C
  let y := insertThirdIncidenceFrame x G
  have hFin : Finite (CompactIncidenceFiber (headFlagIncidenceSet K p) y) :=
    finite_compactIncidenceFiber_of_localInverses _ (isClosed_headFlagIncidenceSet K p) y hLocal
  let E := (initialPieriSpecialFiberEquiv hp hp₀ A B R C hR x G hG hF a ha hSlots O hSpec hSep).trans
    (headFlagIncidenceFiberEquiv K p y).symm
  let _ := hFin
  let _ : Finite (Σ j : Fin p, InitialPieriBranchFiber K x a O j) := Finite.of_equiv _ E.symm
  have hEach (j : Fin p) : Finite (InitialPieriBranchFiber K x a O j) :=
    Finite.of_injective (Sigma.mk j) (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  exact headFlagIntersectionNumber_eq_sum_initialPieriBranches hp hp₀ A B R C hR hDeg x G hG hF
    a ha hSlots O hSpec hSep hEach hLocal

end QtSelection.LR.Horn
