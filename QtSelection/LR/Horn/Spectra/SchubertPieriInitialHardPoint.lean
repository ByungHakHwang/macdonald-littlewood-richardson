import QtSelection.LR.Horn.Spectra.SchubertPieriInitialHardChart

/-!
# Regularity at the hard initial point

The exact hard successor identifies its smaller frame parameters.
The hard gap equations then give the local inverse at the specified
point of the original four-flag incidence.
-/

noncomputable section

open Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p d m : ℕ}

private abbrev Frames (k n : ℕ) := Fin k × Fin n × Fin n → ℂ

/-- The hard successor's regular derivative gives a local inverse at
every exact hard initial point of the actual four-flag incidence. -/
theorem exists_openPartialHomeomorph_at_initialHardPieriPoint
    (S₀ : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) (L : Fin 4 → Finset (Fin n))
    (hK : ∀ i, (K i).card = p) (s : Fin p → Fin n) (hs : StrictMono s)
    (hLe : ∀ i, (K 1).orderEmbOfFin (hK 1) i ≤ s i)
    (hSep : ∀ i j, i < j → s i < (K 1).orderEmbOfFin (hK 1) j)
    (hp : p ≤ n) (hp₀ : 0 < p) (R : SchubertLabel n p) (hR : R.val = rowShape d)
    (hS₀ : S₀.card = p) (hRef : S₀ = terminalSchubertReference n p)
    (h0 : L 0 = K 0) (h1 : L 1 = Finset.univ.image s)
    (h2 : L 2 = schubertLabelSlots hp (schubertLabelDual hp R)) (h3 : L 3 = K 2)
    (e : Fin m ⊕ Fin d ≃ PieriOmittedRow n (n-p+1-d)) (c : Fin m ⊕ Unit ≃ Fin p)
    (σ : Equiv.Perm (Fin n)) (ρ : Fin d ≃ PieriPivotGap s ((K 1).orderEmbOfFin (hK 1)))
    (hAlign : ∀ i, σ (e (.inl i)).val = (K 1).orderEmbOfFin (hK 1) (c (.inl i)))
    (hCol : ∀ i, (ρ i).val.1 = c (.inr ()))
    (hRow : ∀ i, (ρ i).val.2 = σ (e (.inr i)).val)
    (w : headFlagIncidenceSet L p) (hInv : ∀ i, (parameterFrameMatrix w.val.2 i).det ≠ 0)
    (hPerm : parameterFrameMatrix w.val.2 2 = σ.permMatrix ℂ * parameterFrameMatrix w.val.2 1)
    (hAt : flagPosition (grassmannianCoordinatePlane w.val.1) (coordinateHead n) = S₀)
    (hExact : ∀ i, flagPosition ((grassmannianCoordinatePlane w.val.1).map
      (parameterFrameMatrix (chevalleyDropRowFrame w.val.2) i).mulVecLin) (coordinateHead n) = K i)
    (hRegular : ∀ x : SchubertInvertibleParameters S₀ K,
      schubertFrameProjection S₀ K x.val = chevalleyDropRowFrame w.val.2 →
      ∃ D : (SchubertFrameVariable S₀ K → ℂ) ≃L[ℂ] Frames 3 n,
        HasStrictFDerivAt (schubertFrameProjection S₀ K)
          (D : (SchubertFrameVariable S₀ K → ℂ) →L[ℂ] Frames 3 n) x.val) :
    ∃ V : OpenPartialHomeomorph (headFlagIncidenceSet L p) (Frames 4 n),
      w ∈ V.source ∧ EqOn V (fun z : headFlagIncidenceSet L p ↦ z.val.2) V.source := by
  let y := w.val.2
  let H := schubertExactIncidenceHomeomorph S₀ K hS₀ (fun i ↦ (hK i).trans hS₀.symm)
  have hInv' (i : Fin 3) : (parameterFrameMatrix (chevalleyDropRowFrame y) i).det ≠ 0 := by
    fin_cases i
    · exact hInv 0
    · exact hInv 1
    · exact hInv 3
  let z : SchubertExactIncidence S₀ K p := ⟨(w.val.1,chevalleyDropRowFrame y),hInv',hAt,hExact⟩
  let x := H.symm z
  have hx : H x = z := H.apply_symm_apply _
  have hFrame : schubertFrameProjection S₀ K x.val = chevalleyDropRowFrame y :=
    congrArg (fun u : SchubertExactIncidence S₀ K p ↦ u.val.2) hx
  obtain ⟨D,hD⟩ := hRegular x hFrame
  obtain ⟨V,⟨v,hV,hv⟩,hEq⟩ := exists_openPartialHomeomorph_schubertPieriInitialHardChart
    S₀ K hK s hs hLe hSep hS₀ L hp hp₀ R hR hRef h0 h1 h2 h3 e c σ ρ hAlign hCol hRow x y
    hInv hPerm hFrame.symm D hD
  have hPoint : v = w := by
    apply Subtype.ext
    rw [hv,show schubertExactIncidenceHomeomorph S₀ K hS₀ (fun i ↦ (hK i).trans hS₀.symm) x = z from hx]
  exact ⟨V,hPoint ▸ hV,hEq⟩

end QtSelection.LR.Horn
