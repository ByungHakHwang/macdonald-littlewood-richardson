import QtSelection.LR.Horn.Spectra.SchubertPieriInitialResidual
import QtSelection.LR.Horn.Spectra.SchubertPieriRowPolynomialSection

/-!
# Local inverse at the hard initial branch

When the hard shift is concentrated in the first column, the bottom
omitted rows read its gap variables. The row derivative is a nonzero
multiple of the resulting reindexing of coordinates.
-/

noncomputable section

open Filter Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p d m : ℕ}

private abbrev Frames (k n : ℕ) := Fin k × Fin n × Fin n → ℂ

variable (S₀ : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) (hK : ∀ i, (K i).card = p)
  (s : Fin p → Fin n)

private abbrev t := (K 1).orderEmbOfFin (hK 1)
private abbrev Params := SchubertFrameVariable S₀ K → ℂ
private abbrev Gap := PieriPivotGap s (t K hK) → ℂ

/-- With one fixed row frame, the normalized hard branch residual reads
exactly the gap coordinates assigned to its omitted rows. -/
theorem schubertPieriInitialHardResidual_central
    (hSep : ∀ i j, i < j → s i < t K hK j)
    (e : Fin m ⊕ Fin d ≃ PieriOmittedRow n (n-p+1-d)) (c : Fin m ⊕ Unit ≃ Fin p)
    (σ : Equiv.Perm (Fin n))
    (ρ : Fin d ≃ PieriPivotGap s (t K hK))
    (hAlign : ∀ i, σ (e (.inl i)).val = t K hK (c (.inl i)))
    (hCol : ∀ i, (ρ i).val.1 = c (.inr ()))
    (hRow : ∀ i, (ρ i).val.2 = σ (e (.inr i)).val)
    (x : Params S₀ K) (z : Gap K hK s) (y : Frames 4 n)
    (hPerm : parameterFrameMatrix y 2 = σ.permMatrix ℂ * parameterFrameMatrix y 1) :
    (schubertPieriSectionMatrix S₀ K hK s e c ((x,z),y)).toBlocks₁₁.det =
        (parameterFrameMatrix y 1).det ^ m ∧
      schubertPieriSectionResidual S₀ K hK s e c ((x,z),y) =
        ((parameterFrameMatrix y 1).det ^ (m+1)) • (fun i ↦ z (ρ i)) := by
  let B := (schubertFrameImageColumnPolynomial S₀ K hK 1).map (MvPolynomial.eval x)
  let A := schubertPieriShiftedColumns S₀ K hK s (x,z)
  have hB : B.submatrix (t K hK) id = 1 :=
    eval_schubertCellColumnPolynomial_pivot (K 1) (hK 1) _ x
  have hA : A.submatrix (t K hK) id = 1 := by
    ext i j
    change B (t K hK i) j +
      (if h : t K hK j < t K hK i ∧ t K hK i ≤ s j then z ⟨(j,t K hK i),h⟩ else 0) = _
    have hNo : ¬ (t K hK j < t K hK i ∧ t K hK i ≤ s j) := by
      rintro ⟨hi,hj⟩
      exact (hSep j i ((t K hK).strictMono.lt_iff_lt.mp hi)).not_ge hj
    rw [dite_eq_right hNo,add_zero]
    exact congrFun (congrFun hB i) j
  have hRead (i : Fin d) : A (σ (e (.inr i)).val) (c (.inr ())) = z (ρ i) := by
    have hLt := (ρ i).property.1
    change t K hK (ρ i).val.1 < (ρ i).val.2 at hLt
    have hZero := eval_schubertCellColumnPolynomial_above (K 1) (hK 1)
      (fun w ↦ (Sum.inr ⟨1,Sum.inl w⟩ : SchubertFrameVariable S₀ K)) x _ _ hLt
    rw [← hRow, ← hCol]
    change B (ρ i).val.2 (ρ i).val.1 +
      (if h : t K hK (ρ i).val.1 < (ρ i).val.2 ∧ (ρ i).val.2 ≤ s (ρ i).val.1 then
        z ⟨((ρ i).val.1,(ρ i).val.2),h⟩ else 0) = _
    rw [show B (ρ i).val.2 (ρ i).val.1 = 0 from hZero, dite_eq_left (ρ i).property,zero_add]
  have hEq := pieri_initial_row_residual_at_permutedFrame e c σ (parameterFrameMatrix y 1) A (t K hK) hA hAlign
  unfold schubertPieriSectionResidual schubertPieriSectionMatrix
  rw [hPerm]
  exact ⟨hEq.1, hEq.2.trans (congrArg (_ • ·) (funext hRead))⟩

/-- A regular exact hard successor produces a local inverse for the
actual four-frame projection at the hard initial branch. -/
theorem exists_openPartialHomeomorph_schubertPieriInitialHardChart
    (hs : StrictMono s) (hLe : ∀ i, t K hK i ≤ s i) (hSep : ∀ i j, i < j → s i < t K hK j)
    (hS₀ : S₀.card = p) (L : Fin 4 → Finset (Fin n)) (hp : p ≤ n) (hp₀ : 0 < p)
    (R : SchubertLabel n p) (hR : R.val = rowShape d) (hRef : S₀ = terminalSchubertReference n p)
    (h0 : L 0 = K 0) (h1 : L 1 = Finset.univ.image s)
    (h2 : L 2 = schubertLabelSlots hp (schubertLabelDual hp R)) (h3 : L 3 = K 2)
    (e : Fin m ⊕ Fin d ≃ PieriOmittedRow n (n-p+1-d)) (c : Fin m ⊕ Unit ≃ Fin p)
    (σ : Equiv.Perm (Fin n)) (ρ : Fin d ≃ PieriPivotGap s (t K hK))
    (hAlign : ∀ i, σ (e (.inl i)).val = t K hK (c (.inl i)))
    (hCol : ∀ i, (ρ i).val.1 = c (.inr ()))
    (hRow : ∀ i, (ρ i).val.2 = σ (e (.inr i)).val)
    (x : SchubertInvertibleParameters S₀ K) (y : Frames 4 n)
    (hy : ∀ j, (parameterFrameMatrix y j).det ≠ 0)
    (hPerm : parameterFrameMatrix y 2 = σ.permMatrix ℂ * parameterFrameMatrix y 1)
    (hx : chevalleyDropRowFrame y = schubertFrameProjection S₀ K x.val)
    (D : Params S₀ K ≃L[ℂ] Frames 3 n)
    (hD : HasStrictFDerivAt (schubertFrameProjection S₀ K) (D : Params S₀ K →L[ℂ] Frames 3 n) x.val) :
    ∃ V : OpenPartialHomeomorph (headFlagIncidenceSet L p) (Frames 4 n),
      (∃ w ∈ V.source, w.val =
        ((schubertExactIncidenceHomeomorph S₀ K hS₀ (fun i ↦ (hK i).trans hS₀.symm) x).val.1,y)) ∧
      EqOn V (fun z : headFlagIncidenceSet L p ↦ z.val.2) V.source := by
  let c₀ := (parameterFrameMatrix y 1).det ^ (m+1)
  have hc₀ : c₀ ≠ 0 := pow_ne_zero _ (hy 1)
  let E := (LinearEquiv.piCongrLeft' ℂ (fun _ : PieriPivotGap s (t K hK) ↦ ℂ) ρ.symm).toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.piCongrRight fun _ : Fin d ↦
      ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c₀ hc₀))
  have hE (u : Gap K hK s) : E u = c₀ • fun i ↦ u (ρ i) := by
    funext i
    change u (ρ i) * c₀ = c₀ * u (ρ i)
    exact mul_comm _ _
  have hCenter (u : Params S₀ K) (g : Gap K hK s) :=
    schubertPieriInitialHardResidual_central S₀ K hK s hSep e c σ ρ hAlign hCol hRow u g y hPerm
  have hBlock : ((x.val,0),y) ∈ schubertPieriSectionOpen S₀ K hK s e c := by
    change (schubertPieriSectionMatrix S₀ K hK s e c ((x.val,0),y)).toBlocks₁₁.det ≠ 0
    rw [(hCenter x.val 0).1]
    exact pow_ne_zero _ (hy 1)
  have hOrdinary : ∀ᶠ u in 𝓝 x.val, schubertPieriSectionResidual S₀ K hK s e c ((u,0),y) = 0 := by
    refine Eventually.of_forall fun u ↦ ?_
    rw [(hCenter u 0).2]
    exact smul_zero _
  have hGap : HasStrictFDerivAt (fun z ↦ schubertPieriSectionResidual S₀ K hK s e c ((x.val,z),y))
      (E : Gap K hK s →L[ℂ] (Fin d → ℂ)) 0 :=
    E.toContinuousLinearMap.hasStrictFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun g ↦
      (hE g).trans (hCenter x.val g).2.symm)
  obtain ⟨V,⟨w,hw,hwy⟩,hV⟩ := exists_openPartialHomeomorph_schubertPieriSectionResidual
    S₀ K hK s e c hs hLe hSep hS₀ L hp hp₀ R hR hRef h0 h1 h2 h3 x y hy hx hBlock D hD hOrdinary E hGap
  exact ⟨V,⟨w,hw,hwy⟩,hV⟩

end QtSelection.LR.Horn
