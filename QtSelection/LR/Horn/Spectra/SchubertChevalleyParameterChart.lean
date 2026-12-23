import QtSelection.LR.Horn.Spectra.SchubertChevalleyFrameChart

/-!
# Polynomial coordinates for the adjacent frame chart

The additional scalar of the weak larger Schubert condition modifies
one matrix frame by a transvection. In these coordinates the image
columns used for the row determinant are polynomial.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev FrameTuple (ρ : Type*) (n : ℕ) := ρ × Fin n × Fin n → ℂ

variable {n p : ℕ} {ρ : Type*} [DecidableEq ρ]

theorem det_parameterFrameMatrix_schubertTransvectFrameTuple (j₀ j : ρ) (a b : Fin n) (h : a ≠ b)
    (c : ℂ) (x : FrameTuple ρ n) :
    (parameterFrameMatrix (schubertTransvectFrameTuple j₀ a b c x) j).det = (parameterFrameMatrix x j).det := by
  by_cases hj : j = j₀
  · subst j
    rw [parameterFrameMatrix_schubertTransvectFrameTuple_eq, Matrix.det_mul, Matrix.det_transvection_of_ne _ _ h, one_mul]
  · rw [parameterFrameMatrix_schubertTransvectFrameTuple_ne j₀ j hj]

/-- The exact image columns attached to a designated frame in the
polynomial chart, in ascending pivot order. -/
def schubertFrameImageColumnPolynomial (S₀ : Finset (Fin n)) (K : ρ → Finset (Fin n))
    (hK : ∀ j, (K j).card = p) (j : ρ) : Matrix (Fin n) (Fin p) (MvPolynomial (SchubertFrameVariable S₀ K) ℂ) :=
  schubertCellColumnPolynomial (K j) (hK j) (fun u ↦ Sum.inr ⟨j, Sum.inl u⟩)

omit [DecidableEq ρ] in
theorem range_eval_schubertFrameImageColumnPolynomial (S₀ : Finset (Fin n)) (K : ρ → Finset (Fin n))
    (hS₀ : S₀.card = p) (hK : ∀ j, (K j).card = p) (j : ρ) (z : SchubertInvertibleParameters S₀ K) :
    let H := schubertExactIncidenceHomeomorph S₀ K hS₀ (fun k ↦ (hK k).trans hS₀.symm)
    let w := H z
    ((schubertFrameImageColumnPolynomial S₀ K hK j).map (MvPolynomial.eval z.val)).mulVecLin.range =
      (grassmannianCoordinatePlane w.val.1).map (parameterFrameMatrix w.val.2 j).mulVecLin := by
  dsimp only
  let H := schubertExactIncidenceHomeomorph S₀ K hS₀ (fun k ↦ (hK k).trans hS₀.symm)
  let w := H z
  let a (u : SchubertFreeEntry (K j)) := z.val (Sum.inr ⟨j, Sum.inl u⟩)
  have ha : grassmannianSchubertEntries (K j) w.val.1 (parameterFrameMatrix w.val.2 j) = a := by
    have h := congrArg (fun v : SchubertInvertibleParameters S₀ K ↦ (fun u : SchubertFreeEntry (K j) ↦
      v.val (Sum.inr ⟨j, Sum.inl u⟩))) (H.symm_apply_apply z)
    exact h
  let W := (grassmannianCoordinatePlane w.val.1).map (parameterFrameMatrix w.val.2 j).mulVecLin
  have ha' := grassmannianSchubertEntries_eq (K j) w.val.1 (parameterFrameMatrix w.val.2 j) (w.property.2.2 j)
  have hb : a = (coordinateSchubertCellEquiv (K j)).symm ⟨W, w.property.2.2 j⟩ := ha.symm.trans ha'
  change ((schubertFrameImageColumnPolynomial S₀ K hK j).map (MvPolynomial.eval z.val)).mulVecLin.range = W
  rw [schubertFrameImageColumnPolynomial, eval_schubertCellColumnPolynomial]
  change ((schubertCellMatrix (K j) a).submatrix id ((K j).orderIsoOfFin (hK j)).toEquiv).mulVecLin.range = W
  rw [range_mulVecLin_submatrix_id_colEquiv, hb]
  exact congrArg Subtype.val ((coordinateSchubertCellEquiv (K j)).apply_symm_apply ⟨W, w.property.2.2 j⟩)

/-- The smaller polynomial chart with one scalar coordinate parametrizes
the larger weak incidence in the open chart of its smaller pivots. -/
def schubertChevalleyParameterHomeomorph (S₀ : Finset (Fin n)) (K : ρ → Finset (Fin n)) (j₀ : ρ)
    {S : Finset (Fin n)} (d : SchubertAdjacentPivot (K j₀) S p)
    (hS₀ : S₀.card = p) (hK : ∀ j, (K j).card = p) :
    SchubertInvertibleParameters S₀ K × ℂ ≃ₜ SchubertAdjacentFrameIncidence S₀ K j₀ d :=
  ((schubertExactIncidenceHomeomorph S₀ K hS₀ (fun k ↦ (hK k).trans hS₀.symm)).prodCongr
    (Homeomorph.refl ℂ)).trans (schubertAdjacentFrameIncidenceHomeomorph S₀ K j₀ d)

theorem schubertChevalleyParameterHomeomorph_plane (S₀ : Finset (Fin n)) (K : ρ → Finset (Fin n)) (j₀ : ρ)
    {S : Finset (Fin n)} (d : SchubertAdjacentPivot (K j₀) S p)
    (hS₀ : S₀.card = p) (hK : ∀ j, (K j).card = p) (z : SchubertInvertibleParameters S₀ K × ℂ) :
    (schubertChevalleyParameterHomeomorph S₀ K j₀ d hS₀ hK z).val.1 =
      (schubertExactIncidenceHomeomorph S₀ K hS₀ (fun k ↦ (hK k).trans hS₀.symm) z.1).val.1 := rfl

theorem schubertChevalleyParameterHomeomorph_frame (S₀ : Finset (Fin n)) (K : ρ → Finset (Fin n)) (j₀ : ρ)
    {S : Finset (Fin n)} (d : SchubertAdjacentPivot (K j₀) S p)
    (hS₀ : S₀.card = p) (hK : ∀ j, (K j).card = p) (z : SchubertInvertibleParameters S₀ K × ℂ) :
    (schubertChevalleyParameterHomeomorph S₀ K j₀ d hS₀ hK z).val.2 =
      schubertChevalleyFrameProjection (schubertFrameParameterPolynomial S₀ K) j₀ (d.s d.pivot) (d.t d.pivot)
        (z.1.val,z.2) := rfl

end QtSelection.LR.Horn
