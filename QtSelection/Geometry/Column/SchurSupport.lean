module

public import QtSelection.Geometry.Column.CompleteSymmetric
public import PartitionDivision.TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HsymmPart
public import PartitionDivision.TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Branching
public import PartitionDivision.TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Schur polynomial support on selected coinvariant variables

The complete homogeneous products indexed by partitions expand in Schur
polynomials by the upper triangular Kostka matrix. On selected labels, a
complete homogeneous product vanishes whenever its first part is larger than
the complement. Kostka triangularity yields the same bound for Schur polynomials.
-/

@[expose] public section

noncomputable section

open scoped TauCeti.PartitionLex

namespace QtSelection.Geometry.Column

open TauCeti

private theorem firstRow_le_of_dominates {d : ℕ} {μ ν : d.Partition}
    (h : Dominates μ ν) : (YoungDiagram.ofPartition ν).rowLen 0 ≤
      (YoungDiagram.ofPartition μ).rowLen 0 := by
  have he (l : List ℕ) : (l.take 1).sum = l.getD 0 0 := by
    cases l <;> simp
  simpa only [YoungDiagram.rowLen_ofPartition, he] using (dominates_iff.mp h 1)

private theorem firstRow_mem_parts {d : ℕ} (μ : d.Partition)
    (h : (YoungDiagram.ofPartition μ).rowLen 0 ≠ 0) :
    (YoungDiagram.ofPartition μ).rowLen 0 ∈ μ.parts := by
  rw [YoungDiagram.rowLen_ofPartition] at h ⊢
  have hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ∈ μ.parts.sort (· ≥ ·) := by
    generalize (μ.parts.sort (· ≥ ·)) = l at h ⊢
    cases l <;> simp_all
  exact (Multiset.mem_sort (· ≥ ·)).mp hm

/-- On any chosen set of coinvariant coordinates, a Schur polynomial
vanishes if its first row exceeds the number of unchosen coordinates. -/
theorem aeval_schur_selected_eq_zero (K : Type*) [CommRing K] (n : ℕ)
    (s : Finset (Fin n)) {d : ℕ} (μ : d.Partition)
    (h : n - s.card < (YoungDiagram.ofPartition μ).rowLen 0) :
    MvPolynomial.aeval (R := K) (fun i : ↥s ↦ coordinate K n i.val)
      (schurPoly ↥s K μ) = 0 := by
  let ev := MvPolynomial.aeval (R := K) (fun i : ↥s ↦ coordinate K n i.val)
  change ev (schurPoly ↥s K μ) = 0
  induction μ using (wellFounded_gt : WellFounded ((· > ·) : d.Partition → d.Partition → Prop)).induction with
  | h μ ih =>
    have hzero : ev (MvPolynomial.hsymmPart ↥s K μ) = 0 := by
      let r := (YoungDiagram.ofPartition μ).rowLen 0
      have hr : r ∈ μ.parts := firstRow_mem_parts μ (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
      rw [MvPolynomial.hsymmPart, map_multiset_prod, Multiset.map_map]
      exact Multiset.prod_eq_zero (Multiset.mem_map.mpr
        ⟨r, hr, aeval_hsymm_selected_eq_zero K n s r h⟩)
    rw [hsymmPart_eq_sum_kostkaNumber_smul_schurPoly, map_sum, Finset.sum_eq_single μ] at hzero
    · simpa only [kostkaNumber_self, Nat.cast_one, one_smul] using hzero
    · intro ν _ hne
      by_cases hv : kostkaNumber ν μ = 0
      · simp [hv]
      · have hd := dominates_of_kostkaNumber_ne_zero hv
        have hl : μ < ν := lt_of_le_of_ne (lex_le_of_dominates hd) (Ne.symm hne)
        have hw : n - s.card < (YoungDiagram.ofPartition ν).rowLen 0 :=
          h.trans_le (firstRow_le_of_dominates hd)
        rw [map_smul, ih ν hl hw, smul_zero]
    · simp

/-- Adding `r` arbitrary letters moves a first-row bound to row `r` (zero indexed). -/
theorem aeval_diagramSchurPoly_eq_zero_of_rowLen {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] (e r b : ℕ) (y : Fin (e + r) → A)
    (hy : ∀ ν : YoungDiagram, b < ν.rowLen 0 →
      MvPolynomial.aeval (fun i : Fin e ↦ y (i.castAdd r)) (diagramSchurPoly e K ν) = 0)
    (μ : YoungDiagram) (hμ : b < μ.rowLen r) :
    MvPolynomial.aeval y (diagramSchurPoly (e + r) K μ) = 0 := by
  induction r generalizing μ with
  | zero =>
    exact hy μ hμ
  | succ r ih =>
    have hbranch :=
      aeval_snoc_diagramSchurPoly (R := K) (e + r) μ (Fin.init y) (y (Fin.last (e + r)))
    rw [Fin.snoc_init_self] at hbranch
    refine hbranch.trans (Finset.sum_eq_zero fun ν hν ↦ ?_)
    have hinterlace := (YoungDiagram.mem_interlacingShapes.mp hν).1.rowLen_succ_le r
    rw [ih (Fin.init y) (by simpa only [Fin.init, Fin.castSucc_castAdd] using hy)
      ν (hμ.trans_le hinterlace), mul_zero]

/-- If a Schur polynomial is evaluated at selected coinvariant coordinates and
at `r` arbitrary additional letters, it vanishes when the length of row `r`
(zero indexed) exceeds the number of unselected coinvariant coordinates. -/
theorem aeval_diagramSchurPoly_selected_additional_eq_zero {K A : Type*} [CommRing K]
    [CommRing A] [Algebra K A] (n : ℕ) (f : Coinvariant K n →ₐ[K] A)
    (s : Finset (Fin n)) (r : ℕ) (e : Fin s.card ≃ ↥s) (y : Fin (s.card + r) → A)
    (hy : ∀ i : Fin s.card, y (i.castAdd r) = f (coordinate K n (e i).val))
    (μ : YoungDiagram) (hμ : n - s.card < μ.rowLen r) :
    MvPolynomial.aeval (R := K) y (diagramSchurPoly (s.card + r) K μ) = 0 := by
  refine aeval_diagramSchurPoly_eq_zero_of_rowLen s.card r _ y (fun ν hν ↦ ?_) μ hμ
  have heq : schurPoly ↥s K (shapePartition ν) =
      MvPolynomial.rename e (diagramSchurPoly s.card K ν) := by
    rw [schurPoly_eq_rename, ofPartition_shapePartition,
      ← rename_diagramSchurPoly (R := K) ν (e.trans (Fintype.equivFin ↥s)),
      MvPolynomial.rename_rename]
    have hcomp : (Fintype.equivFin ↥s).symm ∘ (e.trans (Fintype.equivFin ↥s)) = ⇑e := by
      funext i
      simp
    rw [hcomp]
  have hshape : n - s.card < (YoungDiagram.ofPartition (shapePartition ν)).rowLen 0 := by
    rwa [ofPartition_shapePartition]
  have hv := aeval_schur_selected_eq_zero K n s (shapePartition ν) hshape
  rw [heq, MvPolynomial.aeval_rename] at hv
  have hy' : (fun i : Fin s.card ↦ y (i.castAdd r)) =
      f ∘ ((fun i : ↥s ↦ coordinate K n i.val) ∘ e) := funext hy
  rw [hy']
  have hc := MvPolynomial.comp_aeval_apply
    (f := (fun i : ↥s ↦ coordinate K n i.val) ∘ e) f (diagramSchurPoly s.card K ν)
  rw [hv, map_zero] at hc
  exact hc.symm

end QtSelection.Geometry.Column
