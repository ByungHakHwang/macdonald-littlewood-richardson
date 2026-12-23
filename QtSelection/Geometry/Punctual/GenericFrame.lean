module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Coordinate pivots in spaces of matrices

A linear subspace of a rectangular matrix space is coordinatized by a subset
of its matrix entries. For a square matrix space with a nonzero determinant,
these chosen entries can be set in any infinite subfield while keeping the
determinant nonzero.
-/

@[expose] public noncomputable section

namespace QtSelection.Geometry.Punctual

open Module

variable {m n L : Type*} [Field L] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private theorem dual_matrixStdBasis_apply (p : m × n) (A : Matrix m n L) :
    (Matrix.stdBasis L m n).dualBasis p A = A p.1 p.2 := by
  classical
  have h : (Matrix.stdBasis L m n).dualBasis p = Matrix.entryLinearMap L L p.1 p.2 := by
    apply (Matrix.stdBasis L m n).ext
    intro q
    rw [Basis.dualBasis_apply_self]
    change (if q = p then 1 else 0) = (Matrix.stdBasis L m n q) p.1 p.2
    rcases q with ⟨i, j⟩
    rcases p with ⟨k, l⟩
    simp only [Matrix.stdBasis_eq_single, Matrix.single_apply, Prod.mk.injEq]
  exact LinearMap.congr_fun h A

private abbrev entryDual (W : Submodule L (Matrix m n L)) (p : m × n) : Dual L W :=
  W.dualRestrict ((Matrix.stdBasis L m n).dualBasis p)

private theorem entryDual_apply (W : Submodule L (Matrix m n L)) (p : m × n) (A : W) :
    entryDual W p A = A.val p.1 p.2 := by
  exact dual_matrixStdBasis_apply p A.val

private theorem span_entryDual (W : Submodule L (Matrix m n L)) :
    Submodule.span L (Set.range (entryDual W)) = ⊤ := by
  change Submodule.span L (Set.range (W.dualRestrict ∘ (Matrix.stdBasis L m n).dualBasis)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, (Matrix.stdBasis L m n).dualBasis.span_eq,
    Submodule.map_top, LinearMap.range_eq_top.mpr Subspace.dualRestrict_surjective]

/-- Restricting the entries of a matrix to a suitable subset gives coordinates
on any linear subspace of a finite matrix space. -/
theorem exists_matrix_submodule_coordinate_equiv (W : Submodule L (Matrix m n L)) :
    ∃ (s : Finset (m × n)) (e : W ≃ₗ[L] (s → L)),
      s.card = finrank L W ∧ ∀ (A : W) (p : s), e A p = A.val p.val.1 p.val.2 := by
  classical
  have hSpan : ⊤ ≤ Submodule.span L (Set.range (entryDual W)) := (span_entryDual W).ge
  let I := ↥((linearIndepOn_empty L id).extend (Set.empty_subset (Set.range (entryDual W))))
  let b : Basis I L (Dual L W) := Basis.ofSpan hSpan
  have hPos (i : I) : ∃ p : m × n, entryDual W p = b i :=
    Basis.ofSpan_subset hSpan (Set.mem_range_self i)
  choose pos hpos using hPos
  have hInj : Function.Injective pos := fun i j h ↦
    b.injective ((hpos i).symm.trans ((congrArg (entryDual W) h).trans (hpos j)))
  let : Finite I := Finite.of_injective pos hInj
  let : Fintype I := Fintype.ofFinite I
  let s := Finset.univ.image pos
  let j := Equiv.ofBijective (fun i ↦ (⟨pos i, Finset.mem_image_of_mem pos (Finset.mem_univ i)⟩ : s))
    ⟨fun _ _ h ↦ hInj (congrArg Subtype.val h), by
      rintro ⟨p, hp⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨i, rfl⟩⟩
  let B := b.reindex j
  let e := (Module.evalEquiv L W).trans B.dualBasis.equivFun
  refine ⟨s, e, ?_, ?_⟩
  · rw [← Subspace.dual_finrank_eq, Module.finrank_eq_card_basis B, Fintype.card_coe]
  · intro A p
    have hp : pos (j.symm p) = p.val := congrArg Subtype.val (j.apply_symm_apply p)
    change B.dualBasis.equivFun (Module.evalEquiv L W A) p = A.val p.val.1 p.val.2
    rw [Basis.dualBasis_equivFun, Module.evalEquiv_apply, Module.Dual.eval_apply,
      Basis.reindex_apply, ← hpos (j.symm p), entryDual_apply, hp]

section Nonvanishing

variable {K : Type*} [Field K] [Infinite K] [Algebra K L]

/-- In a linear subspace of matrices containing an invertible matrix,
one can choose an invertible matrix whose pivot entries lie in the infinite
coefficient field. Row and column index types may be related by any equivalence. -/
theorem exists_invertible_rectangular_matrix_with_base_coordinates (reindex : m ≃ n)
    (W : Submodule L (Matrix m n L)) (hW : ∃ A : W, (A.val.submatrix id reindex).det ≠ 0) :
    ∃ (s : Finset (m × n)) (A : W),
      s.card = finrank L W ∧ (A.val.submatrix id reindex).det ≠ 0 ∧
      ∀ p ∈ s, A.val p.1 p.2 ∈ Set.range (algebraMap K L) := by
  classical
  obtain ⟨s, e, hsize, he⟩ := exists_matrix_submodule_coordinate_equiv W
  let b := Basis.ofEquivFun e
  let P : Matrix m n (MvPolynomial s L) := Matrix.of fun i j ↦
    ∑ p : s, MvPolynomial.X p * MvPolynomial.C ((b p).val i j)
  let d := (P.submatrix id reindex).det
  have hEval (A : W) : MvPolynomial.eval (e A) d = (A.val.submatrix id reindex).det := by
    change MvPolynomial.eval (e A) (P.submatrix id reindex).det = (A.val.submatrix id reindex).det
    rw [RingHom.map_det]
    congr 1
    ext i j
    change MvPolynomial.eval (e A) (∑ p : s, MvPolynomial.X p *
      MvPolynomial.C ((b p).val i (reindex j))) = A.val i (reindex j)
    simp only [map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    simpa only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Basis.ofEquivFun_repr_apply, b] using
      congrArg (fun x : W ↦ x.val i (reindex j)) (b.sum_repr A)
  have hP : d ≠ 0 := by
    obtain ⟨A, hA⟩ := hW
    intro h0
    have hx := hEval A
    rw [h0, map_zero] at hx
    exact hA hx.symm
  let S : Set L := Set.range (algebraMap K L)
  have hS : S.Infinite := Set.infinite_range_of_injective (algebraMap K L).injective
  have hex : ∃ a : s → L, (∀ p, a p ∈ S) ∧ MvPolynomial.eval a d ≠ 0 := by
    by_contra! h
    apply hP
    apply MvPolynomial.funext_set (fun _ : s ↦ S) (fun _ ↦ hS)
    intro a ha
    rw [map_zero]
    exact h a fun p ↦ ha p (Set.mem_univ p)
  obtain ⟨a, ha, hdet⟩ := hex
  let A := e.symm a
  have hA : e A = a := e.apply_symm_apply a
  refine ⟨s, A, hsize, ?_, ?_⟩
  · rw [← hEval A, hA]
    exact hdet
  · intro p hp
    rw [← he A ⟨p, hp⟩, hA]
    exact ha ⟨p, hp⟩

end Nonvanishing

end QtSelection.Geometry.Punctual
