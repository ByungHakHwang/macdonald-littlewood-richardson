module

public import Mathlib.Algebra.Module.PID
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Jordan bases of nilpotent endomorphisms

The polynomial module associated to a nilpotent endomorphism is primary at
`X`. The structure theorem over the polynomial PID gives the Jordan chains.
-/

public section

noncomputable section

open scoped DirectSum Polynomial
open Module Polynomial

namespace QtSelection.Geometry.Punctual

variable (K : Type*) [Field K]

private abbrev Truncated (k : ℕ) := K[X] ⧸ (Ideal.span {((X : K[X]) ^ k)})

private def truncatedBasis (k : ℕ) : Basis (Fin k) K (Truncated K k) :=
  ((AdjoinRoot.powerBasis' (monic_X.pow k : ((X : K[X]) ^ k).Monic)).basis).reindex
    (finCongr (natDegree_X_pow k))

private theorem truncatedBasis_apply (k : ℕ) (j : Fin k) :
    truncatedBasis K k j = AdjoinRoot.mk ((X : K[X]) ^ k) (X ^ (j : ℕ)) := by
  let p := AdjoinRoot.powerBasis' (monic_X.pow k : ((X : K[X]) ^ k).Monic)
  let e : Fin p.dim ≃ Fin k := finCongr (show p.dim = k from natDegree_X_pow k)
  calc
    _ = p.basis (e.symm j) := p.basis.reindex_apply e j
    _ = p.gen ^ (e.symm j : ℕ) := p.basis_eq_pow _
    _ = _ := by
      change AdjoinRoot.root ((X : K[X]) ^ k) ^ (j : ℕ) = _
      rw [← AdjoinRoot.mk_X, ← map_pow]

private def sumBasis {d : ℕ} (size : Fin d → ℕ) :
    Basis (Σ i, Fin (size i)) K (⨁ i, Truncated K (size i)) :=
  Basis.ofEquivFun <|
    (DirectSum.linearEquivFunOnFintype K _ _).trans <|
      (LinearEquiv.piCongrRight fun i ↦ (truncatedBasis K (size i)).equivFun).trans
        (LinearEquiv.piCurry K fun _ _ ↦ K).symm

private theorem sumBasis_apply {d : ℕ} (size : Fin d → ℕ) (i : Fin d) (j : Fin (size i)) :
    sumBasis K size ⟨i, j⟩ =
      DirectSum.lof K[X] _ (fun i ↦ Truncated K (size i)) i (truncatedBasis K (size i) j) := by
  classical
  let f := DirectSum.linearEquivFunOnFintype K _ (fun i ↦ Truncated K (size i))
  let g := LinearEquiv.piCongrRight fun i ↦ (truncatedBasis K (size i)).equivFun
  let h := LinearEquiv.piCurry K fun (a : Fin d) (_ : Fin (size a)) ↦ K
  change (Basis.ofEquivFun (f.trans (g.trans h.symm))) ⟨i, j⟩ = _
  rw [Basis.coe_ofEquivFun]
  apply (f.trans (g.trans h.symm)).injective
  rw [LinearEquiv.apply_symm_apply]
  funext ⟨a, b⟩
  change (Pi.single ⟨i, j⟩ 1 : (Σ i, Fin (size i)) → K) ⟨a, b⟩ =
    (truncatedBasis K (size a)).equivFun
      ((DirectSum.lof K[X] _ (fun i ↦ Truncated K (size i)) i
        (truncatedBasis K (size i) j)) a) b
  by_cases ha : a = i
  · subst a
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
    by_cases hb : b = j
    · subst b
      simp
    · rw [Pi.single_eq_of_ne (by simpa using hb)]
      simp [Ne.symm hb]
  · rw [Pi.single_eq_of_ne (fun hEq ↦ ha (congrArg Sigma.fst hEq)),
      DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ ha, map_zero]
    rfl

private theorem X_smul_truncatedBasis (k : ℕ) (j : Fin k) :
    (X : K[X]) • truncatedBasis K k j =
      if h : (j : ℕ) + 1 < k then truncatedBasis K k ⟨(j : ℕ) + 1, h⟩ else 0 := by
  rw [truncatedBasis_apply]
  change AdjoinRoot.mk ((X : K[X]) ^ k) (X * X ^ (j : ℕ)) = _
  rw [← pow_succ']
  split
  · rw [truncatedBasis_apply]
  · have hj : (j : ℕ) + 1 = k := by omega
    rw [hj, AdjoinRoot.mk_self]
    rfl

private theorem exists_jordan_basis_of_nilpotent_aux {V : Type*} [AddCommGroup V]
    [Module K V] [Module.Finite K V] (T : Module.End K V) (hT : IsNilpotent T) :
    ∃ (d : ℕ) (size : Fin d → ℕ) (b : Basis (Σ i, Fin (size i)) K V),
      ∀ (i : Fin d) (j : Fin (size i)), T (b ⟨i, j⟩) =
        if h : (j : ℕ) + 1 < size i then b ⟨i, ⟨(j : ℕ) + 1, h⟩⟩ else 0 := by
  classical
  have hPrimary : Module.IsTorsion' (Module.AEval' T) (Submonoid.powers (X : K[X])) := by
    apply (Submodule.isTorsion'_powers_iff _).mpr
    obtain ⟨k, hk⟩ := hT
    intro v
    obtain ⟨w, rfl⟩ := (Module.AEval'.of T).surjective v
    exact ⟨k, by rw [Module.AEval'.X_pow_smul_of, hk, zero_smul, map_zero]⟩
  obtain ⟨d, size, ⟨e⟩⟩ := Module.torsion_by_prime_power_decomposition irreducible_X hPrimary
  let e' : Module.AEval' T ≃ₗ[K[X]] ⨁ i, Truncated K (size i) := e
  let f : (⨁ i, Truncated K (size i)) ≃ₗ[K] V :=
    (e'.symm.restrictScalars K).trans (Module.AEval'.of T).symm
  let b := (sumBasis K size).map f
  refine ⟨d, size, b, fun i j ↦ ?_⟩
  have hIntertwine (v : ⨁ i, Truncated K (size i)) : T (f v) = f ((X : K[X]) • v) := by
    change T ((Module.AEval'.of T).symm (e'.symm v)) =
      (Module.AEval'.of T).symm (e'.symm ((X : K[X]) • v))
    rw [map_smul, Module.AEval'.of_symm_X_smul]
  rw [show b ⟨i, j⟩ = f (sumBasis K size ⟨i, j⟩) from Basis.map_apply _ _ _,
    hIntertwine, sumBasis_apply, ← map_smul, X_smul_truncatedBasis]
  split
  · rw [show b ⟨i, ⟨(j : ℕ) + 1, ‹_›⟩⟩ =
        f (sumBasis K size ⟨i, ⟨(j : ℕ) + 1, ‹_›⟩⟩) from Basis.map_apply _ _ _,
      sumBasis_apply]
  · simp

/-- Every nilpotent endomorphism admits a basis made of nonempty Jordan chains.
The position index starts at zero and the endomorphism advances it by one until
the end of the block. -/
theorem exists_jordan_basis_of_nilpotent {V : Type*} [AddCommGroup V]
    [Module K V] [Module.Finite K V] (T : Module.End K V) (hT : IsNilpotent T) :
    ∃ (d : ℕ) (size : Fin d → ℕ) (b : Basis (Σ i, Fin (size i)) K V),
      (∀ i, 0 < size i) ∧ ∀ (i : Fin d) (j : Fin (size i)), T (b ⟨i, j⟩) =
        if h : (j : ℕ) + 1 < size i then b ⟨i, ⟨(j : ℕ) + 1, h⟩⟩ else 0 := by
  obtain ⟨d, size, b, hShift⟩ := exists_jordan_basis_of_nilpotent_aux K T hT
  let I := {i : Fin d // 0 < size i}
  let e := (Fintype.equivFin I).symm
  let size' : Fin (Fintype.card I) → ℕ := fun i ↦ size (e i).val
  let f : (Σ i, Fin (size' i)) ≃ (Σ i, Fin (size i)) :=
    (Equiv.sigmaCongrLeft e).trans (Equiv.sigmaSubtypeEquivOfSubset (fun i ↦ Fin (size i))
      (fun i ↦ 0 < size i) fun _ j ↦ Nat.zero_lt_of_lt j.isLt)
  let b' := b.reindex f.symm
  have hBasis (i : Fin (Fintype.card I)) (j : Fin (size' i)) :
      b' ⟨i, j⟩ = b ⟨(e i).val, j⟩ := by
    change b.reindex f.symm ⟨i, j⟩ = _
    rw [Basis.reindex_apply, Equiv.symm_symm]
    rfl
  refine ⟨Fintype.card I, size', b', fun i ↦ (e i).prop, fun i j ↦ ?_⟩
  simpa only [hBasis] using hShift (e i).val j

/-- The lengths of the chains of a Jordan basis sum to the ambient dimension. -/
theorem jordan_block_lengths_sum {V : Type*} [AddCommGroup V] [Module K V]
    {d : ℕ} {size : Fin d → ℕ} (b : Basis (Σ i, Fin (size i)) K V) :
    ∑ i, size i = Module.finrank K V := by
  rw [Module.finrank_eq_card_basis b, Fintype.card_sigma]
  simp

end QtSelection.Geometry.Punctual
