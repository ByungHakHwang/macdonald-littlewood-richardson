import Mathlib.RingTheory.Ideal.Operations

/-!
# Graph equations for separated support blocks

Cross-block coprimeness makes the disjoint-union equation equivalent
to the same equation on each support block. The statement permits empty
input pieces, represented by the unit ideal.
-/

namespace QtSelection.Geometry.HamiltonianFlow

variable {R ι : Type*} [CommRing R]

private theorem coprime_finsetInf {I : Ideal R} {J : ι → Ideal R} {s : Finset ι}
    (h : ∀ j ∈ s, IsCoprime I (J j)) : IsCoprime I (s.inf J) := by
  rw [Finset.inf_eq_iInf]
  exact Ideal.isCoprime_biInf h

private theorem separatedInf_le_component {s : Finset ι} {A B : ι → Ideal R}
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (A i) (B j))
    (heq : s.inf A = s.inf B) {i : ι} (hi : i ∈ s) :
    A i ≤ B i := by
  classical
  let J := (s.erase i).inf A
  have hJ : IsCoprime (B i) J := coprime_finsetInf fun j hj ↦
    (h j (Finset.mem_of_mem_erase hj) i hi (Finset.ne_of_mem_erase hj)).symm
  have hSplit : A i ⊓ J = s.inf A := by
    rw [← Finset.inf_insert, Finset.insert_erase hi]
  have hInter : A i ⊓ J ≤ B i := by
    rw [hSplit, heq]
    exact Finset.inf_le hi
  calc
    A i = A i * (J ⊔ B i) := by rw [hJ.symm.sup_eq, Ideal.mul_top]
    _ = A i * J ⊔ A i * B i := Ideal.mul_sup _ _ _
    _ ≤ B i := sup_le (Ideal.mul_le_inf.trans hInter) Ideal.mul_le_right

private theorem coprime_inf_left {I J L : Ideal R}
    (hI : IsCoprime I L) (hJ : IsCoprime J L) : IsCoprime (I ⊓ J) L :=
  Ideal.isCoprime_iff_codisjoint.mpr ((hI.mul_left hJ).codisjoint.mono_left Ideal.mul_le_inf)

/-- In the open where different support blocks are mutually disjoint, the
global disjoint-union condition and the blockwise conditions agree. -/
theorem disjointUnionCondition_iff_of_separated
    (s : Finset ι) (A B C : ι → Ideal R)
    (hAB : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (A i) (B j))
    (hAC : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (A i) (C j))
    (hBC : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (B i) (C j)) :
    (IsCoprime (s.inf A) (s.inf B) ∧ s.inf C = s.inf A ⊓ s.inf B) ↔
      ∀ i ∈ s, IsCoprime (A i) (B i) ∧ C i = A i ⊓ B i := by
  let D : ι → Ideal R := fun i ↦ A i ⊓ B i
  have hInf : s.inf D = s.inf A ⊓ s.inf B := by
    refine le_antisymm (le_inf ?_ ?_) (Finset.le_inf ?_)
    · exact Finset.le_inf fun i hi ↦ (Finset.inf_le (f := D) hi).trans inf_le_left
    · exact Finset.le_inf fun i hi ↦ (Finset.inf_le (f := D) hi).trans inf_le_right
    · intro i hi
      exact inf_le_inf (Finset.inf_le hi) (Finset.inf_le hi)
  have hDC (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (hij : i ≠ j) :
      IsCoprime (D i) (C j) :=
    coprime_inf_left (hAC i hi j hj hij) (hBC i hi j hj hij)
  constructor
  · rintro ⟨hc, he⟩ i hi
    have he' : s.inf D = s.inf C := hInf.trans he.symm
    refine ⟨Ideal.isCoprime_iff_codisjoint.mpr
      (hc.codisjoint.mono (Finset.inf_le hi) (Finset.inf_le hi)), ?_⟩
    exact (separatedInf_le_component
      (fun j hj k hk hjk ↦ (hDC k hk j hj hjk.symm).symm) he'.symm hi).antisymm
      (separatedInf_le_component hDC he' hi)
  · intro h
    have hRow (i : ι) (hi : i ∈ s) : IsCoprime (A i) (s.inf B) := by
      apply coprime_finsetInf
      intro j hj
      by_cases e : i = j
      · subst j
        exact (h i hi).1
      · exact hAB i hi j hj e
    refine ⟨(coprime_finsetInf fun i hi ↦ (hRow i hi).symm).symm, ?_⟩
    rw [← hInf]
    exact Finset.inf_congr rfl fun i hi ↦ (h i hi).2

end QtSelection.Geometry.HamiltonianFlow
