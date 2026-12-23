import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.ReesAlgebra

/-!
# The grading on the Rees algebra

The degree `n` submodule consists of the monomials with coefficient in `I ^ n`.
-/

noncomputable section

open scoped DirectSum Polynomial

namespace QtSelection.Algebra.Rees

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- The degree `n` piece has all other polynomial coefficients zero. -/
def grading (n : ℕ) : Submodule R (reesAlgebra I) where
  carrier := {f | ∀ i, i ≠ n → f.val.coeff i = 0}
  zero_mem' i _ := Polynomial.coeff_zero i
  add_mem' {f g} hf hg i hi := by
    change (f.val + g.val).coeff i = 0
    rw [Polynomial.coeff_add, hf i hi, hg i hi, add_zero]
  smul_mem' r f hf i hi := by
    change (r • (f.val : R[X])).coeff i = 0
    rw [Polynomial.coeff_smul, hf i hi, smul_zero]

theorem mem_grading_iff (n : ℕ) (f : reesAlgebra I) :
    f ∈ grading I n ↔ ∀ i, i ≠ n → f.val.coeff i = 0 := Iff.rfl

/-- A polynomial monomial with coefficient in `I ^ n` as a Rees algebra element. -/
def monomial (n : ℕ) (r : R) (hr : r ∈ I ^ n) : reesAlgebra I :=
  ⟨Polynomial.monomial n r, reesAlgebra.monomial_mem.mpr hr⟩

@[simp] theorem monomial_val (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    (monomial I n r hr).val = Polynomial.monomial n r := rfl

theorem monomial_mem_grading (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    monomial I n r hr ∈ grading I n := by
  intro i hi
  exact Polynomial.coeff_monomial_of_ne r hi

theorem monomial_mul (i j : ℕ) (r s : R) (hr : r ∈ I ^ i) (hs : s ∈ I ^ j) :
    monomial I i r hr * monomial I j s hs =
      monomial I (i + j) (r * s) (by
        rw [pow_add]
        exact Ideal.mul_mem_mul hr hs) :=
  Subtype.ext (Polynomial.monomial_mul_monomial i j r s)

theorem monomial_pow (i : ℕ) (r : R) (hr : r ∈ I ^ i) (k : ℕ) :
    monomial I i r hr ^ k = monomial I (i * k) (r ^ k) (by
      rw [pow_mul]
      exact Ideal.pow_mem_pow hr k) :=
  Subtype.ext (Polynomial.monomial_pow i r k)

private abbrev termAt (n : ℕ) (f : reesAlgebra I) : grading I n :=
  ⟨monomial I n (f.val.coeff n) (f.property n), monomial_mem_grading I n _ _⟩

theorem monomial_coeff_eq_of_mem_grading {n : ℕ} {f : reesAlgebra I} (hf : f ∈ grading I n) :
    monomial I n (f.val.coeff n) (f.property n) = f := by
  apply Subtype.ext
  apply Polynomial.ext
  intro i
  by_cases hi : i = n
  · subst i
    exact Polynomial.coeff_monomial_same n _
  · exact (Polynomial.coeff_monomial_of_ne _ hi).trans ((mem_grading_iff I n f).mp hf i hi).symm

instance : SetLike.GradedMonoid (grading I) where
  one_mem := by
    intro i hi
    change (1 : R[X]).coeff i = 0
    rw [Polynomial.coeff_one, ite_eq_right hi]
  mul_mem := by
    intro i j f g hf hg
    rw [← monomial_coeff_eq_of_mem_grading I hf, ← monomial_coeff_eq_of_mem_grading I hg, monomial_mul]
    exact monomial_mem_grading I _ _ _

private def decomposeFun (f : reesAlgebra I) : ⨁ i, grading I i :=
  ∑ i ∈ f.val.support, DirectSum.of (fun i ↦ grading I i) i (termAt I i f)

private theorem termAt_eq_zero {i : ℕ} {f : reesAlgebra I} (h : f.val.coeff i = 0) :
    termAt I i f = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  change Polynomial.monomial i (f.val.coeff i) = 0
  rw [h, map_zero]

private theorem decomposeFun_apply (f : reesAlgebra I) (n : ℕ) :
    decomposeFun I f n = termAt I n f := by
  rw [decomposeFun, DirectSum.sum_apply, Finset.sum_eq_single n]
  · exact DirectSum.of_eq_same n _
  · intro i _ hi
    exact DirectSum.of_eq_of_ne i n _ hi.symm
  · intro hn
    rw [termAt_eq_zero I (Polynomial.notMem_support_iff.mp hn), map_zero]
    rfl

private def decomposeAddHom : reesAlgebra I →+ ⨁ i, grading I i where
  toFun := decomposeFun I
  map_zero' := by
    apply DFinsupp.ext
    intro n
    rw [decomposeFun_apply]
    exact termAt_eq_zero I (Polynomial.coeff_zero n)
  map_add' f g := by
    apply DFinsupp.ext
    intro n
    change decomposeFun I (f + g) n = decomposeFun I f n + decomposeFun I g n
    rw [decomposeFun_apply, decomposeFun_apply, decomposeFun_apply]
    apply Subtype.ext
    apply Subtype.ext
    exact (congrArg (Polynomial.monomial n) (Polynomial.coeff_add f.val g.val n)).trans (map_add _ _ _)

private theorem decomposeAddHom_left_inverse :
    (DirectSum.coeAddMonoidHom (grading I)).comp (decomposeAddHom I) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro f
  change DirectSum.coeAddMonoidHom (grading I) (decomposeFun I f) = f
  rw [decomposeFun, map_sum]
  simp only [DirectSum.coeAddMonoidHom_of]
  exact (reesAlgebra.as_sum_support f).symm

private theorem decomposeAddHom_right_inverse :
    (decomposeAddHom I).comp (DirectSum.coeAddMonoidHom (grading I)) = AddMonoidHom.id _ := by
  apply DirectSum.addHom_ext
  intro i f
  change decomposeFun I ((DirectSum.coeAddMonoidHom (grading I)) (DirectSum.of _ i f)) = DirectSum.of _ i f
  rw [DirectSum.coeAddMonoidHom_of]
  apply DFinsupp.ext
  intro j
  rw [decomposeFun_apply]
  by_cases h : j = i
  · subst j
    rw [DirectSum.of_eq_same]
    exact Subtype.ext (monomial_coeff_eq_of_mem_grading I f.property)
  · rw [DirectSum.of_eq_of_ne i j _ h]
    exact termAt_eq_zero I ((mem_grading_iff I i f.val).mp f.property j h)

/-- Polynomial degree gives a graded `R`-algebra structure on the Rees algebra. -/
instance gradedAlgebra : GradedAlgebra (grading I) where
  toDecomposition := DirectSum.Decomposition.ofAddHom (grading I) (decomposeAddHom I)
    (decomposeAddHom_left_inverse I) (decomposeAddHom_right_inverse I)

/-- Projection to degree `n` extracts the corresponding single polynomial term. -/
theorem proj_eq_monomial (n : ℕ) (f : reesAlgebra I) :
    GradedRing.proj (grading I) n f = monomial I n (f.val.coeff n) (f.property n) := by
  change (decomposeFun I f n).val = _
  exact congrArg Subtype.val (decomposeFun_apply I f n)

end QtSelection.Algebra.Rees
