import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Adjacent relations among the row generators of a monomial ideal

For weakly decreasing row lengths `a`, the generator indexed by `i` is
`x^(a i) * y^i`. The relations between adjacent generators generate the
kernel of the map from the free module on the rows. The proof successively
eliminates the first row coefficient, which must be divisible by `y`.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialTangent

open MvPolynomial

variable (k : Type*) [CommRing k]

local notation "A" => MvPolynomial (Fin 2) k
local notation "x" => (X (0 : Fin 2) : A)
local notation "y" => (X (1 : Fin 2) : A)

/-- The polynomial generator of the specified row. -/
def rowPolynomial {n : ℕ} (a : Fin n → ℕ) (i : Fin n) : A :=
  x ^ a i * y ^ (i : ℕ)

/-- The evaluation map from a tuple of polynomial coefficients to its row combination. -/
def rowCombination {n : ℕ} (a : Fin n → ℕ) : (Fin n → A) →ₗ[A] A :=
  Fintype.linearCombination A (rowPolynomial k a)

@[simp]
theorem rowCombination_apply {n : ℕ} (a : Fin n → ℕ) (f : Fin n → A) :
    rowCombination k a f = ∑ i, f i * rowPolynomial k a i :=
  rfl

/-- The relation between a row and the next row. -/
def adjacentVector {n : ℕ} (a : Fin (n + 1) → ℕ) (i : Fin n) : Fin (n + 1) → A :=
  Pi.single i.castSucc y - Pi.single i.succ (x ^ (a i.castSucc - a i.succ))

theorem adjacent_relation {n : ℕ} {a : Fin (n + 1) → ℕ} (ha : Antitone a) (i : Fin n) :
    y * rowPolynomial k a i.castSucc =
      x ^ (a i.castSucc - a i.succ) * rowPolynomial k a i.succ := by
  have hs := ha (show i.castSucc ≤ i.succ from Nat.le_succ _)
  rw [rowPolynomial, rowPolynomial, Fin.val_castSucc, Fin.val_succ, pow_succ,
    ← mul_assoc (x ^ (a i.castSucc - a i.succ)), ← pow_add, Nat.sub_add_cancel hs]
  ring

@[simp]
theorem rowCombination_adjacent_zero {n : ℕ} {a : Fin (n + 1) → ℕ}
    (ha : Antitone a) (i : Fin n) :
    rowCombination k a (adjacentVector k a i) = 0 := by
  rw [adjacentVector, map_sub, rowCombination, Fintype.linearCombination_apply_single,
    Fintype.linearCombination_apply_single, smul_eq_mul, smul_eq_mul, adjacent_relation k ha,
    sub_self]

private theorem rowCombination_succ {n : ℕ} (a : Fin (n + 1) → ℕ)
    (f : Fin (n + 1) → A) :
    rowCombination k a f = f 0 * x ^ a 0 + y * rowCombination k (a ∘ Fin.succ) (f ∘ Fin.succ) := by
  rw [rowCombination_apply, Fin.sum_univ_succ, rowCombination_apply]
  simp only [rowPolynomial, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum, Function.comp_apply,
    Fin.val_succ, pow_succ]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

private def insertZero {n : ℕ} : (Fin n → A) →ₗ[A] (Fin (n + 1) → A) where
  toFun f := Fin.cons 0 f
  map_add' f g := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem insertZero_adjacent {n : ℕ} (a : Fin (n + 2) → ℕ) (i : Fin n) :
    insertZero k (adjacentVector k (a ∘ Fin.succ) i) = adjacentVector k a i.succ := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [insertZero, adjacentVector, Fin.succ_ne_zero]
  · simp [insertZero, adjacentVector, Pi.single_apply]

theorem rowCombination_ker_eq_span_adjacent [IsDomain k] {n : ℕ} (a : Fin (n + 1) → ℕ)
    (ha : Antitone a) :
    LinearMap.ker (rowCombination k a) =
      Submodule.span A (Set.range (adjacentVector k a)) := by
  apply le_antisymm
  · induction n with
    | zero =>
      intro f hf
      have hmul : f 0 * x ^ a 0 = 0 := by
        simpa [rowCombination_apply, Fin.sum_univ_one, rowPolynomial] using
          (LinearMap.mem_ker.mp hf)
      have hf0 : f 0 = 0 :=
        (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
      have hz : f = 0 := by
        funext i
        fin_cases i
        exact hf0
      rw [hz]
      exact Submodule.zero_mem _
    | succ n ih =>
      intro f hf
      let tail : Fin (n + 1) → ℕ := a ∘ Fin.succ
      have htail : Antitone tail := fun _ _ h => ha (Fin.succ_le_succ_iff.mpr h)
      have heq := LinearMap.mem_ker.mp hf
      rw [rowCombination_succ] at heq
      have hdiv : y ∣ f 0 * x ^ a 0 :=
        ⟨-rowCombination k tail (f ∘ Fin.succ), by
          rw [mul_neg, eq_neg_iff_add_eq_zero]; exact heq⟩
      have hy_prime : Prime y := MvPolynomial.X_prime
      have hy_not_dvd : ¬ y ∣ x := by simp
      have hhead : y ∣ f 0 := (hy_prime.dvd_mul.mp hdiv).resolve_right
        (fun h => hy_not_dvd (hy_prime.dvd_of_dvd_pow h))
      obtain ⟨g, hg⟩ := hhead
      let e := adjacentVector k a 0
      let reduced := f - g • e
      have hred0 : reduced 0 = 0 := by
        change f 0 - g * e 0 = 0
        rw [hg]
        simp [e, adjacentVector, mul_comm]
      have hred : rowCombination k a reduced = 0 := by
        rw [map_sub, map_smul, rowCombination_adjacent_zero k ha, smul_zero, sub_zero]
        exact LinearMap.mem_ker.mp hf
      have hredTail : rowCombination k tail (reduced ∘ Fin.succ) = 0 := by
        rw [rowCombination_succ, hred0, zero_mul, zero_add, mul_eq_zero] at hred
        exact hred.resolve_left (MvPolynomial.X_ne_zero _)
      have hmem := ih tail htail (LinearMap.mem_ker.mpr hredTail)
      have hmap : Submodule.map (insertZero k) (Submodule.span A (Set.range (adjacentVector k tail))) ≤
          Submodule.span A (Set.range (adjacentVector k a)) := by
        rw [Submodule.map_span]
        apply Submodule.span_le.mpr
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        rw [insertZero_adjacent]
        exact Submodule.subset_span (Set.mem_range_self i.succ)
      have hreduced : insertZero k (reduced ∘ Fin.succ) = reduced := by
        change Fin.cons 0 (Fin.tail reduced) = reduced
        rw [← hred0, Fin.cons_self_tail]
      have hredMem := hmap ((Submodule.mem_map).mpr ⟨_, hmem, hreduced⟩)
      have heMem : e ∈ Submodule.span A (Set.range (adjacentVector k a)) :=
        Submodule.subset_span (Set.mem_range_self 0)
      convert (Submodule.span A (Set.range (adjacentVector k a))).add_mem hredMem
        ((Submodule.span A (Set.range (adjacentVector k a))).smul_mem g heMem) using 1
      exact (sub_add_cancel f _).symm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr (rowCombination_adjacent_zero k ha i)

end QtSelection.Geometry.MonomialTangent
