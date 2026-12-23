import QtSelection.Geometry.MonomialTangent.Basis
import QtSelection.Geometry.MonomialTangent.Readings

/-!
# Interpretation of row readings in the diagram quotient

The coefficient at each row specifies a class of a shifted monomial.
The adjacent relation between two row values imposes equality of their
coefficients precisely when the common shifted target is standard.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialTangent

open MvPolynomial

variable (k : Type*) [CommRing k] (μ : YoungDiagram) (j l : ℕ)

local notation "A" => MvPolynomial (Fin 2) k
local notation "I" => diagramIdeal k μ
local notation "Q" => A ⧸ I
local notation "x" => (X (0 : Fin 2) : A)
local notation "y" => (X (1 : Fin 2) : A)

/-- The standard cell reached by the shift, when the row has an eligible target. -/
def targetCell (i : ℕ) (h : Eligible μ j l i) : StandardCell μ :=
  ⟨(i + l, μ.rowLen i - j), YoungDiagram.mem_iff_lt_rowLen.mpr h.2⟩

/-- The class of the shifted monomial, with coefficient supplied by the row reading. -/
def arrowValue (f : ℕ → k) (i : ℕ) : Q :=
  Ideal.Quotient.mk I (monomial (cellExponent (i + l, μ.rowLen i - j)) (f i))

@[simp] theorem arrowValue_at_target (f : ℕ → k) (i : ℕ) (h : Eligible μ j l i) :
    quotientCoefficients k μ (arrowValue k μ j l f i) (targetCell μ j l i h) = f i := by
  simp [arrowValue, targetCell]

@[simp] theorem arrowValue_zero_reading (f : ℕ → k) (i : ℕ) (hi : f i = 0) :
    arrowValue k μ j l f i = 0 := by
  simp [arrowValue, hi]

@[simp] theorem arrowValue_add (f g : ℕ → k) (i : ℕ) :
    arrowValue k μ j l (f + g) i = arrowValue k μ j l f i + arrowValue k μ j l g i := by
  simp [arrowValue]

@[simp] theorem arrowValue_smul (s : k) (f : ℕ → k) (i : ℕ) :
    arrowValue k μ j l (s • f) i = s • arrowValue k μ j l f i := by
  change Ideal.Quotient.mkₐ k I
      (monomial (cellExponent (i + l, μ.rowLen i - j)) (s • f i)) =
    s • Ideal.Quotient.mkₐ k I (monomial (cellExponent (i + l, μ.rowLen i - j)) (f i))
  rw [map_smul, map_smul]

/-- The standard monomial after applying the vertical variable, when it is standard. -/
private def adjacentExponent (i : ℕ) : Exponent :=
  cellExponent (i + l + 1, μ.rowLen i - j)

private theorem adjacent_left (f : ℕ → k) (i : ℕ) :
    y • arrowValue k μ j l f i =
      Ideal.Quotient.mk I (monomial (adjacentExponent μ j l i) (f i)) := by
  have hexp : Finsupp.single (1 : Fin 2) 1 + cellExponent (i + l, μ.rowLen i - j) =
      adjacentExponent μ j l i := by
    ext d
    fin_cases d <;> simp [adjacentExponent, Finsupp.add_apply, Nat.add_comm]
  rw [arrowValue, X, smul_quotient_monomial, one_mul, hexp]

private theorem adjacent_right (f : ℕ → k)
    (off : ∀ i, ¬ Eligible μ j l i → f i = 0) (i : ℕ) :
    x ^ (μ.rowLen i - μ.rowLen (i + 1)) • arrowValue k μ j l f (i + 1) =
      Ideal.Quotient.mk I (monomial (adjacentExponent μ j l i) (f (i + 1))) := by
  by_cases hw : j ≤ μ.rowLen (i + 1)
  · have hr := μ.rowLen_anti i (i + 1) (Nat.le_succ i)
    have hsub : μ.rowLen i - μ.rowLen (i + 1) + (μ.rowLen (i + 1) - j) =
        μ.rowLen i - j := by omega
    have hexp : Finsupp.single (0 : Fin 2) (μ.rowLen i - μ.rowLen (i + 1)) +
          cellExponent (i + 1 + l, μ.rowLen (i + 1) - j) =
        adjacentExponent μ j l i := by
      ext d
      fin_cases d <;> simp [adjacentExponent, Finsupp.add_apply, hsub, Nat.add_right_comm i 1 l]
    rw [arrowValue, X_pow_eq_monomial, smul_quotient_monomial, one_mul, hexp]
  · rw [arrowValue, off (i + 1) fun h => hw h.1]
    simp

/-- For readings supported on the eligible rows, the adjacent equation in the actual
quotient is equivalent to equality of the readings on a link. -/
theorem adjacent_arrowValue_iff (f : ℕ → k)
    (off : ∀ i, ¬ Eligible μ j l i → f i = 0) (i : ℕ) :
    y • arrowValue k μ j l f i =
        x ^ (μ.rowLen i - μ.rowLen (i + 1)) • arrowValue k μ j l f (i + 1) ↔
      (Link μ j l i → f i = f (i + 1)) := by
  rw [adjacent_left, adjacent_right k μ j l f off]
  constructor
  · intro he hLink
    have hc : (i + l + 1, μ.rowLen i - j) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hLink.2
    let c : StandardCell μ := ⟨_, hc⟩
    have hcoeff := congrArg (fun v => quotientCoefficients k μ v c) he
    simpa [c, adjacentExponent] using hcoeff
  · intro hRead
    by_cases hw : j ≤ μ.rowLen i
    · by_cases hc : (i + l + 1, μ.rowLen i - j) ∈ μ
      · rw [hRead ⟨hw, YoungDiagram.mem_iff_lt_rowLen.mp hc⟩]
      · have hexp : ((adjacentExponent μ j l i) 1, (adjacentExponent μ j l i) 0) ∉ μ := by
          simpa [adjacentExponent] using hc
        rw [quotient_monomial_eq_zero_of_notMem k μ _ _ hexp,
          quotient_monomial_eq_zero_of_notMem k μ _ _ hexp]
    · have hr := μ.rowLen_anti i (i + 1) (Nat.le_succ i)
      rw [off i fun he => hw he.1, off (i + 1) fun he => hw (he.1.trans hr)]

/-- A horizontal power changes the shift by the corresponding amount and leaves
the assigned coefficient unchanged. The width condition handles shifts that
would require negative exponents. -/
theorem horizontal_smul_arrowValue (m : ℕ) (f : ℕ → k)
    (off : ∀ i, ¬ Eligible μ (j + m) l i → f i = 0) (i : ℕ) :
    x ^ m • arrowValue k μ (j + m) l f i = arrowValue k μ j l f i := by
  by_cases hw : j + m ≤ μ.rowLen i
  · have hsub : m + (μ.rowLen i - (j + m)) = μ.rowLen i - j := by omega
    have hexp : Finsupp.single (0 : Fin 2) m +
          cellExponent (i + l, μ.rowLen i - (j + m)) =
        cellExponent (i + l, μ.rowLen i - j) := by
      ext d
      fin_cases d <;> simp [Finsupp.add_apply, hsub]
    rw [arrowValue, X_pow_eq_monomial, smul_quotient_monomial, one_mul, hexp, arrowValue]
  · rw [arrowValue_zero_reading _ _ _ _ _ _ (off i fun h => hw h.1),
      arrowValue_zero_reading _ _ _ _ _ _ (off i fun h => hw h.1), smul_zero]

end QtSelection.Geometry.MonomialTangent
