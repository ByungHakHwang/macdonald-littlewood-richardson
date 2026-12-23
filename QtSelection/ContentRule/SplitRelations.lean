import QtSelection.ContentRule.LiftedRows

/-!
# Matrices of the generators of a lifted ideal

We regard polynomials in `x` and `y` as polynomials in `y` whose coefficients are polynomials in
`x`. The generators of the rows then form a matrix for each of the three diagrams.
-/

noncomputable section

namespace QtSelection.ContentRule

open MvPolynomial

/-- A polynomial in `x` and `y` as a polynomial in `y` over the polynomials in `x`. -/
def rowPolynomial (S : Type*) [CommRing S] :
    MvPolynomial (Fin 2) S →ₐ[S] Polynomial (Polynomial S) :=
  aeval ![Polynomial.C Polynomial.X, Polynomial.X]

variable {d : ℕ}

/-- The entry `(i, a)` is the coefficient of `y ^ a` in the polynomial `F i`. -/
def rowMatrix {S : Type*} [CommRing S] (F : ℕ → MvPolynomial (Fin 2) S) (m : ℕ) :
    Matrix (Fin m) (Fin m) (Polynomial S) :=
  .of fun i a ↦ (rowPolynomial S (F i)).coeff a

/-- The input of a variable: the first `d` variables belong to the left input. -/
def variableRole (d : ℕ) : Fin (d + d) → Role := Fin.append (fun _ ↦ .left) (fun _ ↦ .right)

/-- The exponents of the two inputs and of the output as one family. -/
def splitExponents {m : ℕ} (e K : Fin (d + d) → Fin m) : SplitIndex d → ℤ
  | ⟨.left, p⟩ => (e (Fin.castAdd d p) : ℕ)
  | ⟨.right, p⟩ => (e (Fin.natAdd d p) : ℕ)
  | ⟨.output, p⟩ => (K p : ℕ)

/-- The coefficients of the splitting, applied to generators of the output, are combinations of the
products of the generators of the inputs with coefficients in the polynomials in `x`. -/
def HasSplitRelations {S : Type*} [CommRing S] [Algebra ℂ S] (d m : ℕ)
    (A : Role → Matrix (Fin m) (Fin m) (Polynomial S)) : Prop :=
  ∀ K : Fin (d + d) → Fin m, ∃ c : (Fin (d + d) → Fin m) → Polynomial S,
    ∀ e : Fin (d + d) → Fin m,
      ∑ K' : Fin (d + d) → Fin m, (∏ v, A .output (K v) (K' v)) *
          Polynomial.C (algebraMap ℂ S (splitValue (splitExponents e K') : ℂ)) =
        ∑ e' : Fin (d + d) → Fin m, c e' * ∏ v, A (variableRole d v) (e' v) (e v)

end QtSelection.ContentRule
