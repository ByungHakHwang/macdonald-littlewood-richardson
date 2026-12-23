import QtSelection.ContentRule.Enlarged
import QtSelection.ContentRule.Readings

/-!
# Coefficients of a splitting of the variables

A Schur polynomial in `2 d` variables is expanded in products of Schur polynomials in two sets of
`d` variables. We define the coefficients for arbitrary sequences of exponents, a second derivative
of them with respect to two vectors on the rows, the form that compares such vectors, and the points
of the union graph over an algebra.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset MvPolynomial TauCeti Geometry Geometry.Replication Geometry.HamiltonianFlow
  Geometry.MonomialChart.Atlas

/-- The number of exponents of a diagram: `d` for the inputs and `2 d` for the output. -/
def splitWidth (d : ℕ) : Role → ℕ
  | .output => d + d
  | _ => d

/-- The indices of the exponents of the three diagrams. -/
abbrev SplitIndex (d : ℕ) := (r : Role) × Fin (splitWidth d r)

/-- The sign is `1` for the inputs and `-1` for the output. -/
def roleSign : Role → ℤ
  | .output => -1
  | _ => 1

variable {d N : ℕ}

/-- The coefficient of the product of the Schur polynomials with the exponents `τ` of the inputs in
the Schur polynomial with the exponents `τ` of the output. A permutation of the exponents of one
diagram gives its sign, and repeated or negative exponents give zero. -/
def splitValue (τ : SplitIndex d → ℤ) : ℚ :=
  if (∀ p, 0 ≤ τ ⟨.left, p⟩) ∧ ∀ p, 0 ≤ τ ⟨.right, p⟩ then
    (exponentSchur (d := d + d) (fun p ↦ τ ⟨.output, p⟩) *
      rename (Fin.castAdd d) (vandermonde d ℚ) *
      rename (Fin.natAdd d) (vandermonde d ℚ)).coeff
        (Finsupp.equivFunOnFinite.symm (Fin.append (fun p : Fin d ↦ (τ ⟨.left, p⟩).toNat)
          fun p : Fin d ↦ (τ ⟨.right, p⟩).toNat))
  else 0

/-- The value of a vector on the rows, extended by zero. -/
def extendRow (z : Role × Fin N → ℂ) (r : Role) (i : ℤ) : ℂ :=
  if h : 0 ≤ i ∧ i.toNat < N then z (r, ⟨i.toNat, h.2⟩) else 0

/-- The value of a vector at the row `i` minus the value at the row `i + 1`. -/
def rowDrop (z : Role × Fin N → ℂ) (r : Role) (i : ℤ) : ℂ := extendRow z r i - extendRow z r (i + 1)

/-- The form `[z, w] = ∑ σ (z i - z (i + 1)) w i`, where `σ` is the sign `roleSign` of the
diagram. -/
def rowBracket (z w : Role × Fin N → ℂ) : ℂ := ∑ p, roleSign p.1 * rowDrop z p.1 (p.2 : ℕ) * w p

/-- The exponent `p` is raised by `a` if it belongs to an input and lowered by `a` if it belongs to
the output. -/
def moveExponent (τ : SplitIndex d → ℤ) (p : SplitIndex d) (a : ℤ) : SplitIndex d → ℤ :=
  τ + Pi.single p (roleSign p.1 * a)

/-- One exponent of an input is raised by `L + 1`, or one of the output is lowered by `L + 1`, with
the factor given by `w` at the smaller one of the two exponents. Then one exponent of an input is
lowered by `L`, or one of the output is raised by `L`, with the factor given by `z`. -/
def mixedValue (L : ℕ) (τ : SplitIndex d → ℤ) (z w : Role × Fin N → ℂ) : ℂ :=
  ∑ p, ∑ q, roleSign p.1 * roleSign q.1 *
    extendRow w p.1 (min (τ p) (moveExponent τ p (L + 1) p)) *
    extendRow z q.1 (min (moveExponent τ p (L + 1) q)
      (moveExponent (moveExponent τ p (L + 1)) q (-L) q)) *
    (splitValue (moveExponent (moveExponent τ p (L + 1)) q (-L)) : ℂ)

/-- The smaller one of the two exponents if the exponent `p` is moved by one. -/
def raisedIndex (τ : SplitIndex d → ℤ) (p : SplitIndex d) : ℤ := min (τ p) (moveExponent τ p 1 p)

/-- The exponents are nonnegative and decreasing for each diagram, and the size of the diagram of
the output is one more than the sum of the sizes of the diagrams of the inputs. -/
structure IsNearSplit (τ : SplitIndex d → ℤ) : Prop where
  nonneg : ∀ p, 0 ≤ τ p
  strictAnti : ∀ r, StrictAnti fun p ↦ τ ⟨r, p⟩
  degree : ∑ p, roleSign p.1 * τ p = -((d : ℤ) ^ 2 + 1)

/-- The signed sum of the lengths of the rows given by the exponents. -/
def splitWeight (T : DiagramTriple) (τ : SplitIndex d → ℤ) : ℤ :=
  ∑ p, roleSign p.1 * (T.diagram p.1).rowLen (τ p).toNat

/-- The exponents given by three sets of `d` integers and an integer `N`. The exponents of the
output are the numbers `N - 1 - i` for the third set and the numbers less than `d`. -/
def joinedExponents (N : ℤ) (x : Role → Fin d → ℤ) : SplitIndex d → ℤ
  | ⟨.left, p⟩ => x .left p
  | ⟨.right, p⟩ => x .right p
  | ⟨.output, p⟩ => Fin.append (fun q : Fin d ↦ N - 1 - x .output q.rev) (fun q : Fin d ↦ (q.rev : ℤ)) p

/-- The operator `z ↦ D z` with `[D z, w] = ∑ σ (η i - η (i + L + 1)) (z i - z (i + 1)) w i + Δ(z, w)`,
where `Δ` is the second derivative. -/
def rawOperator (T : DiagramTriple) (L : ℕ) (τ : SplitIndex d → ℤ) (z : Role × Fin N → ℂ) :
    Role × Fin N → ℂ := fun p ↦ roleSign p.1 * ∑ i : Fin N with p.2 ≤ i,
      (roleSign p.1 * ((T.diagram p.1).rowLen i - (T.diagram p.1).rowLen (i + L + 1) : ℤ) *
        rowDrop z p.1 (i : ℕ) + mixedValue L τ z (Pi.single (p.1, i) 1))

/-- The triple has coefficient one and at most `d` columns, the entries of its lists are far from
`0` and `n`, and the groups of equal entries can be separated by the integers `s`. -/
structure IsSeparatedTriple (d n l : ℕ) (U : DiagramTriple) (s : Role → ℤ → ℤ) : Prop where
  one : LR.coefficient U.left U.right U.output = 1
  width : ∀ r, (U.diagram r).rowLen 0 ≤ d
  bound : ∀ h p, 2 * l + 3 < (columnLists d n U s).entry h p ∧
    (columnLists d n U s).entry h p < n - 2 * l - 3
  sum_shift : ∑ h, ∑ p, s h ((columnLists d n U s).entry h p) = 0
  sum_mult : ∑ α ∈ (columnLists d n U s).groups, (columnLists d n U s).mult α ^ 2 = d ^ 2 + 2
  flexible : IsFlexible d U
  generic : ∀ᶠ M : ℕ in Filter.atTop, Even M → ∀ k, 0 < k → k < d → ∀ S : Role → Finset (Fin d),
    (∀ h, #(S h) = k) →
      ∑ h, ∑ p ∈ S h, (columnLists d n U s).changed M h p ≠ k * (columnLists d n U s).bigN M

/-- The exponents given by the elements of the changed lists of a triple. -/
def tripleExponents (d n : ℕ) (U : DiagramTriple) (s : Role → ℤ → ℤ) (M : ℕ) : SplitIndex d → ℤ :=
  joinedExponents ((columnLists d n U s).bigN M) ((columnLists d n U s).element M)

/-- The ideals `I r` have the standard monomials of the three diagrams as bases of the quotients
and define a point of the union graph over `S`. -/
structure IsGraphPoint (S : Type) [CommRing S] [Algebra ℂ S] (T : DiagramTriple)
    (I : Role → Ideal (MvPolynomial (Fin 2) S)) : Prop where
  independent : ∀ r, LinearIndependent S fun c : (T.diagram r).cells ↦
    Ideal.Quotient.mk (I r) (X 0 ^ c.1.2 * X 1 ^ c.1.1)
  span : ∀ r, Submodule.span S (Set.range fun c : (T.diagram r).cells ↦
    Ideal.Quotient.mk (I r) (X 0 ^ c.1.2 * X 1 ^ c.1.1 : MvPolynomial (Fin 2) S)) = ⊤
  point : ∃ (h : T.output.card = T.left.card + T.right.card)
    (E : ∀ r, AffineFamily (Fin 2) S (T.diagram r).card), (∀ r, (E r).ideal = I r) ∧
      let f := hilbertUnionGraphMap ℂ T.left.card T.right.card
      ∃ a : AlgebraicGeometry.Spec (CommRingCat.of S) ⟶ f.image,
        CategoryTheory.CategoryStruct.comp a f.imageι =
          hilbertFamilyTriple ℂ (toNamedPlaneFamily (E .left)) (toNamedPlaneFamily (E .right))
            (h ▸ toNamedPlaneFamily (E .output))

/-- The algebra `ℂ[e₁, e₂] / (e₁ ^ 2, e₂ ^ 2)`. -/
abbrev BiDual := DualNumber (DualNumber ℂ)

/-- The first parameter `e₁`. -/
def BiDual.first : BiDual := TrivSqZeroExt.inl DualNumber.eps

/-- The second parameter `e₂`. -/
def BiDual.second : BiDual := DualNumber.eps

end QtSelection.ContentRule
