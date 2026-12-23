import QtSelection.Geometry.MonomialChart.Representable
import QtSelection.Geometry.MonomialChart.Relations

/-!
# Naturality of the coordinate-ring chart

When the monomial list contains the constant monomial, changing coefficients
of the chart matrices gives extension of the corresponding plane ideal.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Representable

open MvPolynomial
open QuadraticChart (Plane PlaneVar)
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {S R T : Type*} [CommRing S] [CommRing R] [CommRing T]
variable {exponents : ι → ℕ × ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem map_word (f : R →+* T) (e : ℕ × ℕ) :
    MvPolynomial.map f (word (R := R) e) = word (R := T) e := by
  simp [word]

omit [DecidableEq ι] in
private theorem map_representative (f : R →+* T) (w : ι → R) :
    MvPolynomial.map f (Operators.representative (Pi.basisFun R ι) exponents w) =
      Operators.representative (Pi.basisFun T ι) exponents (f ∘ w) := by
  simp only [Operators.representative, Module.Basis.constr_apply_fintype, Pi.basisFun_equivFun,
    LinearEquiv.refl_apply, smul_eq_C_mul, map_sum, map_mul, map_C, map_word, Function.comp_apply]

private theorem map_operator_basis (P : MatrixPoint R exponents) (f : R →+* T)
    (v : PlaneVar) (j : ι) :
    f ∘ P.toOperators.operator v (Pi.basisFun R ι j) =
      (P.map f).toOperators.operator v (Pi.basisFun T ι j) := by
  rw [Pi.basisFun_apply, Pi.basisFun_apply]
  have h : f ∘ (Pi.single j 1 : ι → R) = (Pi.single j 1 : ι → T) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp
    · simp [hi]
  funext i
  cases v
  · change f ((P.x *ᵥ (Pi.single j 1)) i) =
      (P.x.map f *ᵥ (Pi.single j 1)) i
    rw [f.map_mulVec, h]
  · change f ((P.y *ᵥ (Pi.single j 1)) i) =
      (P.y.map f *ᵥ (Pi.single j 1)) i
    rw [f.map_mulVec, h]

private theorem map_relation (P : MatrixPoint R exponents) (f : R →+* T)
    (v : PlaneVar) (j : ι) :
    MvPolynomial.map f (P.toOperators.relation v j) =
      (P.map f).toOperators.relation v j := by
  simp only [Operators.relation, map_sub, map_mul, map_X, map_word, map_representative,
    map_operator_basis]

/-- Changing entries along a ring homomorphism extends the corresponding plane ideal. -/
theorem map_ideal_toOperators (P : MatrixPoint R exponents) (f : R →+* T)
    {j₀ : ι} (h₀ : exponents j₀ = (0, 0)) :
    P.toOperators.ideal.map (MvPolynomial.map f) = (P.map f).toOperators.ideal := by
  rw [← P.toOperators.relationIdeal_eq h₀, ← (P.map f).toOperators.relationIdeal_eq h₀,
    Operators.relationIdeal, Operators.relationIdeal, Ideal.map_span, ← Set.range_comp]
  exact congrArg (fun relations : PlaneVar × ι → Plane (R := T) => Ideal.span (Set.range relations))
    (funext fun p => map_relation P f p.1 p.2)

variable [Algebra S R] [Algebra S T]

/-- The chart equivalence commutes with coefficient change of plane ideals. -/
theorem homEquivChartIdeal_comp (g : R →ₐ[S] T) (f : CoordinateRing S exponents →ₐ[S] R)
    {j₀ : ι} (h₀ : exponents j₀ = (0, 0)) :
    (homEquivChartIdeal (g.comp f)).val =
      (homEquivChartIdeal f).val.map (MvPolynomial.map g.toRingHom) := by
  change (pointOfHom (g.comp f)).toOperators.ideal =
    (pointOfHom f).toOperators.ideal.map (MvPolynomial.map g.toRingHom)
  rw [pointOfHom_comp, map_ideal_toOperators (pointOfHom f) g.toRingHom h₀]

end QtSelection.Geometry.MonomialChart.Representable
