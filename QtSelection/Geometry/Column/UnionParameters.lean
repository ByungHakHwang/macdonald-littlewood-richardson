import QtSelection.Geometry.Column.SplittingCurvilinearPointCoefficients

/-!
# Polynomial parameters for the curvilinear union graph

The two vertical monic relations and the output horizontal polynomial
are independent. The horizontal relations on the inputs are their monic
remainders and the vertical relation on the output is the product.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Polynomial TensorProduct

namespace QtSelection.Geometry.Column

open MonomialChart MonomialChart.Atlas MonomialChart.Representable

universe u

variable {R : Type*} [CommRing R] {n m : ℕ}

/-- The independent coefficients of a union of two vertically cyclic families. -/
structure CurvilinearUnionCoefficients (R : Type*) (n m : ℕ) where
  firstVertical : Fin n → R
  secondVertical : Fin m → R
  outputHorizontal : Fin (n + m) → R

namespace CurvilinearUnionCoefficients

variable (c : CurvilinearUnionCoefficients R n m)

/-- The first monic vertical polynomial. -/
def firstPolynomial : R[X] := curvilinearMonicPolynomial R c.firstVertical

/-- The second monic vertical polynomial. -/
def secondPolynomial : R[X] := curvilinearMonicPolynomial R c.secondVertical

/-- The common horizontal polynomial before reduction in either input. -/
def horizontalPolynomial : R[X] := curvilinearPolynomial R c.outputHorizontal

/-- The output vertical relation is the product of the two input relations. -/
def outputVertical (i : Fin (n + m)) : R :=
  (c.firstPolynomial * c.secondPolynomial).coeff i

/-- The first input sees the common horizontal polynomial modulo its relation. -/
def firstHorizontal (i : Fin n) : R :=
  (c.horizontalPolynomial %ₘ c.firstPolynomial).coeff i

/-- The second input sees the common horizontal polynomial modulo its relation. -/
def secondHorizontal (i : Fin m) : R :=
  (c.horizontalPolynomial %ₘ c.secondPolynomial).coeff i

theorem degree_monicPolynomial [Nontrivial R] {d : ℕ} (a : Fin d → R) :
    (curvilinearMonicPolynomial R a).natDegree = d := by
  unfold curvilinearMonicPolynomial
  have h := curvilinearPolynomial_degree_lt R a
  rw [← Polynomial.degree_X_pow (R := R)] at h
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt h, Polynomial.natDegree_X_pow]

private theorem polynomial_from_coeff {d : ℕ} (p : R[X]) (hp : p.natDegree < d) :
    curvilinearPolynomial R (fun i : Fin d ↦ p.coeff i) = p := by
  rw [curvilinearPolynomial, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    Polynomial.C (p.coeff i) * Polynomial.X ^ i)]
  exact (p.as_sum_range_C_mul_X_pow' hp).symm

/-- The first horizontal list recovers the entire monic remainder. -/
theorem firstHorizontal_polynomial [Nontrivial R] (hn : 0 < n) :
    curvilinearPolynomial R c.firstHorizontal = c.horizontalPolynomial %ₘ c.firstPolynomial := by
  apply polynomial_from_coeff
  have hdeg : c.firstPolynomial.natDegree = n := degree_monicPolynomial c.firstVertical
  have hne : c.firstPolynomial ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at hdeg
    exact hn.ne hdeg
  exact (Polynomial.natDegree_modByMonic_lt _ (curvilinearMonicPolynomial_monic R _) hne).trans_eq hdeg

/-- The second horizontal list recovers the entire monic remainder. -/
theorem secondHorizontal_polynomial [Nontrivial R] (hm : 0 < m) :
    curvilinearPolynomial R c.secondHorizontal = c.horizontalPolynomial %ₘ c.secondPolynomial := by
  apply polynomial_from_coeff
  have hdeg : c.secondPolynomial.natDegree = m := degree_monicPolynomial c.secondVertical
  have hne : c.secondPolynomial ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at hdeg
    exact hm.ne hdeg
  exact (Polynomial.natDegree_modByMonic_lt _ (curvilinearMonicPolynomial_monic R _) hne).trans_eq hdeg

/-- The output list recovers the product of the monic input polynomials. -/
theorem outputVertical_polynomial [Nontrivial R] :
    curvilinearMonicPolynomial R c.outputVertical = c.firstPolynomial * c.secondPolynomial := by
  have h₁ : c.firstPolynomial.Monic := curvilinearMonicPolynomial_monic R _
  have h₂ : c.secondPolynomial.Monic := curvilinearMonicPolynomial_monic R _
  have hd : (c.firstPolynomial * c.secondPolynomial).natDegree = n + m := by
    rw [h₁.natDegree_mul h₂, show c.firstPolynomial.natDegree = n from degree_monicPolynomial _,
      show c.secondPolynomial.natDegree = m from degree_monicPolynomial _]
  symm
  rw [(h₁.mul h₂).as_sum, hd, curvilinearMonicPolynomial, curvilinearPolynomial]
  exact congrArg ((Polynomial.X ^ (n + m) : R[X]) + ·)
    (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
      Polynomial.C ((c.firstPolynomial * c.secondPolynomial).coeff i) * Polynomial.X ^ i) (n + m)).symm

end CurvilinearUnionCoefficients

section Universal

variable (S : Type u) [CommRing S] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

/-- The two vertical lists and the output horizontal list are free variables. -/
abbrev CurvilinearUnionRing (n m : ℕ) := MvPolynomial (Fin n ⊕ (Fin m ⊕ Fin (n + m))) S

private abbrev columnChartRing (n : ℕ) : Type u :=
  CoordinateRing S (ferrersWords (curvilinearColumnIndex n : FerrersIndex.{u} n))

/-- The coordinate ring of the product of the three specified column charts. -/
abbrev CurvilinearTripleRing (n m : ℕ) :=
  (columnChartRing S n ⊗[S] columnChartRing S m) ⊗[S] columnChartRing S (n + m)

instance curvilinearTripleRing_commRing : CommRing (CurvilinearTripleRing S n m) :=
  let Pair := columnChartRing S n ⊗[S] columnChartRing S m
  let _ : CommRing Pair := inferInstanceAs (CommRing (columnChartRing S n ⊗[S] columnChartRing S m))
  let _ : Algebra S Pair := inferInstanceAs (Algebra S (columnChartRing S n ⊗[S] columnChartRing S m))
  inferInstanceAs (CommRing (Pair ⊗[S] columnChartRing S (n + m)))

instance curvilinearTripleRing_algebra : Algebra S (CurvilinearTripleRing S n m) :=
  let Pair := columnChartRing S n ⊗[S] columnChartRing S m
  let _ : CommRing Pair := inferInstanceAs (CommRing (columnChartRing S n ⊗[S] columnChartRing S m))
  let _ : Algebra S Pair := inferInstanceAs (Algebra S (columnChartRing S n ⊗[S] columnChartRing S m))
  inferInstanceAs (Algebra S (Pair ⊗[S] columnChartRing S (n + m)))

/-- The universal coefficients on the parameter scheme. -/
def curvilinearUniversalUnion : CurvilinearUnionCoefficients (CurvilinearUnionRing S n m) n m where
  firstVertical i := MvPolynomial.X (.inl i)
  secondVertical i := MvPolynomial.X (.inr (.inl i))
  outputHorizontal i := MvPolynomial.X (.inr (.inr i))

local notation "c" => curvilinearUniversalUnion (n := n) (m := m) S
local notation "Params" => CurvilinearUnionRing S n m
local notation "Triple" => CurvilinearTripleRing S n m

/-- The first universal point of the triple. -/
def curvilinearUnionFirstPoint : columnChartRing S n →ₐ[S] Params :=
  curvilinearColumnPolynomialPoint hn (S := S) (c).firstHorizontal (c).firstVertical

/-- The second universal point of the triple. -/
def curvilinearUnionSecondPoint : columnChartRing S m →ₐ[S] Params :=
  curvilinearColumnPolynomialPoint hm (S := S) (c).secondHorizontal (c).secondVertical

/-- The output universal point of the triple. -/
def curvilinearUnionOutputPoint : columnChartRing S (n + m) →ₐ[S] Params :=
  curvilinearColumnPolynomialPoint h (S := S) (c).outputHorizontal (c).outputVertical

/-- Coefficient restriction from the actual triple of column charts. -/
def curvilinearUnionCoefficientHom : Triple →ₐ[S] Params :=
  Algebra.TensorProduct.productMap
    (Algebra.TensorProduct.productMap (curvilinearUnionFirstPoint S (m := m) hn)
      (curvilinearUnionSecondPoint S (n := n) hm)) (curvilinearUnionOutputPoint S h)

private def curvilinearUnionCoefficientSection : Params →ₐ[S] Triple :=
  MvPolynomial.aeval fun
    | .inl i => (curvilinearColumnVerticalCoefficients S hn i ⊗ₜ[S] 1) ⊗ₜ[S] 1
    | .inr (.inl i) => (1 ⊗ₜ[S] curvilinearColumnVerticalCoefficients S hm i) ⊗ₜ[S] 1
    | .inr (.inr i) => 1 ⊗ₜ[S] curvilinearColumnHorizontalCoefficients S h i

/-- Restriction is onto, since each independent coordinate appears among
the two vertical input lists or the horizontal output list. -/
theorem curvilinearUnionCoefficientHom_surjective :
    Function.Surjective (curvilinearUnionCoefficientHom S hn hm h) := by
  let f := curvilinearUnionCoefficientHom S hn hm h
  let g := curvilinearUnionCoefficientSection S hn hm h
  have hf : f.comp g = AlgHom.id S Params := by
    apply MvPolynomial.algHom_ext
    rintro (i | i | i)
    all_goals simp only [AlgHom.comp_apply, AlgHom.id_apply, g, curvilinearUnionCoefficientSection,
      MvPolynomial.aeval_X, f, curvilinearUnionCoefficientHom, Algebra.TensorProduct.productMap_left_apply,
      Algebra.TensorProduct.productMap_right_apply, curvilinearUnionFirstPoint,
      curvilinearUnionSecondPoint, curvilinearUnionOutputPoint,
      curvilinearColumnPolynomialPoint_apply_vertical, curvilinearColumnPolynomialPoint_apply_horizontal,
      curvilinearUniversalUnion]
  intro r
  exact ⟨g r, DFunLike.congr_fun hf r⟩

/-- The coefficient equations cut out a closed affine parameter space
in the actual product of the three column charts. -/
def curvilinearUnionParameterImmersion :
    Spec (CommRingCat.of Params) ⟶ Spec (CommRingCat.of Triple) :=
  Spec.map (CommRingCat.ofHom (curvilinearUnionCoefficientHom S hn hm h).toRingHom)

instance : IsClosedImmersion (curvilinearUnionParameterImmersion S hn hm h) :=
  IsClosedImmersion.spec_of_surjective _ (curvilinearUnionCoefficientHom_surjective S hn hm h)

end Universal

end QtSelection.Geometry.Column
