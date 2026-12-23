import QtSelection.Geometry.MonomialChart.Distraction
import QtSelection.Geometry.MonomialChart.Distraction.Span
import QtSelection.Geometry.AffineFamily

/-!
# A finite flat smoothing of a plane monomial quotient

The in-diagram Newton polynomials give a free quotient basis in the family
over the polynomial parameter ring. The fiber at zero is the monomial
quotient and every nonzero fiber is the algebra of a grid of distinct points.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Distraction

open MvPolynomial YoungDiagram MonomialTangent

variable {R : Type*} [CommRing R]

private theorem newton_mul_x (u : R) (a b : ℕ → R) (i j : ℕ) :
    newton u a b (i, j) * X 0 = newton u a b (i, j + 1) + C (a j * u) * newton u a b (i, j) := by
  simp only [newton, Finset.prod_range_succ]
  ring

private theorem newton_mul_y (u : R) (a b : ℕ → R) (i j : ℕ) :
    newton u a b (i, j) * X 1 = newton u a b (i + 1, j) + C (b i * u) * newton u a b (i, j) := by
  simp only [newton, Finset.prod_range_succ]
  ring

private theorem inside_newton_span (D : YoungDiagram) (u : R) (a b : ℕ → R) :
    Submodule.span R (Set.range (fun c : OrderedCell D ↦ Ideal.Quotient.mk (newtonIdeal D u a b)
        (newton u a b (ofLex c.1)))) = ⊤ := by
  have hs := span_newton_eq_top (newton u a b) (fun j ↦ a j * u) (fun i ↦ b i * u)
    (by simp [newton]) (newton_mul_x u a b) (newton_mul_y u a b)
  have h := span_quotient_newton_eq_top (newton u a b) hs (D : Set (ℕ × ℕ)) (newtonIdeal D u a b)
    (fun c hc ↦ Ideal.subset_span ⟨c, hc, rfl⟩)
  rw [← h]
  congr 1

/-- The classes of the in-diagram Newton polynomials form a free basis. -/
def quotientNewtonBasis [IsDomain R] (D : YoungDiagram) {u : R} (hu : u ≠ 0)
    {a b : ℕ → R} (ha : Function.Injective a) (hb : Function.Injective b) :
    Module.Basis (OrderedCell D) R (MvPolynomial (Fin 2) R ⧸ newtonIdeal D u a b) :=
  Module.Basis.mk (linearIndependent_quotient_newton D hu ha hb) (inside_newton_span D u a b).ge

@[simp] theorem quotientNewtonBasis_apply [IsDomain R] (D : YoungDiagram) {u : R} (hu : u ≠ 0)
    {a b : ℕ → R} (ha : Function.Injective a) (hb : Function.Injective b) (c : OrderedCell D) :
    quotientNewtonBasis D hu ha hb c =
      Ideal.Quotient.mk (newtonIdeal D u a b) (newton u a b (ofLex c.1)) :=
  Module.Basis.mk_apply _ _ _

private theorem quotientGridEvaluation_injective [IsDomain R] (D : YoungDiagram)
    {u : R} (hu : u ≠ 0) {a b : ℕ → R} (ha : Function.Injective a) (hb : Function.Injective b) :
    Function.Injective (quotientGridEvaluation D u a b) := by
  let B := quotientNewtonBasis D hu ha hb
  let E := quotientGridEvaluation D u a b
  have hIndependent : LinearIndependent R (fun c : OrderedCell D ↦ E (B c)) := by
    simpa only [B, E, quotientNewtonBasis_apply, quotientGridEvaluation_mk] using
      linearIndependent_gridEvaluation_newton D hu ha hb
  apply (injective_iff_map_eq_zero E).mpr
  intro x hx
  have hSum := congrArg E (B.sum_repr x)
  simp only [map_sum, map_smul, hx] at hSum
  have hCoeff := Fintype.linearIndependent_iff.mp hIndependent (B.repr x) hSum
  apply B.repr.injective
  ext i
  simpa only [map_zero, Finsupp.zero_apply] using hCoeff i

/-- Over a field, evaluation identifies the quotient algebra with the algebra
of all functions on the reduced grid. -/
def quotientGridEquiv {K : Type*} [Field K] (D : YoungDiagram)
    {u : K} (hu : u ≠ 0) {a b : ℕ → K} (ha : Function.Injective a) (hb : Function.Injective b) :
    (MvPolynomial (Fin 2) K ⧸ newtonIdeal D u a b) ≃ₐ[K] (OrderedCell D → K) :=
  AlgEquiv.ofBijective (quotientGridEvaluation D u a b) ⟨quotientGridEvaluation_injective D hu ha hb,
    fun v ↦ by
      obtain ⟨q, hq⟩ := gridEvaluation_surjective D hu ha hb v
      exact ⟨Ideal.Quotient.mk _ q, by rwa [quotientGridEvaluation_mk]⟩⟩

/-- An embedded finite flat family whenever the coefficient domain contains
distinct coordinate sequences and a nonzero parameter. -/
def distractionFamily [IsDomain R] (D : YoungDiagram) {u : R} (hu : u ≠ 0)
    {a b : ℕ → R} (ha : Function.Injective a) (hb : Function.Injective b) :
    AffineFamily (Fin 2) R D.card := by
  let B := quotientNewtonBasis D hu ha hb
  let _ := Module.Free.of_basis B
  let _ := Module.Finite.of_basis B
  refine ⟨newtonIdeal D u a b, inferInstance, inferInstance, fun p ↦ ?_⟩
  rw [Module.rankAtStalk_eq_finrank_of_free]
  change Module.finrank R _ = D.card
  rw [Module.finrank_eq_card_basis B, Fintype.card_congr (cellOrderEquiv D).symm]
  exact Fintype.card_ofFinset D.cells (fun _ ↦ Iff.rfl)

section PolynomialParameter

variable {k : Type*} [Field k]

/-- The finite flat family over the affine parameter line. -/
def smoothingFamily (D : YoungDiagram) {a b : ℕ → k}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    AffineFamily (Fin 2) (Polynomial k) D.card :=
  distractionFamily D Polynomial.X_ne_zero (Polynomial.C_injective.comp ha)
    (Polynomial.C_injective.comp hb)

/-- Every monomial plane scheme over a characteristic-zero field has a
finite flat grid smoothing over the affine parameter line. -/
def standardSmoothingFamily [CharZero k] (D : YoungDiagram) : AffineFamily (Fin 2) (Polynomial k) D.card :=
  smoothingFamily D (Nat.cast_injective (R := k)) (Nat.cast_injective (R := k))

theorem smoothingFamily_baseChange_ideal {S : Type*} [CommRing S] (f : Polynomial k →+* S)
    (D : YoungDiagram) {a b : ℕ → k} (ha : Function.Injective a) (hb : Function.Injective b) :
    ((smoothingFamily D ha hb).baseChange f).ideal =
      newtonIdeal D (f Polynomial.X) (f ∘ Polynomial.C ∘ a) (f ∘ Polynomial.C ∘ b) :=
  map_newtonIdeal f D _ _ _

theorem smoothingFamily_fiber_ideal (D : YoungDiagram) {a b : ℕ → k}
    (ha : Function.Injective a) (hb : Function.Injective b) (u : k) :
    ((smoothingFamily D ha hb).baseChange (Polynomial.evalRingHom u)).ideal =
      newtonIdeal D u a b := by
  rw [smoothingFamily_baseChange_ideal, Polynomial.coe_evalRingHom, Polynomial.eval_X]
  congr 1 <;> funext n <;> simp [Function.comp_apply]

end PolynomialParameter
end QtSelection.Geometry.MonomialChart.Distraction
