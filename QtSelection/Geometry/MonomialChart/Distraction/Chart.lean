import QtSelection.Geometry.MonomialChart.Distraction.Family
import QtSelection.Geometry.MonomialChart.Representable
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The monomial basis along the Newton smoothing

Every monomial of an in-diagram Newton polynomial is itself in the diagram.
The standard monomials therefore span the whole finite free quotient and their
number is its rank, so they give a basis on the same family.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Distraction

open MvPolynomial YoungDiagram MonomialTangent

variable {R : Type*} [CommRing R]

private theorem degreeOf_factors_le [Nontrivial R] (v w : Fin 2) (f : ℕ → R) (n : ℕ) :
    (∏ j ∈ Finset.range n, (X w - C (f j))).degreeOf v ≤ if v = w then n else 0 := by
  calc
    _ ≤ ∑ j ∈ Finset.range n, (X w - C (f j)).degreeOf v := degreeOf_prod_le _ _ _
    _ ≤ ∑ _j ∈ Finset.range n, (if v = w then 1 else 0) := by
      apply Finset.sum_le_sum
      intro j _
      refine (degreeOf_sub_le v _ _).trans ?_
      simp [degreeOf_X]
    _ = _ := by by_cases h : v = w <;> simp [h]

private theorem mem_of_mem_newton_support [Nontrivial R] (D : YoungDiagram) (u : R) (a b : ℕ → R)
    {c : ℕ × ℕ} (hc : c ∈ D) {e : Fin 2 →₀ ℕ} (he : e ∈ (newton u a b c).support) :
    (e 1, e 0) ∈ D := by
  have h (v : Fin 2) : e v ≤ (if v = 0 then c.2 else 0) + (if v = 1 then c.1 else 0) := by
    apply (monomial_le_degreeOf v he).trans
    unfold newton
    exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add
      (degreeOf_factors_le v 0 (fun j ↦ a j * u) c.2)
      (degreeOf_factors_le v 1 (fun i ↦ b i * u) c.1))
  exact D.up_left_mem (by simpa using h 1) (by simpa using h 0) hc

private theorem span_quotientMonomials [IsDomain R] (D : YoungDiagram)
    {u : R} (hu : u ≠ 0) {a b : ℕ → R} (ha : Function.Injective a) (hb : Function.Injective b) :
    ⊤ ≤ Submodule.span R (Set.range (fun c : OrderedCell D ↦
      Ideal.Quotient.mk (newtonIdeal D u a b) (monomial (cellExponent (ofLex c.1)) 1))) := by
  classical
  let B := quotientNewtonBasis D hu ha hb
  rw [← B.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨c, rfl⟩
  rw [show B c = _ from quotientNewtonBasis_apply D hu ha hb c]
  let p := newton u a b (ofLex c.1)
  let Q := Ideal.Quotient.mkₐ R (newtonIdeal D u a b)
  change Q p ∈ _
  rw [p.as_sum, map_sum]
  apply Submodule.sum_mem
  intro e he
  have hMono : Q (monomial e 1) ∈ Submodule.span R (Set.range (fun c : OrderedCell D ↦
      Ideal.Quotient.mk (newtonIdeal D u a b) (monomial (cellExponent (ofLex c.1)) 1))) := by
    have hc := mem_of_mem_newton_support D u a b c.2 he
    apply Submodule.subset_span
    refine ⟨⟨toLex (e 1, e 0), hc⟩, ?_⟩
    change Q (monomial (cellExponent (e 1, e 0)) 1) = _
    rw [cellExponent_roundTrip]
  rw [show monomial e (p.coeff e) = p.coeff e • monomial e 1 by
    rw [smul_eq_C_mul, C_mul_monomial, mul_one], map_smul]
  exact Submodule.smul_mem _ _ hMono

/-- The standard monomials form a basis along the whole polynomial family. -/
def quotientMonomialBasis [IsDomain R] (D : YoungDiagram)
    {u : R} (hu : u ≠ 0) {a b : ℕ → R} (ha : Function.Injective a) (hb : Function.Injective b) :
    Module.Basis (OrderedCell D) R (MvPolynomial (Fin 2) R ⧸ newtonIdeal D u a b) :=
  basisOfTopLeSpanOfCardEqFinrank
    (fun c ↦ Ideal.Quotient.mk _ (monomial (cellExponent (ofLex c.1)) 1))
    (span_quotientMonomials D hu ha hb)
    (Module.finrank_eq_card_basis (quotientNewtonBasis D hu ha hb)).symm

@[simp] theorem quotientMonomialBasis_apply [IsDomain R] (D : YoungDiagram)
    {u : R} (hu : u ≠ 0) {a b : ℕ → R} (ha : Function.Injective a) (hb : Function.Injective b)
    (c : OrderedCell D) : quotientMonomialBasis D hu ha hb c =
      Ideal.Quotient.mk (newtonIdeal D u a b) (monomial (cellExponent (ofLex c.1)) 1) := by
  rw [quotientMonomialBasis, coe_basisOfTopLeSpanOfCardEqFinrank]

section ModelChart

open QuadraticChart (PlaneVar Plane)

variable {k : Type*} [Field k]

/-- The polynomial family gives a point of the prescribed monomial chart
after identifying the two variable presentations of the plane. -/
def smoothingChartIdeal (v : Fin 2 ≃ PlaneVar) (vx : v 0 = .x) (vy : v 1 = .y)
    (D : YoungDiagram) {a b : ℕ → k} (ha : Function.Injective a) (hb : Function.Injective b) :
    ChartIdeal (Polynomial k) (fun c : OrderedCell D ↦ (ofLex c.1).swap) := by
  let I := (smoothingFamily D ha hb).ideal
  let e := renameEquiv (Polynomial k) v
  let J := I.map e.toRingEquiv.toRingHom
  let eQ := Ideal.quotientEquivAlg I J e rfl
  let B : Module.Basis (OrderedCell D) (Polynomial k) (MvPolynomial (Fin 2) (Polynomial k) ⧸ I) :=
    quotientMonomialBasis D Polynomial.X_ne_zero (Polynomial.C_injective.comp ha)
      (Polynomial.C_injective.comp hb)
  refine ⟨J, ⟨B.map eQ.toLinearEquiv, ?_⟩⟩
  intro c
  rw [Module.Basis.map_apply]
  have hB : B c = Ideal.Quotient.mk I (monomial (cellExponent (ofLex c.1)) 1) :=
    quotientMonomialBasis_apply D Polynomial.X_ne_zero (Polynomial.C_injective.comp ha)
      (Polynomial.C_injective.comp hb) c
  change eQ (B c) = _
  rw [hB]
  change Ideal.Quotient.mk J (e (monomial (cellExponent (ofLex c.1)) 1)) = _
  congr 1
  have hMono : monomial (cellExponent (ofLex c.1)) (1 : Polynomial k) =
      X (0 : Fin 2) ^ (ofLex c.1).2 * X (1 : Fin 2) ^ (ofLex c.1).1 := by
    simp only [X_pow_eq_monomial, cellExponent, monomial_mul_monomial, mul_one]
  rw [hMono, map_mul, map_pow, map_pow]
  change (rename v (X (0 : Fin 2))) ^ (ofLex c.1).2 *
    (rename v (X (1 : Fin 2))) ^ (ofLex c.1).1 = _
  rw [rename_X, rename_X, vx, vy]
  rfl

/-- The map from the prescribed chart ring to the polynomial parameter ring. -/
def smoothingChartMap (v : Fin 2 ≃ PlaneVar) (vx : v 0 = .x) (vy : v 1 = .y)
    (D : YoungDiagram) {a b : ℕ → k} (ha : Function.Injective a) (hb : Function.Injective b) :
    Representable.CoordinateRing k (fun c : OrderedCell D ↦ (ofLex c.1).swap) →ₐ[k] Polynomial k :=
  Representable.homEquivChartIdeal.symm (smoothingChartIdeal v vx vy D ha hb)

@[simp] theorem homEquivChartIdeal_smoothingChartMap
    (v : Fin 2 ≃ PlaneVar) (vx : v 0 = .x) (vy : v 1 = .y)
    (D : YoungDiagram) {a b : ℕ → k} (ha : Function.Injective a) (hb : Function.Injective b) :
    Representable.homEquivChartIdeal (smoothingChartMap v vx vy D ha hb) =
      smoothingChartIdeal v vx vy D ha hb :=
  Representable.homEquivChartIdeal.apply_symm_apply _

end ModelChart

end QtSelection.Geometry.MonomialChart.Distraction
