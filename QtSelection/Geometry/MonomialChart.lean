import QtSelection.Geometry.QuadraticChart

/-!
# Plane quotient algebras with a prescribed monomial basis

A chart of the plane can be described by commuting coordinate multiplication
operators and a cyclic vector. The images of the specified monomial words
on the cyclic vector constitute the chosen basis. Over any commutative ring,
this condition produces an ideal of the plane whose quotient is free with
that monomial basis.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart

open MvPolynomial
open QuadraticChart (Plane PlaneVar)

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The plane monomial with exponents `(a,b)` is `x^a y^b`. -/
def word (e : ℕ × ℕ) : Plane (R := R) :=
  X .x ^ e.1 * X .y ^ e.2

/-- The multiplication operators and cyclic vector in a fixed module basis. -/
structure Operators (B : Module.Basis ι R V) (exponents : ι → ℕ × ℕ) where
  x : Module.End R V
  y : Module.End R V
  vector : V
  commute : Commute x y
  word_eq : ∀ i, (x ^ (exponents i).1 * y ^ (exponents i).2) vector = B i

namespace Operators

variable {B : Module.Basis ι R V} {exponents : ι → ℕ × ℕ}
variable (D : Operators B exponents)

private def ofExponent : Multiplicative (PlaneVar →₀ ℕ) →* Module.End R V where
  toFun e := D.x ^ (e.toAdd .x) * D.y ^ (e.toAdd .y)
  map_one' := by
    change D.x ^ ((0 : PlaneVar →₀ ℕ) .x) * D.y ^ ((0 : PlaneVar →₀ ℕ) .y) = _
    simp
  map_mul' a b := by
    change D.x ^ (a.toAdd .x + b.toAdd .x) * D.y ^ (a.toAdd .y + b.toAdd .y) =
      (D.x ^ (a.toAdd .x) * D.y ^ (a.toAdd .y)) * (D.x ^ (b.toAdd .x) * D.y ^ (b.toAdd .y))
    rw [pow_add, pow_add, mul_assoc, ← mul_assoc (D.x ^ (b.toAdd .x)),
      (D.commute.pow_pow (b.toAdd .x) (a.toAdd .y)).eq]
    simp only [mul_assoc]

/-- Evaluate a plane polynomial at the two commuting operators. -/
def evaluate : Plane (R := R) →ₐ[R] Module.End R V :=
  AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId R (Module.End R V)) D.ofExponent
    (fun a e => Algebra.commutes a (D.ofExponent e))

theorem evaluate_monomial (e : PlaneVar →₀ ℕ) (c : R) :
    D.evaluate (monomial e c) = algebraMap R _ c * (D.x ^ (e .x) * D.y ^ (e .y)) := by
  exact AddMonoidAlgebra.liftNCRingHom_single (algebraMap R (Module.End R V)) D.ofExponent
    (fun a d => Algebra.commutes a (D.ofExponent d)) e c

@[simp] theorem evaluate_x : D.evaluate (X .x) = D.x := by
  classical
  rw [MvPolynomial.X, evaluate_monomial]
  simp

@[simp] theorem evaluate_y : D.evaluate (X .y) = D.y := by
  classical
  rw [MvPolynomial.X, evaluate_monomial]
  simp

theorem evaluate_word (e : ℕ × ℕ) : D.evaluate (word (R := R) e) = D.x ^ e.1 * D.y ^ e.2 := by
  simp [word]

/-- Apply the polynomial action to the cyclic vector. -/
def orbit : Plane (R := R) →ₗ[R] V :=
  (LinearMap.applyₗ (R := R) (M₂ := V) D.vector).comp D.evaluate.toLinearMap

@[simp] theorem orbit_apply (f : Plane (R := R)) : D.orbit f = D.evaluate f D.vector := rfl

@[simp] theorem orbit_word (i : ι) : D.orbit (word (exponents i)) = B i := by
  rw [orbit_apply, evaluate_word, D.word_eq]

theorem orbit_surjective : Function.Surjective D.orbit := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← B.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨word (exponents i), D.orbit_word i⟩

/-- A polynomial annihilating the cyclic vector annihilates every basis vector. -/
theorem evaluate_eq_zero_of_orbit_eq_zero {f : Plane (R := R)} (h : D.orbit f = 0) :
    D.evaluate f = 0 := by
  apply B.ext
  intro i
  have hc : Commute (D.evaluate f) (D.evaluate (word (exponents i))) :=
    (Commute.all f (word (exponents i))).map D.evaluate
  change D.evaluate f (B i) = 0
  rw [← D.orbit_word i, orbit_apply, ← Module.End.mul_apply, hc.eq, Module.End.mul_apply,
    ← orbit_apply, h, map_zero]

/-- The ideal of polynomials acting by zero. -/
def ideal : Ideal (Plane (R := R)) := RingHom.ker D.evaluate.toRingHom

theorem mem_ideal_iff_orbit_eq_zero (f : Plane (R := R)) : f ∈ D.ideal ↔ D.orbit f = 0 := by
  change D.evaluate f = 0 ↔ D.orbit f = 0
  constructor
  · intro h
    simp [h]
  · exact D.evaluate_eq_zero_of_orbit_eq_zero

/-- The quotient acts on the original module by the factorized operator action. -/
def quotientAction : (Plane (R := R) ⧸ D.ideal) →ₐ[R] Module.End R V :=
  Ideal.Quotient.liftₐ D.ideal D.evaluate (fun _ h => h)

@[simp] theorem quotientAction_mk (f : Plane (R := R)) :
    D.quotientAction (Ideal.Quotient.mk D.ideal f) = D.evaluate f := rfl

/-- Coordinates of a plane quotient class in the module on which it acts. -/
def quotientOrbit : (Plane (R := R) ⧸ D.ideal) →ₗ[R] V :=
  (LinearMap.applyₗ (R := R) (M₂ := V) D.vector).comp D.quotientAction.toLinearMap

@[simp] theorem quotientOrbit_mk (f : Plane (R := R)) :
    D.quotientOrbit (Ideal.Quotient.mk D.ideal f) = D.orbit f := rfl

theorem quotientOrbit_bijective : Function.Bijective D.quotientOrbit := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro p hp
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective p
    change D.orbit f = 0 at hp
    change Ideal.Quotient.mk D.ideal f = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((D.mem_ideal_iff_orbit_eq_zero f).mpr hp)
  · intro v
    obtain ⟨f, hf⟩ := D.orbit_surjective v
    exact ⟨Ideal.Quotient.mk D.ideal f, hf⟩

/-- The quotient is linearly identified with the original free module. -/
def quotientEquiv : (Plane (R := R) ⧸ D.ideal) ≃ₗ[R] V :=
  LinearEquiv.ofBijective D.quotientOrbit D.quotientOrbit_bijective

@[simp] theorem quotientEquiv_mk (f : Plane (R := R)) :
    D.quotientEquiv (Ideal.Quotient.mk D.ideal f) = D.orbit f := rfl

/-- The specified words form a basis of the plane quotient. -/
def quotientBasis : Module.Basis ι R (Plane (R := R) ⧸ D.ideal) :=
  B.map D.quotientEquiv.symm

theorem quotientBasis_apply (i : ι) :
    D.quotientBasis i = Ideal.Quotient.mk D.ideal (word (exponents i)) := by
  apply D.quotientEquiv.injective
  rw [quotientBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    quotientEquiv_mk, orbit_word]

/-- The cyclic vector corresponds to the unit class. -/
@[simp] theorem quotientEquiv_one : D.quotientEquiv 1 = D.vector := by
  change D.quotientAction 1 D.vector = D.vector
  rw [map_one, Module.End.one_apply]

/-- Multiplication in the plane quotient acts by the quotient representation. -/
theorem quotientEquiv_mul (f g : Plane (R := R) ⧸ D.ideal) :
    D.quotientEquiv (f * g) = D.quotientAction f (D.quotientEquiv g) := by
  change D.quotientAction (f * g) D.vector =
    D.quotientAction f (D.quotientAction g D.vector)
  rw [map_mul, Module.End.mul_apply]

@[simp] theorem quotientEquiv_x_mul (g : Plane (R := R) ⧸ D.ideal) :
    D.quotientEquiv (Ideal.Quotient.mk D.ideal (X .x) * g) = D.x (D.quotientEquiv g) := by
  rw [quotientEquiv_mul, quotientAction_mk, D.evaluate_x]

@[simp] theorem quotientEquiv_y_mul (g : Plane (R := R) ⧸ D.ideal) :
    D.quotientEquiv (Ideal.Quotient.mk D.ideal (X .y) * g) = D.y (D.quotientEquiv g) := by
  rw [quotientEquiv_mul, quotientAction_mk, D.evaluate_y]

end Operators

/-- The prescribed monomials are a basis of the quotient by an ideal. -/
def HasMonomialBasis (exponents : ι → ℕ × ℕ) (I : Ideal (Plane (R := R))) : Prop :=
  ∃ B : Module.Basis ι R (Plane (R := R) ⧸ I),
    ∀ i, B i = Ideal.Quotient.mk I (word (exponents i))

/-- An ideal in the plane chart determined by its prescribed basis monomials. -/
abbrev ChartIdeal (R : Type*) [CommRing R] (exponents : ι → ℕ × ℕ) :=
  {I : Ideal (Plane (R := R)) // HasMonomialBasis exponents I}

namespace ChartIdeal

variable {exponents : ι → ℕ × ℕ} (I : ChartIdeal R exponents)

/-- The basis of prescribed words provided by a chart ideal. -/
def basis : Module.Basis ι R (Plane (R := R) ⧸ I.val) := I.property.choose

theorem basis_apply (i : ι) : I.basis i = Ideal.Quotient.mk I.val (word (exponents i)) :=
  I.property.choose_spec i

/-- Identify the monomial basis with the fixed ambient basis. -/
def basisEquiv (B : Module.Basis ι R V) : (Plane (R := R) ⧸ I.val) ≃ₗ[R] V :=
  I.basis.equiv B (Equiv.refl ι)

@[simp] theorem basisEquiv_apply (B : Module.Basis ι R V) (i : ι) :
    I.basisEquiv B (I.basis i) = B i :=
  I.basis.equiv_apply i B (Equiv.refl ι)

/-- The regular action of the quotient, transported to the fixed basis. -/
def action (B : Module.Basis ι R V) : Plane (R := R) →ₐ[R] Module.End R V :=
  ((I.basisEquiv B).conjAlgEquiv R).toAlgHom.comp
    ((Algebra.lmul R (Plane (R := R) ⧸ I.val)).comp (Ideal.Quotient.mkₐ R I.val))

theorem action_apply (B : Module.Basis ι R V) (f : Plane (R := R)) (w : V) :
    I.action B f w = I.basisEquiv B (Ideal.Quotient.mk I.val f * (I.basisEquiv B).symm w) := rfl

/-- Recover the two coordinate multiplication operators and the unit vector of the quotient. -/
def toOperators (B : Module.Basis ι R V) : Operators B exponents where
  x := I.action B (X .x)
  y := I.action B (X .y)
  vector := I.basisEquiv B 1
  commute := (Commute.all (X .x : Plane (R := R)) (X .y)).map (I.action B)
  word_eq i := by
    calc
      _ = I.action B (word (exponents i)) (I.basisEquiv B 1) := by
        simp only [word, map_mul, map_pow]
      _ = B i := by
        rw [I.action_apply, LinearEquiv.symm_apply_apply, mul_one, ← I.basis_apply,
          I.basisEquiv_apply]

theorem evaluate_toOperators (B : Module.Basis ι R V) :
    (I.toOperators B).evaluate = I.action B := by
  apply MvPolynomial.algHom_ext
  intro v
  cases v <;> simp [toOperators]

theorem orbit_toOperators (B : Module.Basis ι R V) (f : Plane (R := R)) :
    (I.toOperators B).orbit f = I.basisEquiv B (Ideal.Quotient.mk I.val f) := by
  rw [Operators.orbit_apply, I.evaluate_toOperators, I.action_apply]
  change I.basisEquiv B
    (Ideal.Quotient.mk I.val f * (I.basisEquiv B).symm (I.basisEquiv B 1)) = _
  rw [LinearEquiv.symm_apply_apply, mul_one]

theorem ideal_toOperators (B : Module.Basis ι R V) :
    (I.toOperators B).ideal = I.val := by
  ext f
  rw [Operators.mem_ideal_iff_orbit_eq_zero, I.orbit_toOperators,
    map_eq_zero_iff (I.basisEquiv B) (I.basisEquiv B).injective,
    Ideal.Quotient.eq_zero_iff_mem]

end ChartIdeal

namespace Operators

variable {B : Module.Basis ι R V} {exponents : ι → ℕ × ℕ}

/-- The ideal and its quotient monomial basis defined by the tuple. -/
abbrev toChartIdeal (D : Operators B exponents) : ChartIdeal R exponents :=
  ⟨D.ideal, D.quotientBasis, D.quotientBasis_apply⟩

theorem ext_data {D E : Operators B exponents} (hx : D.x = E.x)
    (hy : D.y = E.y) (hv : D.vector = E.vector) : D = E := by
  cases D
  cases E
  cases hx
  cases hy
  cases hv
  rfl

theorem basisEquiv_toChartIdeal (D : Operators B exponents) :
    D.toChartIdeal.basisEquiv B = D.quotientEquiv := by
  apply D.toChartIdeal.basis.ext'
  intro i
  rw [ChartIdeal.basisEquiv_apply, ChartIdeal.basis_apply]
  change B i = D.quotientEquiv (Ideal.Quotient.mk D.ideal (word (exponents i)))
  rw [quotientEquiv_mk, orbit_word]

theorem toOperators_toChartIdeal (D : Operators B exponents) :
    D.toChartIdeal.toOperators B = D := by
  have he := D.basisEquiv_toChartIdeal
  apply ext_data
  · apply LinearMap.ext
    intro v
    change D.toChartIdeal.action B (X .x) v = D.x v
    rw [ChartIdeal.action_apply]
    change D.toChartIdeal.basisEquiv B
      (Ideal.Quotient.mk D.ideal (X .x) * (D.toChartIdeal.basisEquiv B).symm v) = D.x v
    rw [he, D.quotientEquiv_x_mul, LinearEquiv.apply_symm_apply]
  · apply LinearMap.ext
    intro v
    change D.toChartIdeal.action B (X .y) v = D.y v
    rw [ChartIdeal.action_apply]
    change D.toChartIdeal.basisEquiv B
      (Ideal.Quotient.mk D.ideal (X .y) * (D.toChartIdeal.basisEquiv B).symm v) = D.y v
    rw [he, D.quotientEquiv_y_mul, LinearEquiv.apply_symm_apply]
  · change D.toChartIdeal.basisEquiv B 1 = D.vector
    rw [he, D.quotientEquiv_one]

/-- The monomial-basis quotient ideals are equivalent to commuting coordinate operator data. -/
def equivChartIdeal (B : Module.Basis ι R V) (exponents : ι → ℕ × ℕ) :
    Operators B exponents ≃ ChartIdeal R exponents where
  toFun := toChartIdeal
  invFun I := I.toOperators B
  left_inv := toOperators_toChartIdeal
  right_inv I := Subtype.ext <| I.ideal_toOperators B

end Operators
end QtSelection.Geometry.MonomialChart
