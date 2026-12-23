import Mathlib.Algebra.Algebra.Bilinear

/-!
# Coinduction along a homomorphism of affine coordinate rings

The right adjoint of restriction of scalars sends an `R`-module `V` to
`Hom_R(A,V)`. The `A`-action is precomposition by multiplication. Its
specialization at `V = R` is the relative dual module of a finite locally
free algebra.
-/

noncomputable section

namespace QtSelection.Geometry.Canonical

open Module

variable (R A V : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup V] [Module R V]

/-- The underlying type of scalar coinduction from `R` to `A`. -/
def AffineCoinduced := A →ₗ[R] V

namespace AffineCoinduced

instance : AddCommGroup (AffineCoinduced R A V) :=
  inferInstanceAs (AddCommGroup (A →ₗ[R] V))

instance : Module R (AffineCoinduced R A V) :=
  inferInstanceAs (Module R (A →ₗ[R] V))

/-- The coinduced module as an ordinary module of linear maps over the base. -/
def linearEquiv : AffineCoinduced R A V ≃ₗ[R] (A →ₗ[R] V) :=
  LinearEquiv.refl R _

variable {R A V}

/-- Evaluate a coinduced function on an element of the extension ring. -/
abbrev eval (f : AffineCoinduced R A V) : A →ₗ[R] V :=
  linearEquiv R A V f

@[ext]
theorem ext {f g : AffineCoinduced R A V} (h : ∀ a, f.eval a = g.eval a) : f = g :=
  (linearEquiv R A V).injective (LinearMap.ext h)

private def preMul (a : A) : Module.End R (AffineCoinduced R A V) where
  toFun f := (linearEquiv R A V).symm (f.eval.comp (LinearMap.mul R A a))
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ rfl

private def multiplicationAction : A →+* Module.End R (AffineCoinduced R A V) where
  toFun := preMul
  map_one' := by
    apply LinearMap.ext
    intro f
    apply ext
    intro b
    change f.eval (1 * b) = f.eval b
    rw [one_mul]
  map_mul' := by
    intro a b
    apply LinearMap.ext
    intro f
    apply ext
    intro c
    change f.eval ((a * b) * c) = f.eval (b * (a * c))
    rw [mul_assoc, mul_left_comm a b]
  map_zero' := by
    apply LinearMap.ext
    intro f
    apply ext
    intro b
    change f.eval (0 * b) = 0
    rw [zero_mul, map_zero]
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro f
    apply ext
    intro c
    change f.eval ((a + b) * c) = f.eval (a * c) + f.eval (b * c)
    rw [add_mul, map_add]

instance : Module A (AffineCoinduced R A V) :=
  Module.compHom (AffineCoinduced R A V) (multiplicationAction (R := R) (V := V))

@[simp]
theorem eval_smul (a : A) (f : AffineCoinduced R A V) (b : A) :
    (a • f).eval b = f.eval (a * b) := rfl

@[simp]
theorem eval_coeff_smul (r : R) (f : AffineCoinduced R A V) (b : A) :
    (r • f).eval b = r • f.eval b := rfl

instance : IsScalarTower R A (AffineCoinduced R A V) where
  smul_assoc r a f := by
    apply ext
    intro b
    rw [eval_smul, eval_coeff_smul, eval_smul, smul_mul_assoc, map_smul]

section Adjunction

variable {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- The adjunction counit evaluates an `A`-linear morphism at the unit. -/
def evaluateOne (f : M →ₗ[A] AffineCoinduced R A V) : M →ₗ[R] V :=
  (LinearMap.applyₗ (R := R) (1 : A)).comp
    ((linearEquiv R A V).toLinearMap.comp (f.restrictScalars R))

@[simp]
theorem evaluateOne_apply (f : M →ₗ[A] AffineCoinduced R A V) (m : M) :
    evaluateOne f m = (f m).eval 1 := rfl

/-- The adjoint of an `R`-linear morphism records its value on all
multiples of an element by scalars of `A`. -/
def coinduce (f : M →ₗ[R] V) : M →ₗ[A] AffineCoinduced R A V where
  toFun m := (linearEquiv R A V).symm (f.comp ((LinearMap.toSpanSingleton A M m).restrictScalars R))
  map_add' m m' := by
    apply ext
    intro a
    change f (a • (m + m')) = f (a • m) + f (a • m')
    rw [smul_add, map_add]
  map_smul' a m := by
    apply ext
    intro b
    rw [RingHom.id_apply, eval_smul]
    change f (b • (a • m)) = f ((a * b) • m)
    rw [smul_smul, mul_comm]

@[simp]
theorem coinduce_eval (f : M →ₗ[R] V) (m : M) (a : A) :
    (coinduce f m).eval a = f (a • m) := rfl

/-- The affine scalar restriction and coinduction adjunction,
expressed on the two sets of linear morphisms. -/
def homEquiv : (M →ₗ[A] AffineCoinduced R A V) ≃ (M →ₗ[R] V) where
  toFun := evaluateOne
  invFun := coinduce
  left_inv f := by
    apply LinearMap.ext
    intro m
    apply ext
    intro a
    rw [coinduce_eval, evaluateOne_apply, map_smul, eval_smul, mul_one]
  right_inv f := by
    apply LinearMap.ext
    intro m
    rw [evaluateOne_apply, coinduce_eval, one_smul]

end Adjunction

end AffineCoinduced

/-- The relative dual of a finite locally free algebra, with its algebra
module structure induced by multiplication on functionals. -/
abbrev affineAlgebraDual (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :=
  AffineCoinduced R A R

end QtSelection.Geometry.Canonical
