import Mathlib.RingTheory.PiTensorProduct

/-!
# Algebra structure on an indexed tensor power

The multiplication on an indexed tensor power is induced by componentwise
multiplication. The individual copies of the algebra are included by placing
units in all the other tensor factors.
-/

noncomputable section

namespace QtSelection.Geometry.DeterminantLaw

open scoped TensorProduct

variable (R A ι : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- The tensor power of a commutative algebra indexed by `ι`. -/
abbrev AlgebraTensorPower := ⨂[R] _ : ι, A

/-- The pure tensor of the indexed elements. -/
def algebraTensorPure : MultilinearMap R (fun _ : ι ↦ A) (AlgebraTensorPower R A ι) :=
  PiTensorProduct.tprod R

local notation "P" => AlgebraTensorPower R A ι
local notation "pure" => algebraTensorPure R A ι

/-- Two maps out of an algebra tensor power are equal if they agree on pure tensors. -/
theorem algebraTensorLinear_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : P →ₗ[R] M} (h : ∀ a, f (pure a) = g (pure a)) : f = g :=
  PiTensorProduct.ext (MultilinearMap.ext h)

@[simp]
theorem algebraTensorPure_one : (pure fun _ ↦ (1 : A)) = 1 := rfl

@[simp]
theorem algebraTensorPure_mul (a b : ι → A) :
    pure a * pure b = pure (fun i ↦ a i * b i) :=
  PiTensorProduct.tprod_mul_tprod a b

section Factors

variable [DecidableEq ι]

/-- The inclusion of an indexed copy of the base algebra in the tensor power. -/
def algebraTensorInclusion (i : ι) : A →ₐ[R] P :=
  PiTensorProduct.singleAlgHom (R := R) (A := fun _ : ι ↦ A) i

@[simp]
theorem algebraTensorInclusion_apply (i : ι) (a : A) :
    algebraTensorInclusion R A ι i a = pure (Function.update (fun _ ↦ 1) i a) := rfl

/-- The product of the individual factors is the pure tensor. -/
theorem algebraTensorInclusion_prod [Fintype ι] (a : ι → A) :
    (∏ i, algebraTensorInclusion R A ι i (a i)) = pure a := by
  simp only [algebraTensorInclusion, PiTensorProduct.singleAlgHom_apply, algebraTensorPure,
    ← PiTensorProduct.tprod_prod, MonoidHom.mulSingle_apply, Finset.univ_prod_mulSingle]

end Factors

variable [Fintype ι] {B : Type*} [CommRing B] [Algebra R B]

/-- The algebra map on tensor products induced by a family of algebra maps. -/
def algebraTensorLift (f : ι → (A →ₐ[R] B)) : P →ₐ[R] B :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra R ι B).compLinearMap fun i ↦ (f i).toLinearMap)
    (by simp) (fun x y ↦ by simp [Finset.prod_mul_distrib])

@[simp]
theorem algebraTensorLift_pure (f : ι → (A →ₐ[R] B)) (a : ι → A) :
    algebraTensorLift R A ι f (pure a) = ∏ i, f i (a i) :=
  PiTensorProduct.lift.tprod _

variable [DecidableEq ι]

@[simp]
theorem algebraTensorLift_comp (f : ι → (A →ₐ[R] B)) (i : ι) :
    (algebraTensorLift R A ι f).comp (algebraTensorInclusion R A ι i) = f i := by
  ext a
  simp only [AlgHom.comp_apply, algebraTensorInclusion_apply, algebraTensorLift_pure]
  rw [Finset.prod_eq_single i, Function.update_self]
  · intro j _ hji
    rw [Function.update_of_ne hji, map_one]
  · simp

/-- An algebra map out of a tensor power is determined by its restrictions to the factors. -/
theorem algebraTensorHom_ext {f g : P →ₐ[R] B}
    (h : ∀ i, f.comp (algebraTensorInclusion R A ι i) = g.comp (algebraTensorInclusion R A ι i)) :
    f = g :=
  PiTensorProduct.algHom_ext h

end QtSelection.Geometry.DeterminantLaw
