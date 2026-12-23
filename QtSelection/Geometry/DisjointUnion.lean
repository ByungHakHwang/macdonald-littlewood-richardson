module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Spectrum.Prime.Basic

/-!
# Disjoint unions of affine closed subschemes

The disjoint-union map on Hilbert families has two inputs. This file gives its
affine operation, the coordinate maps of its quotient, and their behavior under
change of coefficients. The quotient of the union is finite projective if the
two input quotients are finite projective.
-/

@[expose] public section

namespace QtSelection.Geometry

variable {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]

/-- Comaximality survives an arbitrary change of coefficients. -/
theorem isCoprime_map (f : A →+* B) {I J : Ideal A} (h : IsCoprime I J) :
    IsCoprime (I.map f) (J.map f) := by
  rw [Ideal.isCoprime_iff_sup_eq, ← Ideal.map_sup, h.sup_eq, Ideal.map_top]

/-- Extending the ideal of a disjoint union commutes with forming the union,
including over nonreduced bases. -/
theorem map_inf_of_isCoprime (f : A →+* B) {I J : Ideal A} (h : IsCoprime I J) :
    (I ⊓ J).map f = I.map f ⊓ J.map f := by
  rw [← Ideal.mul_eq_inf_of_isCoprime h, Ideal.map_mul,
    Ideal.mul_eq_inf_of_isCoprime (isCoprime_map f h)]

variable [Algebra R A]

/-- The algebra of a disjoint union is the product of the two input algebras. -/
noncomputable def disjointUnionAlgEquiv (I J : Ideal A) (h : IsCoprime I J) :
    (A ⧸ I ⊓ J) ≃ₐ[R] (A ⧸ I) × (A ⧸ J) where
  __ := Ideal.quotientInfEquivQuotientProd I J h
  commutes' r := by
    refine Prod.ext ?_ ?_
    · exact Ideal.quotientInfEquivQuotientProd_fst I J h
        (Ideal.Quotient.mk (I ⊓ J) (algebraMap R A r))
    · exact Ideal.quotientInfEquivQuotientProd_snd I J h
        (Ideal.Quotient.mk (I ⊓ J) (algebraMap R A r))

@[simp] theorem disjointUnionAlgEquiv_mk (I J : Ideal A) (h : IsCoprime I J) (a : A) :
    disjointUnionAlgEquiv (R := R) I J h (Ideal.Quotient.mk (I ⊓ J) a) =
      (Ideal.Quotient.mk I a, Ideal.Quotient.mk J a) :=
  Prod.ext (Ideal.quotientInfEquivQuotientProd_fst I J h _)
    (Ideal.quotientInfEquivQuotientProd_snd I J h _)

/-- Bases of the input algebras give a basis of the union algebra indexed by
the disjoint sum. -/
noncomputable def disjointUnionBasis {ι κ : Type*} {I J : Ideal A} (h : IsCoprime I J)
    (bI : Module.Basis ι R (A ⧸ I)) (bJ : Module.Basis κ R (A ⧸ J)) :
    Module.Basis (ι ⊕ κ) R (A ⧸ I ⊓ J) :=
  (bI.prod bJ).map (disjointUnionAlgEquiv (R := R) I J h).toLinearEquiv.symm

/-- Finite projectivity of both inputs implies finite projectivity of the
coordinate algebra of the disjoint union. -/
theorem disjointUnion_finite_projective (I J : Ideal A) (h : IsCoprime I J)
    [Module.Finite R (A ⧸ I)] [Module.Finite R (A ⧸ J)]
    [Module.Projective R (A ⧸ I)] [Module.Projective R (A ⧸ J)] :
    Module.Finite R (A ⧸ I ⊓ J) ∧ Module.Projective R (A ⧸ I ⊓ J) := by
  let e := (disjointUnionAlgEquiv (R := R) I J h).toLinearEquiv.symm
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, Module.Projective.of_equiv' e⟩

variable [Algebra R B]

/-- The quotient map of disjoint unions associated to an algebra map. -/
def disjointUnionMap (f : A →ₐ[R] B) (I J : Ideal A) (h : IsCoprime I J) :
    (A ⧸ I ⊓ J) →ₐ[R] (B ⧸ I.map f.toRingHom ⊓ J.map f.toRingHom) :=
  Ideal.quotientMapₐ _ f
    (Ideal.map_le_iff_le_comap.mp (map_inf_of_isCoprime f.toRingHom h).le)

@[simp] theorem disjointUnionMap_mk (f : A →ₐ[R] B) (I J : Ideal A) (h : IsCoprime I J) (a : A) :
    disjointUnionMap f I J h (Ideal.Quotient.mk (I ⊓ J) a) =
      Ideal.Quotient.mk _ (f a) :=
  rfl

end QtSelection.Geometry
