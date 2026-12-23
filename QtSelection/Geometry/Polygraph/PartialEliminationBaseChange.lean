module

public import QtSelection.Geometry.Polygraph.PartialElimination
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Flat base change of partial elimination ideals

The bounded-degree relations used in partial elimination commute with flat
extension of scalars. This is the algebraic statement of Haiman's Lemma 4.8.4.
-/

@[expose] public noncomputable section

namespace QtSelection.Geometry.Polygraph

open Polynomial
open scoped TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

private theorem baseChange_ker {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Flat R S] (f : M →ₗ[R] N) :
    f.ker.baseChange S = (f.baseChange S).ker := by
  apply (Submodule.restrictScalars_inj R S _).mp
  exact (LinearMap.exact_iff.mp
    (Module.Flat.lTensor_exact S (LinearMap.exact_subtype_ker_map f))).symm

private theorem baseChange_inf {M : Type*} [AddCommGroup M] [Module R M] [Module.Flat R S]
    (p q : Submodule R M) : (p ⊓ q).baseChange S = p.baseChange S ⊓ q.baseChange S := by
  let f := p.mkQ.prod q.mkQ
  have hker : f.ker = p ⊓ q := by simp [f, LinearMap.ker_prod]
  let e := TensorProduct.prodRight R S S (M ⧸ p) (M ⧸ q)
  have hcomp : e.toLinearMap.comp (f.baseChange S) = (p.mkQ.baseChange S).prod (q.mkQ.baseChange S) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro s m
    simp [f, e]
  have hp : p.baseChange S = (p.mkQ.baseChange S).ker :=
    (congrArg (Submodule.baseChange S) p.ker_mkQ).symm.trans (baseChange_ker p.mkQ)
  have hq : q.baseChange S = (q.mkQ.baseChange S).ker :=
    (congrArg (Submodule.baseChange S) q.ker_mkQ).symm.trans (baseChange_ker q.mkQ)
  rw [← hker, baseChange_ker, hp, hq, ← LinearMap.ker_prod, ← hcomp]
  ext x
  simp [LinearMap.mem_ker]

/-- Extending the scalars of a polynomial algebra extends its coefficient ring. -/
def polynomialTensorEquiv : S ⊗[R] Polynomial R ≃ₐ[S] Polynomial S :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S)
    (MvPolynomial.uniqueAlgEquiv R Unit).symm).trans
    ((MvPolynomial.algebraTensorAlgEquiv R S).trans (MvPolynomial.uniqueAlgEquiv S Unit))

private theorem polynomialTensorEquiv_tmul (s : S) (p : Polynomial R) :
    polynomialTensorEquiv (s ⊗ₜ[R] p) = s • p.map (algebraMap R S) := by
  have h : MvPolynomial.uniqueAlgEquiv S Unit
      (MvPolynomial.map (algebraMap R S) ((MvPolynomial.uniqueAlgEquiv R Unit).symm p)) =
        p.map (algebraMap R S) := by
    ext n
    rw [MvPolynomial.coeff_uniqueAlgEquiv, MvPolynomial.coeff_map, Polynomial.coeff_map,
      MvPolynomial.coeff_uniqueAlgEquiv_symm, Finsupp.single_eq_same]
  change MvPolynomial.uniqueAlgEquiv S Unit
    (MvPolynomial.algebraTensorAlgEquiv R S (s ⊗ₜ[R] (MvPolynomial.uniqueAlgEquiv R Unit).symm p)) = _
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul]
  exact (map_smul (MvPolynomial.uniqueAlgEquiv S Unit).toLinearMap s _).trans (congrArg (s • ·) h)

/-- The map from the original polynomial algebra extends each coefficient. -/
theorem polynomialTensorEquiv_includeRight :
    (polynomialTensorEquiv (R := R) (S := S)).toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := Polynomial R)).toRingHom =
    Polynomial.mapRingHom (algebraMap R S) := by
  apply RingHom.ext
  intro p
  change polynomialTensorEquiv ((1 : S) ⊗ₜ[R] p) = p.map (algebraMap R S)
  rw [polynomialTensorEquiv_tmul, one_smul]

variable (R S) in
/-- Extending coefficients in a polynomial quotient agrees with tensoring
the quotient algebra, over every coefficient ring extension. -/
def polynomialQuotientTensorEquiv (J : Ideal (Polynomial R)) :
    S ⊗[R] (Polynomial R ⧸ J) ≃ₐ[S]
      (Polynomial S ⧸ J.map (Polynomial.mapRingHom (algebraMap R S))) := by
  refine (Algebra.TensorProduct.tensorQuotientEquiv (R := R) S (Polynomial R) S J).trans
    (Ideal.quotientEquivAlg _ _ polynomialTensorEquiv ?_)
  change J.map (Polynomial.mapRingHom (algebraMap R S)) =
    (J.map (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := Polynomial R)).toRingHom).map
      (polynomialTensorEquiv (R := R) (S := S)).toRingHom
  rw [Ideal.map_map, polynomialTensorEquiv_includeRight]

@[simp]
theorem polynomialQuotientTensorEquiv_tmul_mk (J : Ideal (Polynomial R)) (s : S)
    (p : Polynomial R) :
    polynomialQuotientTensorEquiv R S J (s ⊗ₜ[R] Ideal.Quotient.mk J p) =
      s • Ideal.Quotient.mk (J.map (Polynomial.mapRingHom (algebraMap R S)))
        (p.map (algebraMap R S)) := by
  rw [polynomialQuotientTensorEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul, Ideal.quotientEquivAlg_mk,
    polynomialTensorEquiv_tmul]
  exact map_smul (Ideal.Quotient.mkₐ S _).toLinearMap s _

private theorem map_span_baseChange {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] (e : S ⊗[R] M →ₗ[S] N) (p : Submodule R M) :
    (p.baseChange S).map e = Submodule.span S ((fun x => e ((1 : S) ⊗ₜ[R] x)) '' (p : Set M)) := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.map_coe, Set.image_image]
  rfl

private theorem polynomialTensorEquiv_map_ideal (J : Ideal (Polynomial R)) :
    ((J.restrictScalars R).baseChange S).map (polynomialTensorEquiv (R := R) (S := S)).toLinearMap =
      (J.map (Polynomial.mapRingHom (algebraMap R S))).restrictScalars S := by
  let e := polynomialTensorEquiv (R := R) (S := S)
  let i : Polynomial R →ₐ[R] S ⊗[R] Polynomial R := Algebra.TensorProduct.includeRight
  have hJ : (J.restrictScalars R).baseChange S = (J.map i.toRingHom).restrictScalars S :=
    TensorProduct.AlgebraTensorModule.range_lTensor_idealMap S S J
  rw [hJ, ← polynomialTensorEquiv_includeRight, ← Ideal.map_map]
  ext x
  change (∃ y ∈ J.map i.toRingHom, e y = x) ↔ x ∈ Ideal.map e.toRingHom (J.map i.toRingHom)
  rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  exact Iff.rfl

private theorem polynomialTensorEquiv_map_degreeLE (d : ℕ) :
    ((degreeLE R d).baseChange S).map (polynomialTensorEquiv (R := R) (S := S)).toLinearMap =
      degreeLE S d := by
  classical
  rw [degreeLE_eq_span_X_pow, Submodule.baseChange_span, Submodule.map_span,
    Set.image_image, degreeLE_eq_span_X_pow]
  congr 1
  ext x
  simp only [Finset.coe_image, Set.image_image, Set.mem_image, Finset.mem_coe,
    Finset.mem_range, LinearEquiv.coe_coe, AlgEquiv.toLinearEquiv_apply, TensorProduct.mk_apply,
    polynomialTensorEquiv_tmul, one_smul, Polynomial.map_pow, Polynomial.map_X]

/-- Partial elimination ideals commute with flat extension of the coefficient ring. -/
theorem partialEliminationIdeal_map_of_flat [Module.Flat R S]
    (J : Ideal (Polynomial R)) (m : ℕ) :
    partialEliminationIdeal (J.map (Polynomial.mapRingHom (algebraMap R S))) m =
      (partialEliminationIdeal J m).map (algebraMap R S) := by
  cases m with
  | zero => simp
  | succ d =>
    let e := (polynomialTensorEquiv (R := R) (S := S)).toLinearEquiv
    let P := J.restrictScalars R ⊓ degreeLE R d
    change (((J.map (Polynomial.mapRingHom (algebraMap R S))).restrictScalars S) ⊓
      degreeLE S d).map (lcoeff S d) = Ideal.map (algebraMap R S) (P.map (lcoeff R d))
    rw [← polynomialTensorEquiv_map_ideal (S := S),
      ← polynomialTensorEquiv_map_degreeLE (R := R) (S := S) d,
      ← Submodule.map_inf e.toLinearMap e.injective, ← baseChange_inf (R := R) (S := S),
      ← Submodule.map_comp,
      map_span_baseChange]
    change _ = Submodule.span S ((algebraMap R S) '' (P.map (lcoeff R d) : Set R))
    rw [Submodule.map_coe, Set.image_image]
    congr 1
    ext s
    change (∃ p ∈ P, (polynomialTensorEquiv ((1 : S) ⊗ₜ[R] p)).coeff d = s) ↔
      ∃ p ∈ P, (algebraMap R S) (p.coeff d) = s
    simp only [polynomialTensorEquiv_tmul, one_smul, coeff_map]

end QtSelection.Geometry.Polygraph
