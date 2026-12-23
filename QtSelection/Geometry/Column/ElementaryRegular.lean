import QtSelection.Geometry.Column.SplittingCoinvariant
import QtSelection.Geometry.Column.VariableRegular
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.RingTheory.Regular.Flat

/-!
# Regularity of elementary symmetric polynomials

The polynomial algebra in the ordered roots is the splitting algebra of the
universal monic polynomial. It is finite free over the algebra in the
coefficients. The elementary symmetric sequence is the scalar extension of
the coefficient variables.
-/

noncomputable section

open scoped Polynomial
open Polynomial

namespace QtSelection.Geometry.Column

universe u

variable (K : Type u) [CommRing K] (n : ℕ)

local notation "P" => MvPolynomial (Fin n) K
/-- A polynomial ring on independent coefficient variables indexed by `Fin n`. -/
abbrev ElementaryCoefficientRing (K : Type u) [CommRing K] (n : ℕ) :=
  MvPolynomial (ULift.{0} (Fin n)) K

local notation "Coeff" => ElementaryCoefficientRing K n

/-- Substitute the elementary symmetric functions for the coefficient variables. -/
def elementaryCoefficientMap : Coeff →ₐ[K] P :=
  MvPolynomial.aeval (fun i : ULift.{0} (Fin n) ↦ MvPolynomial.esymm (Fin n) K (i.down.val + 1))

/-- Regard the root-variable polynomial ring as an algebra over the coefficient-variable ring. -/
@[instance_reducible]
def elementaryCoefficientAlgebra : Algebra Coeff P :=
  (elementaryCoefficientMap K n).toRingHom.toAlgebra

private def genericSignedCoefficients (i : Fin n) : Coeff :=
  (-1) ^ (n - i.val) * MvPolynomial.X (ULift.up i.rev)

/-- The universal monic polynomial, with its coefficients parametrized by signed
positive elementary symmetric functions. -/
def genericRootPolynomial : Coeff[X] :=
  X ^ n + (by classical exact Polynomial.ofFn n (genericSignedCoefficients K n))

private theorem genericRootPolynomial_monic : (genericRootPolynomial K n).Monic := by
  classical
  unfold genericRootPolynomial
  apply Polynomial.monic_X_pow_add
  apply Polynomial.ofFn_degree_lt

private theorem genericRootPolynomial_natDegree [Nontrivial K] :
    (genericRootPolynomial K n).natDegree = n := by
  classical
  unfold genericRootPolynomial
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
  rw [Polynomial.degree_X_pow]
  apply Polynomial.ofFn_degree_lt

private theorem genericRootPolynomial_coeff_lt (i : Fin n) :
    (genericRootPolynomial K n).coeff i.val = genericSignedCoefficients K n i := by
  classical
  rw [genericRootPolynomial, Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right i.isLt.ne,
    zero_add, Polynomial.ofFn_coeff_eq_val_of_lt _ i.isLt]

private theorem genericRootPolynomial_map_elementary [Nontrivial K] :
    (genericRootPolynomial K n).map (elementaryCoefficientMap K n).toRingHom =
      splittingProduct (MvPolynomial.X (R := K) (σ := Fin n)) := by
  apply Polynomial.ext
  intro k
  by_cases hk : k < n
  · rw [Polynomial.coeff_map, genericRootPolynomial_coeff_lt K n ⟨k, hk⟩,
      genericSignedCoefficients, splittingProduct_coeff (R := K) _ hk.le,
      map_mul, map_pow, map_neg, map_one]
    change (-1) ^ (n - k) * elementaryCoefficientMap K n (MvPolynomial.X (ULift.up (Fin.rev ⟨k, hk⟩))) = _
    have hr : (Fin.rev (⟨k, hk⟩ : Fin n)).val + 1 = n - k := by
      rw [Fin.val_rev]
      change n - (k + 1) + 1 = n - k
      omega
    rw [elementaryCoefficientMap, MvPolynomial.aeval_X, hr, MvPolynomial.aeval_X_left_apply]
  · by_cases hkn : k = n
    · subst k
      have hc : (genericRootPolynomial K n).coeff n = 1 := by
        simpa only [genericRootPolynomial_natDegree K n] using (genericRootPolynomial_monic K n).coeff_natDegree
      rw [Polynomial.coeff_map, hc, map_one, splittingProduct_coeff (R := K) _ le_rfl]
      simp [MvPolynomial.esymm_zero]
    · have hnk : n < k := lt_of_le_of_ne (Nat.le_of_not_gt hk) (Ne.symm hkn)
      have hsplit : (splittingProduct (MvPolynomial.X (R := K) (σ := Fin n))).natDegree = n := by
        rw [splittingProduct, natDegree_finsetProd_X_sub_C_eq_card]
        simp
      rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt,
        map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt]
      · rwa [hsplit]
      · rwa [genericRootPolynomial_natDegree]

/-- The root-variable algebra over the elementary coefficients is the universal splitting algebra. -/
def elementarySplittingEquiv [Nontrivial K] :
    letI : Algebra Coeff P := elementaryCoefficientAlgebra K n
    SplittingAlgebra n (genericRootPolynomial K n) ≃ₐ[Coeff] P := by
  let p := genericRootPolynomial K n
  let Q := SplittingAlgebra n p
  let x := splittingCoordinate (n := n) p
  letI : Algebra Coeff P := elementaryCoefficientAlgebra K n
  letI : IsScalarTower K Coeff P :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext (elementaryCoefficientMap K n).commutes).symm
  have hsplit : p.map (algebraMap Coeff P) = splittingProduct (MvPolynomial.X (R := K) (σ := Fin n)) :=
    genericRootPolynomial_map_elementary K n
  let f : Q →ₐ[Coeff] P := splittingLift p MvPolynomial.X hsplit
  let gK : P →ₐ[K] Q := MvPolynomial.aeval x
  have hcoeff : gK.comp (elementaryCoefficientMap K n) = IsScalarTower.toAlgHom K Coeff Q := by
    apply MvPolynomial.algHom_ext
    intro i
    change gK (elementaryCoefficientMap K n (MvPolynomial.X i)) = algebraMap Coeff Q (MvPolynomial.X i)
    rw [elementaryCoefficientMap, MvPolynomial.aeval_X]
    have hk : i.down.rev.val ≤ n := Nat.le_of_lt i.down.rev.isLt
    have hr : n - i.down.rev.val = i.down.val + 1 := by
      rw [Fin.val_rev]
      have hi := i.down.isLt
      omega
    have h := congrArg (fun q : Q[X] ↦ q.coeff i.down.rev.val) (map_eq_splittingProduct_coordinate n p)
    change (p.map (algebraMap Coeff Q)).coeff i.down.rev.val = (splittingProduct x).coeff i.down.rev.val at h
    rw [Polynomial.coeff_map, show p.coeff i.down.rev.val = genericSignedCoefficients K n i.down.rev from
      genericRootPolynomial_coeff_lt K n i.down.rev, genericSignedCoefficients,
      Fin.rev_rev, map_mul, map_pow, map_neg, map_one,
      splittingProduct_coeff (R := K) _ hk, hr] at h
    exact ((isUnit_one (M := Q)).neg.pow (i.down.val + 1)).mul_left_cancel h.symm
  let g : P →ₐ[Coeff] Q :=
    { __ := gK.toRingHom
      commutes' := fun a ↦ DFunLike.congr_fun hcoeff a }
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · have h : (f.restrictScalars K).comp gK = AlgHom.id K P := by
      apply MvPolynomial.algHom_ext
      intro i
      change f (gK (MvPolynomial.X i)) = MvPolynomial.X i
      rw [show gK (MvPolynomial.X i) = x i from MvPolynomial.aeval_X _ _]
      exact splittingLift_coordinate p _ hsplit i
    apply AlgHom.ext
    intro a
    change f (gK a) = a
    exact DFunLike.congr_fun h a
  · apply splittingAlgHom_ext
    intro i
    change g (f (x i)) = x i
    rw [show f (x i) = MvPolynomial.X i from splittingLift_coordinate p _ hsplit i]
    exact MvPolynomial.aeval_X _ _

/-- The root-variable ring is finite free over its elementary coefficient algebra. -/
theorem elementaryCoefficient_hasBasis [Nontrivial K] :
    letI : Algebra Coeff P := elementaryCoefficientAlgebra K n
    Nonempty (Module.Basis (Fin n.factorial) Coeff P) := by
  let : Algebra Coeff P := elementaryCoefficientAlgebra K n
  obtain ⟨b⟩ := splittingAlgebra_hasBasis n Coeff (genericRootPolynomial K n)
    (genericRootPolynomial_monic K n) (genericRootPolynomial_natDegree K n)
  exact ⟨b.map (elementarySplittingEquiv K n).toLinearEquiv⟩

/-- The ideal of the coinvariant algebra is the ideal of the elementary symmetric sequence. -/
theorem coinvariantIdeal_eq_ofList :
    coinvariantIdeal K n = Ideal.ofList
      (List.ofFn fun i : Fin n ↦ MvPolynomial.esymm (Fin n) K (i.val + 1)) := by
  apply congrArg Ideal.span
  ext r
  exact (List.mem_ofFn' _ _).symm

/-- The positive elementary symmetric functions form a regular sequence in the
ordered root-variable ring. -/
theorem coinvariantElementary_isRegular [Nontrivial K] :
    RingTheory.Sequence.IsRegular P
      (List.ofFn fun i : Fin n ↦ MvPolynomial.esymm (Fin n) K (i.val + 1)) := by
  let e : P ≃ₐ[K] Coeff := MvPolynomial.renameEquiv K (Equiv.ulift.symm : Fin n ≃ ULift.{0} (Fin n))
  have hlist : (List.ofFn (MvPolynomial.X (R := K) (σ := Fin n))).map e.toRingEquiv =
      List.ofFn (fun i : Fin n ↦ (MvPolynomial.X (ULift.up i) : Coeff)) := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact MvPolynomial.rename_X _ _
  have : RingHomInvPair (↑e.toRingEquiv : P →+* Coeff) (↑e.toRingEquiv.symm : Coeff →+* P) :=
    RingHomInvPair.of_ringEquiv e.toRingEquiv
  have := RingHomInvPair.symm (↑e.toRingEquiv : P →+* Coeff) (↑e.toRingEquiv.symm : Coeff →+* P)
  have hvar' := (e.toRingEquiv.toSemilinearEquiv.isRegular_congr' _).mp (mvPolynomial_X_isRegular K n)
  change RingTheory.Sequence.IsRegular Coeff
    ((List.ofFn (MvPolynomial.X (R := K) (σ := Fin n))).map e.toRingEquiv) at hvar'
  rw [hlist] at hvar'
  let : Algebra Coeff P := elementaryCoefficientAlgebra K n
  obtain ⟨b⟩ := elementaryCoefficient_hasBasis K n
  have : Module.Free Coeff P := Module.Free.of_basis b
  have hreg := hvar'.of_faithfullyFlat (S := P)
  have hmap : (List.ofFn (fun i : Fin n ↦ (MvPolynomial.X (ULift.up i) : Coeff))).map
      (algebraMap Coeff P) = List.ofFn (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) K (i.val + 1)) := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact MvPolynomial.aeval_X _ _
  exact hmap ▸ hreg

/-- The elementary symmetric sequence is weakly regular, giving exactness of its Koszul complex. -/
theorem coinvariantElementary_isWeaklyRegular [Nontrivial K] :
    RingTheory.Sequence.IsWeaklyRegular P
      (List.ofFn fun i : Fin n ↦ MvPolynomial.esymm (Fin n) K (i.val + 1)) :=
  (coinvariantElementary_isRegular K n).toIsWeaklyRegular

end QtSelection.Geometry.Column
