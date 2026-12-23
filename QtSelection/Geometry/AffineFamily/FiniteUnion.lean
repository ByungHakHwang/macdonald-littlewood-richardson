import QtSelection.Geometry.AffineFamily
import Mathlib.LinearAlgebra.DirectSum.Finite

/-!
# Finite disjoint unions of affine families
-/

open Function
open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

variable {σ ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S]

/-- The quotient by the intersection of finitely many pairwise comaximal
embedded families is their product as coefficient algebras. -/
noncomputable def finiteDisjointUnionQuotientEquiv {d : ι → ℕ}
    (F : ∀ i, AffineFamily σ R (d i)) (h : Pairwise (IsCoprime on fun i ↦ (F i).ideal)) :
    (MvPolynomial σ R ⧸ ⨅ i, (F i).ideal) ≃ₐ[R]
      (∀ i, MvPolynomial σ R ⧸ (F i).ideal) :=
  AlgEquiv.ofRingEquiv (f := Ideal.quotientInfRingEquivPiQuotient _ h) (fun r ↦ by
    funext i
    rfl)

/-- The union of finitely many pairwise disjoint families has length equal
to the sum of the lengths, including empty blocks. -/
noncomputable def finiteDisjointUnion {d : ι → ℕ}
    (F : ∀ i, AffineFamily σ R (d i)) (h : Pairwise (IsCoprime on fun i ↦ (F i).ideal)) :
    AffineFamily σ R (∑ i, d i) := by
  let e := (finiteDisjointUnionQuotientEquiv F h).toLinearEquiv
  let M i := MvPolynomial σ R ⧸ (F i).ideal
  let hProjective : ∀ i, Module.Projective R (M i) := fun i ↦ (F i).projective_quotient
  let hFinite : ∀ i, Module.Finite R (M i) := fun i ↦ (F i).finite_quotient
  let hPi : Module.Projective R (∀ i, M i) :=
    Module.Projective.of_equiv' DFinsupp.linearEquivFunOnFintype
  refine ⟨⨅ i, (F i).ideal, Module.Finite.equiv e.symm, Module.Projective.of_equiv' e.symm, ?_⟩
  intro p
  rw [congrFun (Module.rankAtStalk_eq_of_equiv e) p, Module.rankAtStalk_pi M,
    finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ (F i).rankAtStalk_eq p

@[simp]
theorem finiteDisjointUnion_ideal {d : ι → ℕ} (F : ∀ i, AffineFamily σ R (d i))
    (h : Pairwise (IsCoprime on fun i ↦ (F i).ideal)) :
    (finiteDisjointUnion F h).ideal = ⨅ i, (F i).ideal := rfl

private theorem prod_eq_iInf_of_pairwise {A : Type*} [CommRing A] (I : ι → Ideal A)
    (h : Pairwise (IsCoprime on I)) : (∏ i, I i) = ⨅ i, I i := by
  classical
  simpa only [Finset.mem_univ, iInf_pos] using
    Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) (J := I) (fun _ _ _ _ hn ↦ h hn)

/-- Finite disjoint union commutes with arbitrary extension of coefficients. -/
theorem baseChange_finiteDisjointUnion {d : ι → ℕ}
    (f : R →+* S) (F : ∀ i, AffineFamily σ R (d i))
    (h : Pairwise (IsCoprime on fun i ↦ (F i).ideal)) :
    (finiteDisjointUnion F h).baseChange f = finiteDisjointUnion (fun i ↦ (F i).baseChange f)
      (fun _ _ hij ↦ baseChange_coprime f (h hij)) := by
  apply AffineFamily.ext
  let g := MvPolynomial.map (σ := σ) f
  change Ideal.map g (⨅ i, (F i).ideal) = ⨅ i, Ideal.map g (F i).ideal
  have h' : Pairwise (IsCoprime on fun i ↦ (F i).ideal.map g) :=
    fun _ _ hij ↦ isCoprime_map g (h hij)
  rw [← prod_eq_iInf_of_pairwise _ h, ← prod_eq_iInf_of_pairwise _ h']
  exact map_prod (Ideal.mapHom g) _ _

section FieldCoefficients

variable {K L : Type*} [Field K] [CommRing L] [Nontrivial L] [Algebra K L]

/-- Extension of coefficients from a field detects membership in every
polynomial ideal. -/
theorem map_polynomial_mem_iff_of_field (I : Ideal (MvPolynomial σ K)) (p : MvPolynomial σ K) :
    MvPolynomial.map (algebraMap K L) p ∈ I.map (MvPolynomial.map (algebraMap K L)) ↔ p ∈ I := by
  let e := quotientBaseChangeEquiv (S := L) I
  have he : e (1 ⊗ₜ[K] Ideal.Quotient.mk I p) =
    Ideal.Quotient.mk (I.map (MvPolynomial.map (algebraMap K L)))
      (MvPolynomial.map (algebraMap K L) p) := by
    dsimp only [e]
    rw [quotientBaseChangeEquiv, AlgEquiv.trans_apply,
      Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul, Ideal.quotientEquivAlg_mk,
      MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  refine ⟨fun hp ↦ ?_, Ideal.mem_map_of_mem _⟩
  have hp' := (Ideal.Quotient.eq_zero_iff_mem).mpr hp
  rw [← he, ← map_zero e, e.injective.eq_iff] at hp'
  have hf : Function.Injective (Algebra.TensorProduct.includeRight :
      (MvPolynomial σ K ⧸ I) →ₐ[K] L ⊗[K] (MvPolynomial σ K ⧸ I)) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap K L).injective
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hf
  rw [map_zero]
  exact hp'

/-- Comaximality of the defining ideals can be checked after any nonzero
extension of a field of coefficients. -/
theorem baseChange_coprime_iff_of_field {n m : ℕ} (F : AffineFamily σ K n)
    (G : AffineFamily σ K m) :
    IsCoprime (F.baseChange (algebraMap K L)).ideal (G.baseChange (algebraMap K L)).ideal ↔
      IsCoprime F.ideal G.ideal := by
  refine ⟨fun h ↦ ?_, baseChange_coprime _⟩
  have hSup := h.sup_eq
  rw [baseChange_ideal, baseChange_ideal, ← Ideal.map_sup] at hSup
  apply Ideal.isCoprime_iff_codisjoint.mpr
  apply codisjoint_iff.mpr
  apply (Ideal.eq_top_iff_one _).mpr
  apply (map_polynomial_mem_iff_of_field (L := L) (F.ideal ⊔ G.ideal) 1).mp
  rw [hSup]
  exact Submodule.mem_top

end FieldCoefficients

end QtSelection.Geometry.AffineFamily
