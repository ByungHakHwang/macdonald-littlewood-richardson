module

public import QtSelection.Geometry.DisjointUnion
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Finite flat affine families

An affine family of length `n` in affine space is an ideal whose quotient
is finite projective of constant rank `n`. Ideals retain the embedding in
the ambient affine space, including over a nonreduced base.
-/

@[expose] public section

open scoped TensorProduct

namespace QtSelection.Geometry

variable {σ R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- A family of finite subschemes of constant length in affine space. -/
@[ext] structure AffineFamily (σ R : Type*) [CommRing R] (n : ℕ) where
  ideal : Ideal (MvPolynomial σ R)
  finite_quotient : Module.Finite R (MvPolynomial σ R ⧸ ideal)
  projective_quotient : Module.Projective R (MvPolynomial σ R ⧸ ideal)
  rankAtStalk_eq : ∀ p, Module.rankAtStalk (R := R) (MvPolynomial σ R ⧸ ideal) p = n

attribute [instance] AffineFamily.finite_quotient AffineFamily.projective_quotient

namespace AffineFamily

variable {n m : ℕ}

/-- The quotient after extending the coefficients of the ideal is the
scalar extension of the quotient algebra. -/
noncomputable def quotientBaseChangeEquiv [Algebra R S] (I : Ideal (MvPolynomial σ R)) :
    S ⊗[R] (MvPolynomial σ R ⧸ I) ≃ₐ[S]
      (MvPolynomial σ S ⧸ I.map (MvPolynomial.map (algebraMap R S))) := by
  let e : S ⊗[R] MvPolynomial σ R ≃ₐ[S] MvPolynomial σ S :=
    MvPolynomial.algebraTensorAlgEquiv R S
  refine (Algebra.TensorProduct.tensorQuotientEquiv S (MvPolynomial σ R) S I).trans
    (Ideal.quotientEquivAlg _ _ e ?_)
  change I.map (MvPolynomial.map (algebraMap R S)) =
    (I.map (Algebra.TensorProduct.includeRight (R := R) (A := S)).toRingHom).map
      e.toRingEquiv.toRingHom
  rw [Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro p
  change MvPolynomial.map (algebraMap R S) p = e (1 ⊗ₜ[R] p)
  simp [e]

@[simp]
theorem quotientBaseChangeEquiv_one_tmul_mk [Algebra R S] (I : Ideal (MvPolynomial σ R))
    (p : MvPolynomial σ R) :
    quotientBaseChangeEquiv (S := S) I (1 ⊗ₜ[R] Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk (I.map (MvPolynomial.map (algebraMap R S)))
        (MvPolynomial.map (algebraMap R S) p) := by
  rw [quotientBaseChangeEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul, Ideal.quotientEquivAlg_mk,
    MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]

/-- Reindexing the length leaves the defining ideal unchanged. -/
theorem cast_ideal {a b : ℕ} (e : a = b) (F : AffineFamily σ R a) :
    (e ▸ F : AffineFamily σ R b).ideal = F.ideal := by
  subst e
  rfl

/-- Change the affine base by a ring map, preserving the length. -/
noncomputable def baseChange (f : R →+* S) (F : AffineFamily σ R n) :
    AffineFamily σ S n := by
  letI : Algebra R S := f.toAlgebra
  let e := (quotientBaseChangeEquiv (S := S) F.ideal).toLinearEquiv
  refine ⟨F.ideal.map (MvPolynomial.map f), Module.Finite.equiv e,
    Module.Projective.of_equiv' e, ?_⟩
  intro p
  change Module.rankAtStalk (R := S)
    (MvPolynomial σ S ⧸ F.ideal.map (MvPolynomial.map (algebraMap R S))) p = n
  rw [congrFun (Module.rankAtStalk_eq_of_equiv e.symm) p,
    Module.rankAtStalk_baseChange, F.rankAtStalk_eq]

@[simp] theorem baseChange_ideal (f : R →+* S) (F : AffineFamily σ R n) :
    (baseChange f F).ideal = F.ideal.map (MvPolynomial.map f) :=
  rfl

@[simp] theorem baseChange_id (F : AffineFamily σ R n) :
    baseChange (RingHom.id R) F = F := by
  apply AffineFamily.ext
  rw [baseChange_ideal, show MvPolynomial.map (σ := σ) (RingHom.id R) = RingHom.id _
    from RingHom.ext MvPolynomial.map_id, Ideal.map_id]

theorem baseChange_comp (g : S →+* T) (f : R →+* S) (F : AffineFamily σ R n) :
    baseChange g (baseChange f F) = baseChange (g.comp f) F := by
  apply AffineFamily.ext
  rw [baseChange_ideal, baseChange_ideal, baseChange_ideal, Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro p
  exact MvPolynomial.map_map _ _ _

/-- Disjoint embedded families have a union family of length the sum of the
two lengths. -/
noncomputable def disjointUnion (F : AffineFamily σ R n) (G : AffineFamily σ R m)
    (h : IsCoprime F.ideal G.ideal) : AffineFamily σ R (n + m) := by
  have hModule := disjointUnion_finite_projective (R := R) F.ideal G.ideal h
  refine ⟨F.ideal ⊓ G.ideal, hModule.1, hModule.2, ?_⟩
  intro p
  let e := (disjointUnionAlgEquiv (R := R) F.ideal G.ideal h).toLinearEquiv
  calc
    _ = Module.rankAtStalk (R := R)
        ((MvPolynomial σ R ⧸ F.ideal) × (MvPolynomial σ R ⧸ G.ideal)) p :=
      congrFun (Module.rankAtStalk_eq_of_equiv e) p
    _ = n + m := by
      rw [Module.rankAtStalk_prod, Pi.add_apply, F.rankAtStalk_eq, G.rankAtStalk_eq]

@[simp] theorem disjointUnion_ideal (F : AffineFamily σ R n) (G : AffineFamily σ R m)
    (h : IsCoprime F.ideal G.ideal) : (F.disjointUnion G h).ideal = F.ideal ⊓ G.ideal :=
  rfl

theorem baseChange_coprime (f : R →+* S) {F : AffineFamily σ R n}
    {G : AffineFamily σ R m} (h : IsCoprime F.ideal G.ideal) :
    IsCoprime (baseChange f F).ideal (baseChange f G).ideal := by
  simp only [baseChange_ideal]
  exact isCoprime_map (MvPolynomial.map f) h

/-- Forming a disjoint union is natural in the affine base. -/
theorem baseChange_disjointUnion (f : R →+* S) (F : AffineFamily σ R n)
    (G : AffineFamily σ R m) (h : IsCoprime F.ideal G.ideal) :
    baseChange f (F.disjointUnion G h) =
      (baseChange f F).disjointUnion (baseChange f G) (baseChange_coprime f h) := by
  apply AffineFamily.ext
  simp only [baseChange_ideal, disjointUnion_ideal]
  exact map_inf_of_isCoprime _ h

end AffineFamily
end QtSelection.Geometry
