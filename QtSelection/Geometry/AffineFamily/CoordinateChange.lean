import QtSelection.Geometry.AffineFamily.DisjointLocus
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Polynomial coordinate changes of affine families

A polynomial automorphism extends along every coefficient homomorphism.
It acts on the defining ideal, and the quotient algebra equivalence
preserves finite projectivity and the rank at every prime.
-/

noncomputable section

namespace QtSelection.Geometry

variable {σ S R T : Type*} [CommRing S] [CommRing R] [CommRing T]

namespace PolynomialCoordinateChange

open MvPolynomial

/-- Extend polynomial substitution by mapping the coefficients of each variable image. -/
def extendHom (f : S →+* R) (e : MvPolynomial σ S →ₐ[S] MvPolynomial σ S) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ fun i ↦ map f (e (X i))

@[simp] theorem extendHom_X (f : S →+* R) (e : MvPolynomial σ S →ₐ[S] MvPolynomial σ S)
    (i : σ) : extendHom f e (X i) = map f (e (X i)) := by
  rw [extendHom, bind₁_X_right]

@[simp] theorem extendHom_id (f : S →+* R) :
    extendHom (σ := σ) f (AlgHom.id S (MvPolynomial σ S)) =
      AlgHom.id R (MvPolynomial σ R) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp

/-- Restricting the extended substitution to polynomials over the original ring agrees
with mapping after the original substitution. -/
theorem extendHom_map (f : S →+* R) (e : MvPolynomial σ S →ₐ[S] MvPolynomial σ S)
    (p : MvPolynomial σ S) : extendHom f e (map f p) = map f (e p) := by
  rw [extendHom, ← map_bind₁]
  exact congrArg (map f) (DFunLike.congr_fun (MvPolynomial.aeval_unique e).symm p)

theorem extendHom_comp (f : S →+* R) (e d : MvPolynomial σ S →ₐ[S] MvPolynomial σ S) :
    extendHom f (d.comp e) = (extendHom f d).comp (extendHom f e) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [extendHom_X, AlgHom.comp_apply, AlgHom.comp_apply, extendHom_X, extendHom_map]

/-- The polynomial automorphism over the new coefficient ring, with the extended inverse. -/
def extend (f : S →+* R) (e : MvPolynomial σ S ≃ₐ[S] MvPolynomial σ S) :
    MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (extendHom f e.toAlgHom) (extendHom f e.symm.toAlgHom)
    (by rw [← extendHom_comp, AlgEquiv.comp_symm, extendHom_id])
    (by rw [← extendHom_comp, AlgEquiv.symm_comp, extendHom_id])

@[simp] theorem extend_X (f : S →+* R) (e : MvPolynomial σ S ≃ₐ[S] MvPolynomial σ S)
    (i : σ) : extend f e (X i) = map f (e (X i)) :=
  extendHom_X f e.toAlgHom i

@[simp] theorem extend_symm (f : S →+* R) (e : MvPolynomial σ S ≃ₐ[S] MvPolynomial σ S) :
    (extend f e).symm = extend f e.symm := by
  ext p
  rfl

@[simp] theorem extend_refl (f : S →+* R) :
    extend (σ := σ) f (AlgEquiv.refl : MvPolynomial σ S ≃ₐ[S] MvPolynomial σ S) =
      (AlgEquiv.refl : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) := by
  apply AlgEquiv.ext
  intro p
  exact DFunLike.congr_fun (extendHom_id f) p

@[simp] theorem extend_id (e : MvPolynomial σ S ≃ₐ[S] MvPolynomial σ S) :
    extend (RingHom.id S) e = e := by
  apply AlgEquiv.ext
  intro p
  change extendHom (RingHom.id S) e.toAlgHom p = e.toAlgHom p
  simpa only [MvPolynomial.map_id] using extendHom_map (RingHom.id S) e.toAlgHom p

theorem extend_trans (f : S →+* R) (e d : MvPolynomial σ S ≃ₐ[S] MvPolynomial σ S) :
    extend f (e.trans d) = (extend f e).trans (extend f d) := by
  apply AlgEquiv.ext
  intro p
  exact DFunLike.congr_fun (extendHom_comp f e.toAlgHom d.toAlgHom) p

/-- A coefficient homomorphism commutes with the corresponding polynomial automorphisms. -/
theorem map_extend (f : S →+* R) (g : R →+* T)
    (e : MvPolynomial σ S ≃ₐ[S] MvPolynomial σ S) (p : MvPolynomial σ R) :
    map g (extend f e p) = extend (g.comp f) e (map g p) := by
  change map g (bind₁ (fun i ↦ map f (e (X i))) p) =
    bind₁ (fun i ↦ map (g.comp f) (e (X i))) (map g p)
  simp only [map_bind₁, map_map]

end PolynomialCoordinateChange

namespace AffineFamily

variable {n m : ℕ}

/-- Apply a polynomial coordinate change to the embedding of a finite flat family. -/
def coordinateChange (F : AffineFamily σ R n)
    (e : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) : AffineFamily σ R n := by
  let I := F.ideal.map e.toRingEquiv.toRingHom
  let q := Ideal.quotientEquivAlg F.ideal I e rfl
  refine ⟨I, Module.Finite.equiv q.toLinearEquiv, Module.Projective.of_equiv' q.toLinearEquiv, ?_⟩
  intro p
  exact (congrFun (Module.rankAtStalk_eq_of_equiv q.toLinearEquiv) p).symm.trans (F.rankAtStalk_eq p)

@[simp] theorem coordinateChange_ideal (F : AffineFamily σ R n)
    (e : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) :
    (F.coordinateChange e).ideal = F.ideal.map e.toRingEquiv.toRingHom := rfl

/-- The coordinate change identifies the two quotient algebras over the same base. -/
def coordinateChangeQuotientEquiv (F : AffineFamily σ R n)
    (e : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) :
    (MvPolynomial σ R ⧸ F.ideal) ≃ₐ[R] (MvPolynomial σ R ⧸ (F.coordinateChange e).ideal) :=
  Ideal.quotientEquivAlg _ _ e rfl

@[simp] theorem coordinateChangeQuotientEquiv_mk (F : AffineFamily σ R n)
    (e : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) (p : MvPolynomial σ R) :
    F.coordinateChangeQuotientEquiv e (Ideal.Quotient.mk F.ideal p) =
      Ideal.Quotient.mk (F.coordinateChange e).ideal (e p) :=
  Ideal.quotientEquivAlg_mk _ e rfl p

@[simp] theorem coordinateChange_refl (F : AffineFamily σ R n) :
    F.coordinateChange (AlgEquiv.refl : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) = F := by
  apply AffineFamily.ext
  change F.ideal.map (RingHom.id _) = F.ideal
  rw [Ideal.map_id]

theorem coordinateChange_trans (F : AffineFamily σ R n)
    (e d : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) :
    (F.coordinateChange e).coordinateChange d = F.coordinateChange (e.trans d) := by
  apply AffineFamily.ext
  rw [coordinateChange_ideal, coordinateChange_ideal, coordinateChange_ideal, Ideal.map_map]
  rfl

@[simp] theorem coordinateChange_symm (F : AffineFamily σ R n)
    (e : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) :
    (F.coordinateChange e).coordinateChange e.symm = F := by
  rw [coordinateChange_trans, AlgEquiv.self_trans_symm, coordinateChange_refl]

/-- Base change transports the embedded coordinate change along the coefficient map. -/
theorem coordinateChange_baseChange (F : AffineFamily σ R n) (f : S →+* R) (g : R →+* T)
    (e : MvPolynomial σ S ≃ₐ[S] MvPolynomial σ S) :
    (F.coordinateChange (PolynomialCoordinateChange.extend f e)).baseChange g =
      (F.baseChange g).coordinateChange (PolynomialCoordinateChange.extend (g.comp f) e) := by
  apply AffineFamily.ext
  simp only [coordinateChange_ideal, baseChange_ideal, Ideal.map_map]
  congr 1
  apply RingHom.ext
  exact PolynomialCoordinateChange.map_extend f g e

/-- Base change between two algebras over the fixed coefficient ring commutes with its
coordinate change. -/
theorem coordinateChange_baseChange_algHom [Algebra S R] [Algebra S T]
    (F : AffineFamily σ R n) (g : R →ₐ[S] T) (e : MvPolynomial σ S ≃ₐ[S] MvPolynomial σ S) :
    (F.coordinateChange (PolynomialCoordinateChange.extend (algebraMap S R) e)).baseChange
      g.toRingHom =
      (F.baseChange g.toRingHom).coordinateChange
        (PolynomialCoordinateChange.extend (algebraMap S T) e) := by
  rw [coordinateChange_baseChange]
  exact congrArg ((F.baseChange g.toRingHom).coordinateChange ∘
    (PolynomialCoordinateChange.extend · e)) (RingHom.ext g.commutes)

theorem coordinateChange_coprime (e : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R)
    {F : AffineFamily σ R n} {G : AffineFamily σ R m} (h : IsCoprime F.ideal G.ideal) :
    IsCoprime (F.coordinateChange e).ideal (G.coordinateChange e).ideal :=
  isCoprime_map e.toRingEquiv.toRingHom h

/-- The ambient coordinate change preserves the disjoint union. -/
theorem coordinateChange_disjointUnion (e : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R)
    (F : AffineFamily σ R n) (G : AffineFamily σ R m) (h : IsCoprime F.ideal G.ideal) :
    (F.disjointUnion G h).coordinateChange e =
      (F.coordinateChange e).disjointUnion (G.coordinateChange e) (coordinateChange_coprime e h) := by
  apply AffineFamily.ext
  simp only [coordinateChange_ideal, disjointUnion_ideal]
  exact map_inf_of_isCoprime e.toRingEquiv.toRingHom h

end AffineFamily
end QtSelection.Geometry
