module

public import QtSelection.Geometry.AffineFamily
public import Mathlib.RingTheory.Flat.Rank

/-!
# The affine families of lengths zero and one

Length zero is the empty family, and length one in affine space is the
graph of a unique tuple of points over the base ring.
-/

@[expose] public section

namespace QtSelection.Geometry.AffineFamily

open MvPolynomial

variable {σ R : Type*} [CommRing R]

noncomputable section

theorem ideal_eq_top_of_length_zero (F : AffineFamily σ R 0) : F.ideal = ⊤ := by
  have hRank : Module.rankAtStalk (R := R) (MvPolynomial σ R ⧸ F.ideal) = 0 :=
    funext F.rankAtStalk_eq
  have h : Subsingleton (MvPolynomial σ R ⧸ F.ideal) :=
    (Module.rankAtStalk_eq_zero_iff_subsingleton (R := R)).mp hRank
  exact Ideal.Quotient.subsingleton_iff.mp h

/-- The empty family in affine space. -/
def empty : AffineFamily σ R 0 where
  ideal := ⊤
  finite_quotient := inferInstance
  projective_quotient := inferInstance
  rankAtStalk_eq p := by
    rw [Module.rankAtStalk_eq_zero_of_subsingleton]
    rfl

instance : Unique (AffineFamily σ R 0) where
  default := empty
  uniq F := AffineFamily.ext (ideal_eq_top_of_length_zero F)

/-- The ideal cutting out a point over its affine base. -/
def pointIdeal (c : σ → R) : Ideal (MvPolynomial σ R) :=
  RingHom.ker (aeval c).toRingHom

/-- The quotient by the point ideal is the base ring. -/
def pointQuotientEquiv (c : σ → R) :
    (MvPolynomial σ R ⧸ pointIdeal c) ≃ₐ[R] R := by
  let eval : MvPolynomial σ R →ₐ[R] R := aeval c
  have hEval : Function.RightInverse (C : R → MvPolynomial σ R) eval := by
    intro r
    exact aeval_C c r
  change (MvPolynomial σ R ⧸ RingHom.ker eval.toRingHom) ≃ₐ[R] R
  exact Ideal.quotientKerAlgEquivOfRightInverse hEval

/-- View a point of affine space as a length-one family. -/
def ofPoint (c : σ → R) : AffineFamily σ R 1 where
  ideal := pointIdeal c
  finite_quotient := Module.Finite.equiv (pointQuotientEquiv c).toLinearEquiv.symm
  projective_quotient := Module.Projective.of_equiv' (pointQuotientEquiv c).toLinearEquiv.symm
  rankAtStalk_eq p := by
    have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨p⟩
    rw [congrFun (Module.rankAtStalk_eq_of_equiv (pointQuotientEquiv c).toLinearEquiv) p,
      Module.rankAtStalk_self]
    rfl

theorem ofPoint_injective : Function.Injective (ofPoint (σ := σ) (R := R)) := by
  intro c d h
  have hIdeal : pointIdeal c = pointIdeal d := congrArg AffineFamily.ideal h
  funext i
  have hMem : X i - C (c i) ∈ pointIdeal c := by simp [pointIdeal, RingHom.mem_ker]
  rw [hIdeal, pointIdeal, RingHom.mem_ker] at hMem
  exact (sub_eq_zero.mp (by simpa using hMem) : d i = c i).symm

/-- The point equations generate the evaluation kernel over any base ring. -/
theorem pointIdeal_eq_span (c : σ → R) :
    pointIdeal c = Ideal.span (Set.range (fun i ↦ X i - C (c i))) := by
  let J : Ideal (MvPolynomial σ R) := Ideal.span (Set.range (fun i ↦ X i - C (c i)))
  apply le_antisymm _ (Ideal.span_le.mpr ?_)
  · let π := Ideal.Quotient.mkₐ R J
    have hπ : π = (Algebra.ofId R _).comp (aeval c) := by
      apply MvPolynomial.algHom_ext
      intro i
      have hMem : X i - C (c i) ∈ J := Ideal.subset_span (Set.mem_range_self i)
      have hEq : π (X i) = π (C (c i)) := by
        apply sub_eq_zero.mp
        rw [← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hMem
      rw [AlgHom.comp_apply, aeval_X, hEq]
      exact π.commutes (c i)
    intro p hp
    have heval : aeval c p = 0 := RingHom.mem_ker.mp hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π p = 0
    rw [hπ, AlgHom.comp_apply, heval, map_zero]
  · rintro p ⟨i, rfl⟩
    simp [pointIdeal, RingHom.mem_ker]

/-- The description of length-one families by points commutes with base change. -/
theorem baseChange_ofPoint {S : Type*} [CommRing S] (f : R →+* S) (c : σ → R) :
    baseChange f (ofPoint c) = ofPoint (f ∘ c) := by
  apply AffineFamily.ext
  rw [baseChange_ideal]
  change (pointIdeal c).map (MvPolynomial.map f) = pointIdeal (f ∘ c)
  rw [pointIdeal_eq_span, pointIdeal_eq_span, Ideal.map_span]
  congr 1
  ext p
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, by simp⟩

end

end QtSelection.Geometry.AffineFamily
