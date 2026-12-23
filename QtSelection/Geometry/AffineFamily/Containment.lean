import QtSelection.Geometry.AffineFamily
import Mathlib.RingTheory.Flat.LocallyFree

/-!
# Inclusion between finite locally free affine families
-/

namespace QtSelection.Geometry.AffineFamily

variable {σ R : Type*} [CommRing R] {n m : ℕ}

/-- Inclusion of ideals defining finite locally free families of the same
constant rank is equality. -/
theorem eq_of_ideal_le (F G : AffineFamily σ R n) (h : F.ideal ≤ G.ideal) : F = G := by
  let f := Ideal.Quotient.factorₐ R h
  have hsurj : Function.Surjective f := Ideal.Quotient.factor_surjective h
  have hRank (p : PrimeSpectrum R) : Module.rankAtStalk (MvPolynomial σ R ⧸ F.ideal) p =
      Module.rankAtStalk (MvPolynomial σ R ⧸ G.ideal) p :=
    (F.rankAtStalk_eq p).trans (G.rankAtStalk_eq p).symm
  have hinj : Function.Injective f := (Module.bijective_of_surjective_of_rankAtStalk_eq
    (φ := f.toLinearMap) hsurj (fun m _ ↦ hRank ⟨m, inferInstance⟩)).injective
  apply AffineFamily.ext
  refine le_antisymm h fun g hg ↦ ?_
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hinj
  change f (Ideal.Quotient.mk F.ideal g) = f 0
  rw [Ideal.Quotient.factorₐ_apply_mk, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hg

/-- On the disjoint-support locus, containment of the output ideal in both
input ideals forces the output family to be their union. -/
theorem eq_disjointUnion_of_ideal_le (F : AffineFamily σ R n) (G : AffineFamily σ R m)
    (H : AffineFamily σ R (n + m)) (hCoprime : IsCoprime F.ideal G.ideal)
    (hF : H.ideal ≤ F.ideal) (hG : H.ideal ≤ G.ideal) : H = F.disjointUnion G hCoprime :=
  H.eq_of_ideal_le (F.disjointUnion G hCoprime) (by
    rw [disjointUnion_ideal]
    exact le_inf hF hG)

end QtSelection.Geometry.AffineFamily
