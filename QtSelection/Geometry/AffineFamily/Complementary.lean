import QtSelection.Geometry.AffineFamily

/-!
# Affine families from complementary ideals

Complementary closed subschemes of a finite flat family have finite
projective coordinate modules. Their lengths can be read on residue-field
fibres, or after extending those fibres to geometric points.
-/

noncomputable section

namespace QtSelection.Geometry.AffineFamily

variable {σ R : Type*} [CommRing R]

/-- A complementary quotient is a direct summand of the coordinate algebra. -/
theorem quotient_finite_projective_of_complementary_left {k : ℕ} (H : AffineFamily σ R k)
    (I J : Ideal (MvPolynomial σ R)) (hCop : IsCoprime I J) (hInf : H.ideal = I ⊓ J) :
    Module.Finite R (MvPolynomial σ R ⧸ I) ∧ Module.Projective R (MvPolynomial σ R ⧸ I) := by
  let e : (MvPolynomial σ R ⧸ H.ideal) ≃ₗ[R]
      (MvPolynomial σ R ⧸ I) × (MvPolynomial σ R ⧸ J) :=
    (Ideal.quotientEquivAlgOfEq R hInf).toLinearEquiv.trans
      (disjointUnionAlgEquiv (R := R) I J hCop).toLinearEquiv
  let fst := LinearMap.fst R (MvPolynomial σ R ⧸ I) (MvPolynomial σ R ⧸ J)
  let inl := LinearMap.inl R (MvPolynomial σ R ⧸ I) (MvPolynomial σ R ⧸ J)
  let p := fst.comp e.toLinearMap
  let s := e.symm.toLinearMap.comp inl
  have hSplit : p.comp s = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (e (e.symm (x, 0))).1 = x
    rw [e.apply_symm_apply]
  exact ⟨Module.Finite.of_surjective p (fun x ↦ ⟨s x, DFunLike.congr_fun hSplit x⟩),
    Module.Projective.of_split s p hSplit⟩

/-- The dimension of a field-valued fibre is the rank at its image prime. -/
theorem rankAtStalk_quotient_eq_finrank_of_field
    (I : Ideal (MvPolynomial σ R)) [Module.Flat R (MvPolynomial σ R ⧸ I)]
    [Module.Finite R (MvPolynomial σ R ⧸ I)] {K : Type*} [Field K] (f : R →+* K) :
    Module.rankAtStalk (R := R) (MvPolynomial σ R ⧸ I)
        (PrimeSpectrum.comap f ⟨⊥, Ideal.isPrime_bot⟩) =
      Module.finrank K (MvPolynomial σ K ⧸ I.map (MvPolynomial.map f)) := by
  let : Algebra R K := f.toAlgebra
  let q : PrimeSpectrum K := ⟨⊥, Ideal.isPrime_bot⟩
  let e := (quotientBaseChangeEquiv (S := K) I).toLinearEquiv
  change Module.rankAtStalk (R := R) (MvPolynomial σ R ⧸ I)
      (PrimeSpectrum.comap (algebraMap R K) q) = _
  rw [← Module.rankAtStalk_baseChange (M := MvPolynomial σ R ⧸ I) q,
    Module.rankAtStalk_eq_finrank_of_free]
  exact e.finrank_eq

/-- The rank of an embedded quotient is its residue-field dimension. -/
theorem rankAtStalk_quotient_eq_finrank_residueField
    (I : Ideal (MvPolynomial σ R)) [Module.Flat R (MvPolynomial σ R ⧸ I)]
    [Module.Finite R (MvPolynomial σ R ⧸ I)] (p : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) (MvPolynomial σ R ⧸ I) p =
      Module.finrank p.asIdeal.ResidueField
        (MvPolynomial σ p.asIdeal.ResidueField ⧸ I.map
          (MvPolynomial.map (algebraMap R p.asIdeal.ResidueField))) := by
  rw [Module.rankAtStalk_eq]
  exact (quotientBaseChangeEquiv (S := p.asIdeal.ResidueField) I).toLinearEquiv.finrank_eq

/-- Extending the residue field preserves the dimension used to compute the rank. -/
theorem rankAtStalk_quotient_eq_finrank_of_residueField_extension
    (I : Ideal (MvPolynomial σ R)) [Module.Flat R (MvPolynomial σ R ⧸ I)]
    [Module.Finite R (MvPolynomial σ R ⧸ I)] (p : PrimeSpectrum R)
    {K : Type*} [Field K] (g : p.asIdeal.ResidueField →+* K) :
    Module.rankAtStalk (R := R) (MvPolynomial σ R ⧸ I) p =
      Module.finrank K (MvPolynomial σ K ⧸ I.map
        (MvPolynomial.map (g.comp (algebraMap R p.asIdeal.ResidueField)))) := by
  let f := g.comp (algebraMap R p.asIdeal.ResidueField)
  have hPrime : PrimeSpectrum.comap f ⟨⊥, Ideal.isPrime_bot⟩ = p := by
    apply PrimeSpectrum.ext
    ext x
    change g (algebraMap R p.asIdeal.ResidueField x) ∈ (⊥ : Ideal K) ↔ x ∈ p.asIdeal
    rw [Ideal.mem_bot, map_eq_zero_iff g g.injective, ← RingHom.mem_ker,
      Ideal.ker_algebraMap_residueField]
  exact (congrArg (Module.rankAtStalk (R := R) (MvPolynomial σ R ⧸ I)) hPrime.symm).trans
    (rankAtStalk_quotient_eq_finrank_of_field I f)

/-- The left component with the prescribed residue-field length. -/
def complementaryLeft {k n : ℕ} (H : AffineFamily σ R k)
    (I J : Ideal (MvPolynomial σ R)) (hCop : IsCoprime I J) (hInf : H.ideal = I ⊓ J)
    (hRank : ∀ p : PrimeSpectrum R, Module.finrank p.asIdeal.ResidueField
      (MvPolynomial σ p.asIdeal.ResidueField ⧸ I.map
        (MvPolynomial.map (algebraMap R p.asIdeal.ResidueField))) = n) : AffineFamily σ R n := by
  obtain ⟨hFinite, hProjective⟩ := quotient_finite_projective_of_complementary_left H I J hCop hInf
  let : Module.Finite R (MvPolynomial σ R ⧸ I) := hFinite
  let : Module.Projective R (MvPolynomial σ R ⧸ I) := hProjective
  exact ⟨I, hFinite, hProjective, fun p ↦
    (rankAtStalk_quotient_eq_finrank_residueField I p).trans (hRank p)⟩

@[simp]
theorem complementaryLeft_ideal {k n : ℕ} (H : AffineFamily σ R k)
    (I J : Ideal (MvPolynomial σ R)) (hCop : IsCoprime I J) (hInf : H.ideal = I ⊓ J)
    (hRank : ∀ p : PrimeSpectrum R, Module.finrank p.asIdeal.ResidueField
      (MvPolynomial σ p.asIdeal.ResidueField ⧸ I.map
        (MvPolynomial.map (algebraMap R p.asIdeal.ResidueField))) = n) :
    (complementaryLeft H I J hCop hInf hRank).ideal = I := rfl

/-- The right component with the prescribed residue-field length. -/
def complementaryRight {k m : ℕ} (H : AffineFamily σ R k)
    (I J : Ideal (MvPolynomial σ R)) (hCop : IsCoprime I J) (hInf : H.ideal = I ⊓ J)
    (hRank : ∀ p : PrimeSpectrum R, Module.finrank p.asIdeal.ResidueField
      (MvPolynomial σ p.asIdeal.ResidueField ⧸ J.map
        (MvPolynomial.map (algebraMap R p.asIdeal.ResidueField))) = m) : AffineFamily σ R m :=
  complementaryLeft H J I hCop.symm (hInf.trans (inf_comm I J)) hRank

@[simp]
theorem complementaryRight_ideal {k m : ℕ} (H : AffineFamily σ R k)
    (I J : Ideal (MvPolynomial σ R)) (hCop : IsCoprime I J) (hInf : H.ideal = I ⊓ J)
    (hRank : ∀ p : PrimeSpectrum R, Module.finrank p.asIdeal.ResidueField
      (MvPolynomial σ p.asIdeal.ResidueField ⧸ J.map
        (MvPolynomial.map (algebraMap R p.asIdeal.ResidueField))) = m) :
    (complementaryRight H I J hCop hInf hRank).ideal = J := rfl

end QtSelection.Geometry.AffineFamily
