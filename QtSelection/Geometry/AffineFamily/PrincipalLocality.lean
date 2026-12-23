module

public import QtSelection.Geometry.AffineFamily
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Principal-local finite flat affine families

If an ideal extends to constant-length finite flat families on a covering
collection of principal opens, its quotient is finite projective and has the
same rank at every prime.
-/

@[expose] public section

open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

variable {σ R ι : Type*} [CommRing R] {n : ℕ}

/-- The unit ideal condition ensures that every prime lies in a chosen principal open. -/
theorem exists_principalOpen_of_span_range_eq_top (s : ι → R)
    (hSpan : Ideal.span (Set.range s) = ⊤) (p : PrimeSpectrum R) :
    ∃ i, p ∈ (PrimeSpectrum.basicOpen (s i) : Set (PrimeSpectrum R)) := by
  have hCover := PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr hSpan
  have hp : p ∈ (⨆ i, PrimeSpectrum.basicOpen (s i) : TopologicalSpace.Opens (PrimeSpectrum R)) := by
    rw [hCover]
    trivial
  simpa [TopologicalSpace.Opens.coe_iSup] using hp

/-- An affine quotient of constant length on a principal cover is a family of that length. -/
noncomputable def ofPrincipalCover (I : Ideal (MvPolynomial σ R))
    (s : ι → R) (hSpan : Ideal.span (Set.range s) = ⊤)
    (F : ∀ i, AffineFamily σ (Localization.Away (s i)) n)
    (hF : ∀ i, I.map (MvPolynomial.map (algebraMap R (Localization.Away (s i)))) = (F i).ideal) :
    AffineFamily σ R n := by
  let M := MvPolynomial σ R ⧸ I
  let eTensor (i : ι) : Localization.Away (s i) ⊗[R] M ≃ₗ[Localization.Away (s i)]
      MvPolynomial σ (Localization.Away (s i)) ⧸ (F i).ideal :=
    (quotientBaseChangeEquiv (S := Localization.Away (s i)) I).toLinearEquiv.trans
      (Ideal.quotientEquivAlgOfEq (Localization.Away (s i)) (hF i)).toLinearEquiv
  let eLocal (i : ι) : LocalizedModule.Away (s i) M ≃ₗ[Localization.Away (s i)]
      MvPolynomial σ (Localization.Away (s i)) ⧸ (F i).ideal :=
    (LocalizedModule.equivTensorProduct (Submonoid.powers (s i)) M).trans (eTensor i)
  have hPresentation : ∀ i, Module.FinitePresentation (Localization.Away (s i))
      (LocalizedModule.Away (s i) M) := by
    intro i
    have := Module.finitePresentation_of_projective (Localization.Away (s i))
      (MvPolynomial σ (Localization.Away (s i)) ⧸ (F i).ideal)
    exact Module.FinitePresentation.of_equiv (eLocal i).symm
  have : Module.FinitePresentation R M :=
    Module.FinitePresentation.of_localizationSpan (Set.range s) hSpan (by
      rintro ⟨r, i, rfl⟩
      exact hPresentation i)
  have : Module.Projective R M := by
    apply (Module.freeLocus_eq_univ_iff (R := R) (M := M)).mp
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨i, hi⟩ := exists_principalOpen_of_span_range_eq_top s hSpan p
    refine (Module.basicOpen_subset_freeLocus_iff (R := R) (M := M)).mpr ?_ hi
    exact Module.Projective.of_equiv' (eLocal i).symm
  refine ⟨I, inferInstanceAs (Module.Finite R M), inferInstanceAs (Module.Projective R M), ?_⟩
  intro p
  change Module.rankAtStalk (R := R) M p = n
  obtain ⟨i, hi⟩ := exists_principalOpen_of_span_range_eq_top s hSpan p
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away (s i))] at hi
  obtain ⟨q, rfl⟩ := hi
  rw [← Module.rankAtStalk_baseChange (M := M) q,
    congrFun (Module.rankAtStalk_eq_of_equiv (eTensor i)) q, (F i).rankAtStalk_eq]

@[simp] theorem ofPrincipalCover_ideal (I : Ideal (MvPolynomial σ R))
    (s : ι → R) (hSpan : Ideal.span (Set.range s) = ⊤)
    (F : ∀ i, AffineFamily σ (Localization.Away (s i)) n)
    (hF : ∀ i, I.map (MvPolynomial.map (algebraMap R (Localization.Away (s i)))) = (F i).ideal) :
    (ofPrincipalCover I s hSpan F hF).ideal = I := rfl

/-- The global family restricts to each supplied principal-local family. -/
theorem ofPrincipalCover_baseChange (I : Ideal (MvPolynomial σ R))
    (s : ι → R) (hSpan : Ideal.span (Set.range s) = ⊤)
    (F : ∀ i, AffineFamily σ (Localization.Away (s i)) n)
    (hF : ∀ i, I.map (MvPolynomial.map (algebraMap R (Localization.Away (s i)))) = (F i).ideal)
    (i : ι) :
    baseChange (algebraMap R (Localization.Away (s i))) (ofPrincipalCover I s hSpan F hF) =
      F i := by
  apply AffineFamily.ext
  rw [baseChange_ideal, ofPrincipalCover_ideal, hF]

end QtSelection.Geometry.AffineFamily
