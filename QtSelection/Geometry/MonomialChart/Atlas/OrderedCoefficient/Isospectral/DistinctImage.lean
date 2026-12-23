import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.Distinct

/-!
# The Hilbert image of the distinct ordered configurations
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)
open CycleForm

universe u

variable (K : Type u) [Field K] [Algebra ℚ K] {n : ℕ} (hn : 0 < n)

/-- The image in the Hilbert scheme of the distinct locus in the actual isospectral scheme. -/
def distinctHilbertImage : Set (ferrersScheme K hn) :=
  (isospectralToHilbert K hn) '' (isospectralDistinctOpen K hn : Set (isospectralHilbertScheme K hn))

/-- A field-valued plane family with the characteristic form of a distinct
ordered tuple belongs to the distinct Hilbert image. -/
theorem familyToFerrers_mem_distinctHilbertImage_of_orderedForm
    (F : AffineFamily PlaneVar K n) (p : OrderedLabel.{u} n → K × K)
    (hp : Function.Injective p) (hForm : planeFamilyForm F = orderedPointForm p) :
    familyToFerrers (S := K) hn F (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K) ∈ distinctHilbertImage K hn := by
  obtain ⟨q, hQ, hP⟩ := (hasIsospectralLift_family_iff K hn F p).mpr hForm
  let z : PrimeSpectrum K := ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨q z, ?_, ?_⟩
  · change (q ≫ isospectralToOrderedPoints K hn) z ∈ orderedDistinctOpen K n
    rw [hP]
    exact (orderedPointOf_mem_orderedDistinctOpen_iff K p).mpr hp
  · change (q ≫ isospectralToHilbert K hn) z = _
    rw [hQ]

omit [Algebra ℚ K] in
/-- The generic point of the ordered affine space is a distinct configuration. -/
theorem orderedDistinctOpen_nonempty : (orderedDistinctOpen K n : Set (orderedPointSpace K n)).Nonempty := by
  let z : PrimeSpectrum (OrderedCoordinateRing K n) := ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨z, (mem_orderedDistinctOpen_iff K z).mpr ?_⟩
  intro i j hij
  left
  change MvPolynomial.X (i, false) - MvPolynomial.X (j, false) ∉ (⊥ : Ideal (OrderedCoordinateRing K n))
  rw [Ideal.mem_bot]
  exact fun h ↦ hij (congrArg Prod.fst (MvPolynomial.X_injective (sub_eq_zero.mp h)))

/-- The genuine morphism from distinct ordered configurations taking their reduced union. -/
def orderedDistinctConfigurationToFerrers : (orderedDistinctOpen K n : Scheme) ⟶ ferrersScheme K hn :=
  (isospectralDistinctIso K hn).inv ≫ (isospectralDistinctOpen K hn).ι ≫ isospectralToHilbert K hn

/-- The two descriptions of the distinct Hilbert image agree on scheme points. -/
theorem range_orderedDistinctConfigurationToFerrers :
    Set.range (orderedDistinctConfigurationToFerrers K hn) = distinctHilbertImage K hn := by
  ext y
  let e := isospectralDistinctIso K hn
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(isospectralDistinctOpen K hn).ι (e.inv p), (e.inv p).property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    let x' : (isospectralDistinctOpen K hn : Scheme) := ⟨x, hx⟩
    have hInv : e.inv (e.hom x') = x' := by
      change (e.hom ≫ e.inv) x' = x'
      rw [Iso.hom_inv_id]
      rfl
    refine ⟨e.hom x', ?_⟩
    change isospectralToHilbert K hn ((isospectralDistinctOpen K hn).ι (e.inv (e.hom x'))) = _
    rw [hInv]
    rfl

/-- The image of the distinct ordered configuration scheme is irreducible. -/
theorem distinctHilbertImage_isIrreducible : IsIrreducible (distinctHilbertImage K hn) := by
  let _ : Nonempty (orderedDistinctOpen K n : Scheme) := by
    obtain ⟨p, hp⟩ := orderedDistinctOpen_nonempty (n := n) K
    exact ⟨⟨p, hp⟩⟩
  let _ : IrreducibleSpace (orderedDistinctOpen K n : Scheme) :=
    (orderedDistinctOpen K n).ι.isOpenEmbedding.irreducibleSpace
  rw [← range_orderedDistinctConfigurationToFerrers, ← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _
    (orderedDistinctConfigurationToFerrers K hn).continuous.continuousOn

end QtSelection.Geometry.MonomialChart.Atlas
