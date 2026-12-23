import QtSelection.Geometry.Punctual.IntegralSchemeProduct
import QtSelection.Geometry.Punctual.OrderedChartGeometricDomain

/-!
# Dimension and integrality of the ambient isospectral triple

The three factors have dimensions twice their lengths. Their product is
integral, and every nonempty affine open has the same dimension.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]

variable {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

/-- The structural morphism of the ambient product of the three ordered schemes. -/
abbrev isospectralTripleToBase : isospectralTriple K hn hm h ⟶ Spec (.of K) :=
  pullback.fst (isospectralPairToBase K hn hm) (isospectralToBase K h) ≫
    isospectralPairToBase K hn hm

private theorem locallyOfFiniteType_pullbackToBase {X Y B : Scheme.{u}}
    (f : X ⟶ B) (g : Y ⟶ B) [LocallyOfFiniteType f] [LocallyOfFiniteType g] :
    LocallyOfFiniteType (pullback.fst f g ≫ f) := inferInstance

instance isospectralTripleToBase_locallyOfFiniteType :
    LocallyOfFiniteType (isospectralTripleToBase K hn hm h) := by
  let f := isospectralPairToBase K hn hm
  let g := isospectralToBase K h
  let : LocallyOfFiniteType f := locallyOfFiniteType_pullbackToBase
    (isospectralToBase K hn) (isospectralToBase K hm)
  let : LocallyOfFiniteType g := inferInstanceAs (LocallyOfFiniteType (isospectralToBase K h))
  exact locallyOfFiniteType_pullbackToBase f g

private theorem isospectralTriple_integral_and_dimension :
    IsIntegral (isospectralTriple K hn hm h) ∧
    topologicalKrullDim (isospectralTriple K hn hm h) = ((4 * (n + m) : ℕ) : WithBot ℕ∞) := by
  obtain ⟨hPairIntegral, hPairDim⟩ := Punctual.integral_pullback_and_dimension K
    (isospectralToBase K hn) (isospectralToBase K hm)
  let : IsIntegral (isospectralPair K hn hm) := hPairIntegral
  obtain ⟨hTripleIntegral, hTripleDim⟩ := Punctual.integral_pullback_and_dimension K
    (isospectralPairToBase K hn hm) (isospectralToBase K h)
  refine ⟨hTripleIntegral, ?_⟩
  rw [hTripleDim, hPairDim, isospectralHilbertScheme_topologicalKrullDim,
    isospectralHilbertScheme_topologicalKrullDim, isospectralHilbertScheme_topologicalKrullDim,
    ← Nat.cast_add, ← Nat.cast_add]
  congr 1
  omega

/-- The ambient product of the three isospectral Hilbert schemes is integral. -/
instance isospectralTriple_isIntegral : IsIntegral (isospectralTriple K hn hm h) :=
  (isospectralTriple_integral_and_dimension K hn hm h).1

/-- The ambient product has dimension four times the total input length. -/
theorem isospectralTriple_topologicalKrullDim :
    topologicalKrullDim (isospectralTriple K hn hm h) = ((4 * (n + m) : ℕ) : WithBot ℕ∞) :=
  (isospectralTriple_integral_and_dimension K hn hm h).2


/-- The scalar algebra on an affine chart induced by its map to the base. -/
@[instance_reducible]
def isospectralTripleAffineChartAlgebra {A : CommRingCat.{u}}
    (c : Spec A ⟶ isospectralTriple K hn hm h) : Algebra K A :=
  (Spec.preimage (c ≫ isospectralTripleToBase K hn hm h)).hom.toAlgebra

omit [IsAlgClosed K] in
/-- The scalar map of an affine chart recovers its structural morphism. -/
theorem isospectralTripleAffineChart_spec_algebraMap {A : CommRingCat.{u}}
    (c : Spec A ⟶ isospectralTriple K hn hm h) :
    letI := isospectralTripleAffineChartAlgebra K hn hm h c
    Spec.algebraMap K A = c ≫ isospectralTripleToBase K hn hm h :=
  Spec.map_preimage _

omit [IsAlgClosed K] in
/-- An affine open of the ambient product is of finite type over the base. -/
theorem isospectralTripleAffineChart_finiteType {A : CommRingCat.{u}}
    (c : Spec A ⟶ isospectralTriple K hn hm h) [IsOpenImmersion c] :
    letI := isospectralTripleAffineChartAlgebra K hn hm h c
    Algebra.FiniteType K A := by
  let : Algebra K A := isospectralTripleAffineChartAlgebra K hn hm h c
  have hf : LocallyOfFiniteType (c ≫ isospectralTripleToBase K hn hm h) :=
    locallyOfFiniteType_comp c (isospectralTripleToBase K hn hm h)
  apply RingHom.finiteType_algebraMap.mp
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
  change LocallyOfFiniteType (Spec.algebraMap K A)
  rwa [isospectralTripleAffineChart_spec_algebraMap K hn hm h c]

/-- A nonempty affine open of the ambient product has a domain as coordinate ring. -/
theorem isospectralTripleAffineChart_isDomain {A : CommRingCat.{u}} [Nontrivial A]
    (c : Spec A ⟶ isospectralTriple K hn hm h) [IsOpenImmersion c] : IsDomain A := by
  let : Nonempty (Spec A) := PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
  exact (affine_isIntegral_iff A).mp (isIntegral_of_isOpenImmersion c)

/-- A nonempty affine open of the ambient product has the full dimension. -/
theorem isospectralTripleAffineChart_ringKrullDim {A : CommRingCat.{u}} [Nontrivial A]
    (c : Spec A ⟶ isospectralTriple K hn hm h) [IsOpenImmersion c] :
    ringKrullDim A = ((4 * (n + m) : ℕ) : WithBot ℕ∞) :=
  (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).symm.trans
    ((Punctual.topologicalKrullDim_spec_eq_of_isOpenImmersion K
      (isospectralTripleToBase K hn hm h) c).trans
      (isospectralTriple_topologicalKrullDim K hn hm h))

end QtSelection.Geometry.MonomialChart.Atlas
