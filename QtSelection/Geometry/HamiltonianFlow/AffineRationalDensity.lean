import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Nullstellensatz

/-!
# Dense rational points in a closed affine scheme
-/

noncomputable section

open Set

namespace QtSelection.Geometry.HamiltonianFlow

universe u

variable {K A : Type u} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]

/-- A closed point of an affine finite type scheme over an algebraically
closed field is the kernel of a rational point. -/
theorem exists_algHom_of_closedPoint [Algebra.FiniteType K A] (x : PrimeSpectrum A)
    (hx : x ∈ closedPoints (PrimeSpectrum A)) :
    ∃ e : A →ₐ[K] K, RingHom.ker e.toRingHom = x.asIdeal := by
  let : x.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hx
  let : Field (A ⧸ x.asIdeal) := Ideal.Quotient.field _
  let : Module.Finite K (A ⧸ x.asIdeal) := finite_of_finite_type_of_isJacobsonRing K _
  let e : (A ⧸ x.asIdeal) ≃ₐ[K] K :=
    (AlgEquiv.ofBijective (Algebra.ofId K _) IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  refine ⟨e.toAlgHom.comp (Ideal.Quotient.mkₐ K x.asIdeal), ?_⟩
  ext a
  change e (Ideal.Quotient.mk x.asIdeal a) = 0 ↔ a ∈ x.asIdeal
  rw [map_eq_zero_iff _ e.injective, Ideal.Quotient.eq_zero_iff_mem]

/-- A dense open of an affine closed subscheme gives rational points dense
in its zero locus inside the ambient spectrum. -/
theorem zeroLocus_subset_closure_rational_points [Algebra.FiniteType K A]
    (I : Ideal A) (U : Set (PrimeSpectrum (A ⧸ I))) (hOpen : IsOpen U) (hDense : Dense U) :
    PrimeSpectrum.zeroLocus (I : Set A) ⊆ closure
      {x : PrimeSpectrum A | ∃ e : (A ⧸ I) →ₐ[K] K,
        (⟨RingHom.ker e.toRingHom, RingHom.ker_isPrime e.toRingHom⟩ : PrimeSpectrum (A ⧸ I)) ∈ U ∧
        x.asIdeal = RingHom.ker (e.comp (Ideal.Quotient.mkₐ K I)).toRingHom} := by
  let : IsJacobsonRing (A ⧸ I) := isJacobsonRing_of_finiteType (A := K)
  let q := PrimeSpectrum.comap (Ideal.Quotient.mk I)
  have hRange : range q = PrimeSpectrum.zeroLocus (I : Set A) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  have hCl : Dense (closedPoints (PrimeSpectrum (A ⧸ I))) := fun x ↦ by
    rw [closure_closedPoints]
    trivial
  have hD := hDense.inter_of_isOpen_left hCl hOpen
  rw [← hRange]
  rintro _ ⟨a, rfl⟩
  apply closure_mono _ (mem_closure_image (PrimeSpectrum.continuous_comap _).continuousAt (hD a))
  rintro _ ⟨b, ⟨hb, hb'⟩, rfl⟩
  obtain ⟨e, he⟩ := exists_algHom_of_closedPoint (K := K) b hb'
  have hEq : (⟨RingHom.ker e.toRingHom, RingHom.ker_isPrime e.toRingHom⟩ : PrimeSpectrum (A ⧸ I)) = b :=
    PrimeSpectrum.ext he
  refine ⟨e, hEq.symm ▸ hb, ?_⟩
  change b.asIdeal.comap (Ideal.Quotient.mk I) = _
  rw [← he, RingHom.comap_ker]
  rfl

end QtSelection.Geometry.HamiltonianFlow
