import QtSelection.Geometry.HamiltonianFlow.AffineRationalDensity
import QtSelection.Geometry.HamiltonianFlow.RegularHamiltonianTangency

/-!
# Global Hamiltonian derivations on finite type affine charts
-/

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

open TraceBridge

universe u

variable {K A : Type u} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {ι : Type*} [Fintype ι]

local notation "Ω" => KaehlerDifferential K A

/-- If the regular finite-wedge form is nondegenerate at every rational
point, the affine Hamiltonian derivation has its exact contraction identity,
without a scalar factor. -/
theorem exists_regularHamiltonian_of_nondegenerate [Module.Projective A Ω] [Module.Finite A Ω]
    (c a b : ι → A)
    (hNondeg : ∀ (e : A →ₐ[K] K) (F : PointDerivation e),
      (∀ D : PointDerivation e, pointedExactWedgeForm e c a b D F = 0) → F = 0)
    (f : A) : ∃ D : Derivation K A A,
      regularContraction (K := K) c a b D.liftKaehlerDifferential = KaehlerDifferential.D K A f := by
  let C := regularContraction (K := K) c a b
  let d := KaehlerDifferential.D K A f
  let I : Ideal A := (LinearMap.range C).comap (LinearMap.toSpanSingleton A Ω d)
  have hI : I = ⊤ := by
    by_contra h
    obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal I h
    let : p.IsMaximal := hp
    obtain ⟨e, he⟩ := exists_algHom_of_closedPoint (K := K) ⟨p, inferInstance⟩
      ((PrimeSpectrum.isClosed_singleton_iff_isMaximal ⟨p, inferInstance⟩).mpr hp)
    obtain ⟨s, D, hs, hD⟩ := exists_regularHamiltonian_of_pointedNondegenerate e c a b (hNondeg e) f
    have hsI : s ∈ I := ⟨D.liftKaehlerDifferential, hD⟩
    have hsp : s ∈ p := hle hsI
    change RingHom.ker e.toRingHom = p at he
    rw [← he] at hsp
    change e s = 0 at hsp
    exact one_ne_zero (hs.symm.trans hsp)
  have h1 : (1 : A) ∈ I := hI ▸ Submodule.mem_top
  obtain ⟨D, hD⟩ : d ∈ LinearMap.range C := by simpa [I, LinearMap.toSpanSingleton] using h1
  refine ⟨D.compDer (KaehlerDifferential.D K A), ?_⟩
  have hLift : (D.compDer (KaehlerDifferential.D K A)).liftKaehlerDifferential = D :=
    (KaehlerDifferential.linearMapEquivDerivation (R := K) (S := A) (M := A)).symm_apply_apply D
  rw [hLift]
  exact hD

end QtSelection.Geometry.HamiltonianFlow
