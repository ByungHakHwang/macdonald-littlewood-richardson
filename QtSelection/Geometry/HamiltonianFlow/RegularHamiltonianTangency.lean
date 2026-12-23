import QtSelection.Geometry.HamiltonianFlow.DenseVanishing
import QtSelection.Geometry.HamiltonianFlow.RegularHamiltonian

/-!
# Tangency of regular Hamiltonian derivations on reduced affine closures
-/

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

open TraceBridge

variable {K A ι : Type*} [Field K] [CommRing A] [Algebra K A] [Fintype ι]

/-- Specialization of a regular derivation to its tangent at a rational point. -/
def regularDerivationAt (e : A →ₐ[K] K) (D : Derivation K A A) : PointDerivation e := by
  let : Algebra A K := e.toAlgebra
  exact (Algebra.linearMap A K).compDer D

@[simp]
theorem regularDerivationAt_apply (e : A →ₐ[K] K) (D : Derivation K A A) (x : A) :
    regularDerivationAt e D x = e (D x) := rfl

/-- The global contraction equality specializes to the Hamiltonian identity
at every rational point. This includes points at which the scalar happens
to vanish. -/
theorem pointedExactWedgeForm_regularDerivationAt_eq
    (e : A →ₐ[K] K) (c a b : ι → A) (D : Derivation K A A) (s f : A)
    (hD : regularContraction (K := K) c a b D.liftKaehlerDifferential =
      s • KaehlerDifferential.D K A f) (F : PointDerivation e) :
    pointedExactWedgeForm e c a b (regularDerivationAt e D) F = e s * F f := by
  let : Algebra A K := e.toAlgebra
  have h := congrArg F.liftKaehlerDifferential hD
  simp only [regularContraction, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, map_sub,
    Algebra.smul_def, Derivation.liftKaehlerDifferential_comp_D] at h
  change ∑ i, e (c i) * (e (D (a i)) * F (b i) - e (D (b i)) * F (a i)) = e s * F f at h
  simp only [pointedExactWedgeForm, regularDerivationAt_apply]
  simpa only [mul_comm (e (D (b _)))] using h

/-- The finite-wedge form changes sign when the two inputs are exchanged. -/
theorem pointedExactWedgeForm_swap (e : A →ₐ[K] K) (c a b : ι → A)
    (D F : PointDerivation e) :
    pointedExactWedgeForm e c a b F D = -pointedExactWedgeForm e c a b D F := by
  simp only [pointedExactWedgeForm, ← Finset.sum_neg_distrib, ← mul_neg, neg_sub]

/-- The regular Hamiltonian of an equation of a reduced affine closed
scheme preserves its defining ideal if the scheme has Lagrangian tangents
at a dense set of rational points. -/
theorem regularHamiltonian_preserves_radicalIdeal_of_dense_lagrangian
    (c a b : ι → A) (D : Derivation K A A) (s f : A)
    (hD : regularContraction (K := K) c a b D.liftKaehlerDifferential =
      s • KaehlerDifferential.D K A f)
    (I : Ideal A) (hI : I.IsRadical) (hf : f ∈ I) {S : Set (A →ₐ[K] K)}
    (hDense : PrimeSpectrum.zeroLocus (I : Set A) ⊆
      closure ((fun e : A →ₐ[K] K ↦
        (⟨RingHom.ker e.toRingHom, RingHom.ker_isPrime e.toRingHom⟩ : PrimeSpectrum A)) '' S))
    (hLag : ∀ e ∈ S, ∀ V : PointDerivation e,
      (∀ W : PointDerivation e, (∀ y ∈ I, W y = 0) → pointedExactWedgeForm e c a b W V = 0) →
      ∀ y ∈ I, V y = 0) :
    ∀ y ∈ I, D y ∈ I := by
  intro y hy
  apply mem_radicalIdeal_of_vanishing_dense I hI hDense
  rintro _ ⟨e, he, rfl⟩
  let V := regularDerivationAt e D
  have hV (W : PointDerivation e) (hW : ∀ z ∈ I, W z = 0) :
      pointedExactWedgeForm e c a b W V = 0 := by
    rw [pointedExactWedgeForm_swap e c a b V W,
      pointedExactWedgeForm_regularDerivationAt_eq e c a b D s f hD, hW f hf, mul_zero, neg_zero]
  exact hLag e he V hV y hy

end QtSelection.Geometry.HamiltonianFlow
