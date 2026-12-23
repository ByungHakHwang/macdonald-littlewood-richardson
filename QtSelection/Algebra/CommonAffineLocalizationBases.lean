import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Free

/-!
# Common principal neighborhoods for affine bases

Bases at corresponding primes of a ring and a quotient descend to one
distinguished neighborhood. Each basis keeps its original index type.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Algebra


variable {R : Type*} [CommRing R]

/-- A basis over the localization away from `a` gives a basis with the same
index set over any localization away from a multiple of `a`. -/
def basisAwayTensorOfDvd {D : Type*} {M : Type*} {I : Type*} [CommRing D] [Algebra R D]
    [AddCommGroup M] [Module R M] {a d : R} [IsLocalization.Away d D]
    (h : a ∣ d) (b : Module.Basis I (Localization.Away a) (Localization.Away a ⊗[R] M)) :
    Module.Basis I D (D ⊗[R] M) := by
  let A := Localization.Away a
  let hu : IsUnit (algebraMap R D a) := IsLocalization.Away.isUnit_of_dvd d h
  let g : A →+* D := IsLocalization.Away.lift a hu
  let _ : Algebra A D := g.toAlgebra
  let _ : IsScalarTower R A D := IsScalarTower.of_algebraMap_eq'
    (IsLocalization.Away.lift_comp a hu).symm
  exact (b.baseChange D).map (TensorProduct.AlgebraTensorModule.cancelBaseChange R A D D M)

/-- Finitely many chosen finite bases in a localization of finitely
presented modules spread to one distinguished open. An initial denominator
can be kept invertible by requiring it to divide the new denominator. -/
theorem exists_commonAwayTensorBases {κ : Type*} [Fintype κ] (M : κ → Type*) (I : κ → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.FinitePresentation R (M i)]
    [∀ i, Finite (I i)] (T : Submonoid R) (d₀ : T)
    (b : ∀ i, Module.Basis (I i) (Localization T) (Localization T ⊗[R] M i)) :
    ∃ d : T, (d₀ : R) ∣ (d : R) ∧ ∀ i,
      Nonempty (Module.Basis (I i) (Localization.Away (d : R)) (Localization.Away (d : R) ⊗[R] M i)) := by
  classical
  have h (i : κ) : ∃ a : T,
      Nonempty (Module.Basis (I i) (Localization.Away (a : R)) (Localization.Away (a : R) ⊗[R] M i)) := by
    let b' := (b i).map (LocalizedModule.isBaseChange T (M i)).equiv
    obtain ⟨a, ha, c, _⟩ :=
      Module.FinitePresentation.exists_basis_localizedModule_powers T
        (LocalizedModule.mkLinearMap T (M i)) (Localization T) b'
    exact ⟨⟨a, ha⟩, ⟨c.map (LocalizedModule.isBaseChange (.powers a) (M i)).equiv.symm⟩⟩
  choose a ha using h
  let a₁ : T := ∏ i, a i
  let d : T := d₀ * a₁
  refine ⟨d, map_dvd T.subtype (dvd_mul_right d₀ a₁), fun i ↦ ?_⟩
  have hd : a i ∣ d := (Finset.dvd_prod_of_mem a (Finset.mem_univ i)).trans
    (dvd_mul_left a₁ d₀)
  have hdR : (a i : R) ∣ (d : R) := map_dvd T.subtype hd
  exact ⟨basisAwayTensorOfDvd hdR (ha i).some⟩

end QtSelection.Algebra
