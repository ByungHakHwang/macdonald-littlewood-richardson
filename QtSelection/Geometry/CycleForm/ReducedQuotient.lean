import QtSelection.Geometry.CycleForm.BlockAllocation
import QtSelection.Geometry.CycleForm.SupportConverse

/-!
# Cycles of reduced finite plane quotients

Over an algebraically closed field, a reduced Artinian algebra is a product
of copies of the field. Each distinct character gives a different plane
point in the characteristic cycle, and the cycle has the same size as the
basis. Thus the characteristic cycle has no repeats.
-/

noncomputable section

namespace QtSelection.Geometry.CycleForm

open QuadraticChart MvPolynomial

variable {K ι : Type*} [Field K] [IsAlgClosed K] [Fintype ι] [DecidableEq ι]

/-- The characteristic cycle of a reduced finite plane quotient over an algebraically closed
field has no repeated points. -/
theorem nodup_of_formOfAlgebra_planeQuotient_eq_cyclePolynomial
    (I : Ideal (Plane (R := K))) [IsReduced (Plane (R := K) ⧸ I)]
    (b : Module.Basis ι K (Plane (R := K) ⧸ I)) {C : Multiset (K × K)}
    (h : formOfAlgebra b (Ideal.Quotient.mk I (X PlaneVar.x)) (Ideal.Quotient.mk I (X PlaneVar.y)) =
      cyclePolynomial C) : C.Nodup := by
  classical
  let A := Plane (R := K) ⧸ I
  let : Module.Finite K A := Module.Finite.of_basis b
  let : IsArtinianRing A := IsArtinianRing.of_finite K A
  let : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  let e₀ : A ≃ₐ[K] (∀ m : MaximalSpectrum A, A ⧸ m.asIdeal) :=
    (IsArtinianRing.equivPi A).restrictScalars K
  let e₁ (m : MaximalSpectrum A) : (A ⧸ m.asIdeal) ≃ₐ[K] K := by
    letI : m.asIdeal.IsMaximal := m.isMaximal
    letI : Field (A ⧸ m.asIdeal) := Ideal.Quotient.field _
    letI : Module.Finite K (A ⧸ m.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ K m.asIdeal).toLinearMap
        Ideal.Quotient.mk_surjective
    exact (AlgEquiv.ofBijective (Algebra.ofId K _) IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  let e : A ≃ₐ[K] (MaximalSpectrum A → K) := e₀.trans (AlgEquiv.piCongrRight e₁)
  let ev (m : MaximalSpectrum A) : A →ₐ[K] K := (Pi.evalAlgHom K (fun _ ↦ K) m).comp e.toAlgHom
  let x : A := Ideal.Quotient.mk I (X PlaneVar.x)
  let y : A := Ideal.Quotient.mk I (X PlaneVar.y)
  let p (m : MaximalSpectrum A) : K × K := (ev m x, ev m y)
  have hinj : Function.Injective p := by
    intro i j hp
    have he : ev i = ev j := by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro v
      cases v
      · exact congrArg Prod.fst hp
      · exact congrArg Prod.snd hp
    by_contra hn
    have he' := DFunLike.congr_fun he (e.symm (Pi.single i 1))
    change e (e.symm (Pi.single i 1)) i = e (e.symm (Pi.single i 1)) j at he'
    rw [e.apply_symm_apply] at he'
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hn)] at he'
    exact one_ne_zero he'
  have hcard : Fintype.card (MaximalSpectrum A) = Fintype.card ι := by
    have he := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_eq_card_basis b, Module.finrank_pi_fintype] at he
    simpa using he.symm
  have hp_mem (m : MaximalSpectrum A) : p m ∈ C :=
    mem_cyclePolynomial_of_algHom b x y h (ev m)
  have hsub : Finset.univ.image p ⊆ C.toFinset := by
    intro a ha
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp ha
    exact Multiset.mem_toFinset.mpr (hp_mem m)
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp (le_antisymm (Multiset.toFinset_card_le C) ?_)
  calc
    C.card = Fintype.card ι := card_eq_of_formOfAlgebra_eq_cyclePolynomial h
    _ = (Finset.univ.image p).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
    _ ≤ C.toFinset.card := Finset.card_le_card hsub

end QtSelection.Geometry.CycleForm
