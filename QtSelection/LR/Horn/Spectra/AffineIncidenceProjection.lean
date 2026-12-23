import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-!
# Projection of affine incidence equations

Chevalley's theorem for spectra also describes the projection of polynomial
incidence equations on closed points. A prime witness over an evaluation
ideal can be extended to a maximal ideal without changing its base point.
-/

noncomputable section

open MvPolynomial Topology

namespace QtSelection.LR.Horn

variable {k ι κ : Type*} [Field k]

private abbrev projectionRingHom (k ι κ : Type*) [Field k] :
    MvPolynomial ι k →+* MvPolynomial (κ ⊕ ι) k :=
  (MvPolynomial.rename Sum.inr).toRingHom

private theorem projectionRingHom_finitePresentation [Finite κ] :
    (projectionRingHom k ι κ).FinitePresentation := by
  let e := MvPolynomial.sumAlgEquiv k κ ι
  have hC : (MvPolynomial.C :
      MvPolynomial ι k →+* MvPolynomial κ (MvPolynomial ι k)).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr inferInstance
  have he : e.symm.toRingEquiv.toRingHom.FinitePresentation :=
    .of_bijective e.symm.bijective
  have hComp : e.symm.toRingEquiv.toRingHom.comp MvPolynomial.C =
      projectionRingHom k ι κ := by
    have h := congrArg AlgHom.toRingHom (MvPolynomial.sumAlgEquiv_comp_rename_inr k κ ι)
    change e.toRingEquiv.toRingHom.comp (projectionRingHom k ι κ) = MvPolynomial.C at h
    rw [← h]
    apply RingHom.ext
    intro p
    exact e.symm_apply_apply _
  rw [← hComp]
  exact he.comp hC

private theorem pointToPoint_injective :
    Function.Injective (MvPolynomial.pointToPoint (k := k) (K := k) (σ := ι)) := by
  intro x y h
  funext i
  have hm : (MvPolynomial.X i - MvPolynomial.C (x i) : MvPolynomial ι k) ∈
      (MvPolynomial.pointToPoint (k := k) (K := k) x).asIdeal := by
    change _ ∈ MvPolynomial.vanishingIdeal k {x}
    simp
  rw [h] at hm
  change _ ∈ MvPolynomial.vanishingIdeal k {y} at hm
  rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, map_sub, aeval_X, aeval_C] at hm
  simpa using (sub_eq_zero.mp hm).symm

private theorem comap_projectionRingHom_pointToPoint (w : κ ⊕ ι → k) :
    PrimeSpectrum.comap (projectionRingHom k ι κ)
      (MvPolynomial.pointToPoint (k := k) (K := k) w) =
        MvPolynomial.pointToPoint (k := k) (K := k) (w ∘ Sum.inr) := by
  ext p
  change MvPolynomial.rename Sum.inr p ∈ MvPolynomial.vanishingIdeal k {w} ↔
    p ∈ MvPolynomial.vanishingIdeal k {w ∘ Sum.inr}
  rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, MvPolynomial.mem_vanishingIdeal_singleton_iff,
    MvPolynomial.aeval_rename]

/-- Existence of a field-valued witness for polynomial equations is the
pullback of the constructible image of the affine equation locus. -/
theorem exists_pointToPoint_constructible_projection [IsAlgClosed k] [Finite ι] [Finite κ]
    (I : Ideal (MvPolynomial (κ ⊕ ι) k)) :
    ∃ S : Set (PrimeSpectrum (MvPolynomial ι k)), IsConstructible S ∧
      ∀ x : ι → k, MvPolynomial.pointToPoint (k := k) (K := k) x ∈ S ↔
        ∃ y : κ → k, Sum.elim y x ∈ MvPolynomial.zeroLocus k I := by
  let f := projectionRingHom k ι κ
  let Z := PrimeSpectrum.zeroLocus (I : Set (MvPolynomial (κ ⊕ ι) k))
  refine ⟨PrimeSpectrum.comap f '' Z, PrimeSpectrum.isConstructible_comap_image
    projectionRingHom_finitePresentation ?_, ?_⟩
  · have hC := PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg I.fg_of_isNoetherianRing
    exact (hC.isConstructible (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl).of_compl
  intro x
  constructor
  · rintro ⟨z, hz, hzBase⟩
    obtain ⟨m, hm, hzm⟩ := Ideal.exists_le_maximal z.asIdeal z.isPrime.ne_top
    obtain ⟨w, hw⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k hm
    have hBaseLe : MvPolynomial.vanishingIdeal k {x} ≤ m.comap f := by
      intro p hp
      apply hzm
      change p ∈ (PrimeSpectrum.comap f z).asIdeal
      rw [hzBase]
      exact hp
    have hmBase : MvPolynomial.vanishingIdeal k {x} = m.comap f :=
      (inferInstance : (MvPolynomial.vanishingIdeal k {x}).IsMaximal).eq_of_le
        (Ideal.comap_ne_top f hm.ne_top) hBaseLe
    have he : PrimeSpectrum.comap f (MvPolynomial.pointToPoint (k := k) (K := k) w) =
        MvPolynomial.pointToPoint (k := k) (K := k) x := by
      apply PrimeSpectrum.ext
      change (MvPolynomial.vanishingIdeal k {w}).comap f = _
      rw [← hw, ← hmBase]
      rfl
    have hBase : w ∘ Sum.inr = x := pointToPoint_injective
      ((comap_projectionRingHom_pointToPoint w).symm.trans he)
    have he' : Sum.elim (w ∘ Sum.inl) x = w := by
      funext i
      cases i with
      | inl j => rfl
      | inr j => exact (congrFun hBase j).symm
    refine ⟨w ∘ Sum.inl, ?_⟩
    rw [he']
    intro p hp
    have hm' : p ∈ m := hzm (hz hp)
    rw [hw, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hm'
    exact hm'
  · rintro ⟨y, hy⟩
    refine ⟨MvPolynomial.pointToPoint (k := k) (K := k) (Sum.elim y x), ?_, ?_⟩
    · intro p hp
      exact (MvPolynomial.mem_vanishingIdeal_singleton_iff _ _).mpr (hy p hp)
    · exact comap_projectionRingHom_pointToPoint (Sum.elim y x)

end QtSelection.LR.Horn
