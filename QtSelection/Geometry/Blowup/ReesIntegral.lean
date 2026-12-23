import QtSelection.Geometry.Blowup.ReesCover
import Mathlib.AlgebraicGeometry.Properties

/-!
# Integrality of the blowup of a nonzero ideal in a domain
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Blowup

open QtSelection.Algebra.Rees

variable {R : Type*} [CommRing R] [IsDomain R] (I : Ideal R)

/-- The zero homogeneous prime is the generic point of the Rees Proj. -/
def reesGenericPoint (d : R) (hd : d ∈ I) (hne : d ≠ 0) : ProjectiveSpectrum (grading I) where
  asHomogeneousIdeal := ⊥
  isPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.isPrime_bot
  not_irrelevant_le := by
    intro h
    let t := monomial I 1 d (by rwa [pow_one])
    have ht : t ∈ HomogeneousIdeal.irrelevant (grading I) := by
      rw [mem_irrelevant_iff_coeff_zero]
      simp [t, Polynomial.coeff_monomial]
    have hz : t = 0 := by
      have hm := h ht
      change t ∈ (⊥ : HomogeneousIdeal (grading I)).toIdeal at hm
      rw [HomogeneousIdeal.toIdeal_bot] at hm
      exact Ideal.mem_bot.mp hm
    have hc := congrArg (fun a : reesAlgebra I ↦ a.val.coeff 1) hz
    apply hne
    simpa [t] using hc

theorem reesProj_irreducibleSpace (d : R) (hd : d ∈ I) (hne : d ≠ 0) :
    IrreducibleSpace (Proj (grading I)) := by
  let η := reesGenericPoint I d hd hne
  have hc : closure ({η} : Set (ProjectiveSpectrum (grading I))) = Set.univ := by
    rw [← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      ProjectiveSpectrum.vanishingIdeal_singleton]
    ext x
    exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ by
      rw [ProjectiveSpectrum.mem_zeroLocus]
      exact bot_le (α := HomogeneousIdeal (grading I)) (a := x.asHomogeneousIdeal)⟩
  apply (irreducibleSpace_def _).mpr
  change IsIrreducible (Set.univ : Set (ProjectiveSpectrum (grading I)))
  rw [← hc]
  exact isIrreducible_singleton.closure

instance reesProj_isReduced : IsReduced (Proj (grading I)) := by
  let cover := (Proj.affineOpenCover (grading I)).openCover
  let : ∀ i, IsReduced (cover.X i) := by
    intro i
    change (Σ n : ℕ+, grading I n) at i
    let M := Submonoid.powers (i.2 : reesAlgebra I)
    let A := HomogeneousLocalization (grading I) M
    change IsReduced (Spec (CommRingCat.of A))
    apply (affine_isReduced_iff _).mpr
    let val : A →+* Localization M :=
      { toFun := HomogeneousLocalization.val
        map_one' := HomogeneousLocalization.val_one
        map_zero' := HomogeneousLocalization.val_zero
        map_mul' := HomogeneousLocalization.val_mul
        map_add' := HomogeneousLocalization.val_add }
    have hi : Function.Injective val := fun _ _ h ↦
      HomogeneousLocalization.val_injective (𝒜 := grading I) M h
    exact isReduced_of_injective val hi
  exact IsReduced.of_openCover (Proj (grading I)) cover

/-- The blowup of the spectrum of a domain at a nonzero ideal is integral. -/
theorem reesProj_isIntegral (d : R) (hd : d ∈ I) (hne : d ≠ 0) :
    IsIntegral (Proj (grading I)) := by
  let : IrreducibleSpace (Proj (grading I)) := reesProj_irreducibleSpace I d hd hne
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end QtSelection.Geometry.Blowup
