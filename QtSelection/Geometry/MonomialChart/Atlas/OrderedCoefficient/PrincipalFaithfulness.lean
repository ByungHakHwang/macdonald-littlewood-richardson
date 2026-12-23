import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Scalar faithfulness from a dense principal open

A principal open whose image is dense in a reduced base detects the base
scalars acting on its defining element.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

variable {R C : Type*} [CommRing R] [CommRing C] [Algebra R C] [IsReduced R]

/-- If the principal open of `d` has dense image in a reduced base, its defining element has
zero scalar annihilator. -/
theorem smul_injective_of_dense_principal (d : C)
    (h : DenseRange (PrimeSpectrum.comap ((algebraMap C (Localization.Away d)).comp
      (algebraMap R C)))) : Function.Injective (fun r : R ↦ r • d) := by
  let f := (algebraMap C (Localization.Away d)).comp (algebraMap R C)
  have hker : RingHom.ker f ≤ nilradical R :=
    (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (f := f)).mp h
  rw [nilradical_eq_zero] at hker
  have hinj : Function.Injective f := (RingHom.injective_iff_ker_eq_bot (f := f)).mpr (le_antisymm hker bot_le)
  intro x y hxy
  apply hinj
  have heq : algebraMap R C x * d = algebraMap R C y * d :=
    (Algebra.smul_def x d).symm.trans (hxy.trans (Algebra.smul_def y d))
  have hloc := congrArg (algebraMap C (Localization.Away d)) heq
  rw [map_mul, map_mul] at hloc
  exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d).mul_right_cancel hloc

end QtSelection.Geometry.MonomialChart.Atlas
