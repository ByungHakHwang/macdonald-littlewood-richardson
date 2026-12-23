import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalFactor
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalVandermonde

/-!
# Reducedness of the tautological algebra from a dense principal open

A free algebra on a reduced base injects into its localization over a dense
principal open. On an ordered Ferrers chart, dense image of the distinct-label
open also directly gives reducedness through the one-label split injection.
-/

universe u

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

section PrincipalLocalization

variable {R A ι : Type*} [CommRing R] [IsReduced R] [CommRing A] [Algebra R A]

omit [IsReduced R] in
private theorem denseRange_localizationAway_comap {d : R}
    (hd : Dense (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum R))) :
    DenseRange (PrimeSpectrum.comap (algebraMap R (Localization.Away d))) := by
  change Dense (Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away d))))
  rw [PrimeSpectrum.localization_away_comap_range (Localization.Away d) d]
  exact hd

/-- The scalar extension to a dense principal open of a reduced base also detects all elements
of a free algebra. -/
theorem includeRight_localizationAway_injective_of_dense_basicOpen (b : Module.Basis ι R A) {d : R}
    (hd : Dense (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum R))) :
    Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[R] Localization.Away d ⊗[R] A) := by
  let f := algebraMap R (Localization.Away d)
  have hker : RingHom.ker f ≤ nilradical R :=
    (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).mp
      (denseRange_localizationAway_comap hd)
  rw [nilradical_eq_zero] at hker
  have hinj : Function.Injective f :=
    (RingHom.injective_iff_ker_eq_bot f).mpr (le_antisymm hker bot_le)
  intro a a' ha
  change (1 : Localization.Away d) ⊗ₜ[R] a = (1 : Localization.Away d) ⊗ₜ[R] a' at ha
  apply b.repr.injective
  ext i
  have hi := congrArg (fun z ↦ (b.baseChange (Localization.Away d)).repr z i) ha
  apply hinj
  simpa only [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one] using hi

/-- Reducedness descends from tensoring a free algebra with a dense principal localization
of a reduced base. -/
theorem isReduced_of_tensorLocalizationAway_dense_basicOpen (b : Module.Basis ι R A) {d : R}
    (hd : Dense (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum R)))
    [IsReduced (Localization.Away d ⊗[R] A)] : IsReduced A :=
  isReduced_of_injective _ (includeRight_localizationAway_injective_of_dense_basicOpen b hd)

end PrincipalLocalization

open Representable QuadraticChart

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)


end QtSelection.Geometry.MonomialChart.Atlas
