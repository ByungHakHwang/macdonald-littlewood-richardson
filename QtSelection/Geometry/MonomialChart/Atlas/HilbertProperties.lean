import QtSelection.Geometry.MonomialChart.Atlas.Hilbert
import QtSelection.Geometry.MonomialChart.Atlas.FinitePresentation
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Properties of the plane Hilbert scheme in every length

The Ferrers charts yield a separated, quasi-compact morphism locally of
finite presentation. These properties extend to length zero, whose
structural morphism is the identity.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S]

instance hilbertToBase_isSeparated (n : ℕ) : IsSeparated (hilbertToBase S n) := by
  cases n with
  | zero =>
    change IsSeparated (𝟙 (Spec (CommRingCat.of S)))
    infer_instance
  | succ n => exact ferrersToBase_isSeparated S (Nat.succ_pos n)

instance hilbertToBase_locallyOfFinitePresentation (n : ℕ) :
    LocallyOfFinitePresentation (hilbertToBase S n) := by
  cases n with
  | zero =>
    change LocallyOfFinitePresentation (𝟙 (Spec (CommRingCat.of S)))
    infer_instance
  | succ n => exact ferrersToBase_locallyOfFinitePresentation S (Nat.succ_pos n)

instance hilbertToBase_quasiCompact (n : ℕ) : QuasiCompact (hilbertToBase S n) := by
  cases n with
  | zero =>
    change QuasiCompact (𝟙 (Spec (CommRingCat.of S)))
    infer_instance
  | succ n => exact ferrersToBase_quasiCompact S (Nat.succ_pos n)

/-- Over a Noetherian coefficient ring, the plane Hilbert scheme is Noetherian. -/
instance hilbertScheme_isNoetherian [IsNoetherianRing S] (n : ℕ) :
    IsNoetherian (hilbertScheme S n) where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (hilbertToBase S n)
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (hilbertToBase S n)

end QtSelection.Geometry.MonomialChart.Atlas
