import QtSelection.Geometry.Canonical.SmoothClosedImmersionCotangent

/-!
# Codimension from the cotangent sequence of smooth local algebras
-/

noncomputable section

open scoped TensorProduct
open KaehlerDifferential

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "I" => RingHom.ker (algebraMap S U)
set_option hygiene true

variable (K S U : Type u) [CommRing K] [CommRing S] [CommRing U]
  [Algebra K S] [Algebra K U] [Algebra S U] [IsScalarTower K S U]
  [Algebra.FormallySmooth K S] [Algebra.FormallySmooth K U]

/-- The cotangent sequence of a surjection splits if both algebras are
formally smooth over the base. The construction also applies to localizations
of smooth finite-type algebras. -/
def conormalCotangentSplit (h : Function.Surjective (algebraMap S U)) :
    U ⊗[S] Ω[S⁄K] ≃ₗ[U] (U ⊗[S] I) × Ω[U⁄K] := by
  let P : Algebra.Extension K U := ⟨S, _, Function.surjInv_eq h⟩
  let : Algebra.FormallySmooth K P.Ring := inferInstanceAs (Algebra.FormallySmooth K S)
  let lift := Classical.choose ((P.formallySmooth_iff_split_injection).mp inferInstance)
  let hl := Classical.choose_spec ((P.formallySmooth_iff_split_injection).mp inferInstance)
  let e := (P.exact_cotangentComplex_toKaehler.splitInjectiveEquiv P.toKaehler_surjective) ⟨lift, hl⟩
  exact e.val.trans (P.cotangentEquiv.symm.prodCongr (LinearEquiv.refl U Ω[U⁄K]))

/-- The conormal rank is the difference of the ambient and source
cotangent ranks. -/
theorem finrank_conormal_of_cotangent_ranks (h : Function.Surjective (algebraMap S U))
    [StrongRankCondition U] [Module.Free U (U ⊗[S] I)] [Module.Free U Ω[U⁄K]]
    [Module.Finite U (U ⊗[S] I)] [Module.Finite U Ω[U⁄K]]
    {r d : ℕ} (hAmbient : Module.finrank U (U ⊗[S] Ω[S⁄K]) = r + d)
    (hSource : Module.finrank U Ω[U⁄K] = d) :
    Module.finrank U (U ⊗[S] I) = r := by
  have hs := (conormalCotangentSplit K S U h).finrank_eq
  rw [hAmbient, Module.finrank_prod, hSource] at hs
  exact Nat.add_right_cancel hs.symm

end QtSelection.Geometry.Canonical
