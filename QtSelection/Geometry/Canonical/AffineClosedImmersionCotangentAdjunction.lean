import QtSelection.Geometry.Canonical.EssentiallySmoothConormalRank
import QtSelection.Geometry.Canonical.RelativeExteriorAffineSections
import QtSelection.Geometry.Canonical.SmoothClosedImmersionAdjunction

/-!
# Cotangent adjunction on the affine sections of a closed immersion

The absolute cotangent sequence of the affine section rings uses the
actual restriction map. Its determinant comparison is transported via
the sheafification units of both exterior cotangent sheaves.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false

section Algebraic

variable (K R S : Type u) [CommRing K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
  [Algebra.FormallySmooth K R] [Algebra.FormallySmooth K S]

/-- The algebraic cotangent splitting identifies the conormal inclusion
with the differentials of equations and the projection with pullback. -/
theorem conormalCotangentSplit_equations (h : Function.Surjective (algebraMap R S)) :
    (∀ (t : S) (a : RingHom.ker (algebraMap R S)),
      conormalCotangentSplit K R S h (t ⊗ₜ[R] D K R (a : R)) = (t ⊗ₜ[R] a, 0)) ∧
    ∀ w, (conormalCotangentSplit K R S h w).2 = mapBaseChange K R S w := by
  let P : Algebra.Extension K S := ⟨R, _, Function.surjInv_eq h⟩
  let _ : Algebra.FormallySmooth K P.Ring := inferInstanceAs (Algebra.FormallySmooth K R)
  let lift := Classical.choose ((P.formallySmooth_iff_split_injection).mp inferInstance)
  let hl := Classical.choose_spec ((P.formallySmooth_iff_split_injection).mp inferInstance)
  let e := (P.exact_cotangentComplex_toKaehler.splitInjectiveEquiv P.toKaehler_surjective) ⟨lift, hl⟩
  constructor
  · intro t a
    have he : P.cotangentComplex (P.cotangentEquiv (t ⊗ₜ[R] a)) = t ⊗ₜ[R] D K R (a : R) := by
      rw [Algebra.Extension.cotangentEquiv_tmul, map_smul, Algebra.Extension.cotangentComplex_mk,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hInc := LinearMap.congr_fun e.property.1 (P.cotangentEquiv (t ⊗ₜ[R] a))
    have hForm : e.val (t ⊗ₜ[R] D K R (a : R)) = (P.cotangentEquiv (t ⊗ₜ[R] a), 0) := by
      rw [← he, hInc]
      exact e.val.apply_symm_apply _
    change (P.cotangentEquiv.symm.prodCongr (LinearEquiv.refl S Ω[S⁄K]))
      (e.val (t ⊗ₜ[R] D K R (a : R))) = _
    rw [hForm]
    exact Prod.ext (P.cotangentEquiv.symm_apply_apply _) rfl
  · intro w
    exact (LinearMap.congr_fun e.property.2 w).symm

end Algebraic

section Sections

variable (K : Type u) [CommRing K] {X Y : Scheme.{u}}
  (i : X ⟶ Y) (f : Y ⟶ Spec (CommRingCat.of K)) (U : Y.Opens)

local notation "R" => Γ(Y, U)
local notation "S" => Γ(X, i ⁻¹ᵁ U)
local notation "α" => ((affineBaseSections K f).app (op U)).hom.toAlgebra
local notation "β" => ((affineBaseSections K (i ≫ f)).app (op (i ⁻¹ᵁ U))).hom.toAlgebra
local notation "ρ" => (i.app U).hom.toAlgebra

/-- The scalars for the absolute cotangent sequence on sections form a
tower for the actual affine section map. -/
theorem affineSectionCotangent_isScalarTower :
    letI : Algebra K R := α
    letI : Algebra K S := β
    letI : Algebra R S := ρ
    IsScalarTower K R S := by
  let _ : Algebra K R := α
  let _ : Algebra K S := β
  let _ : Algebra R S := ρ
  exact IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (affineBaseSections_comp_schemeApp K i f U))

variable [IsClosedImmersion i]

end Sections

end QtSelection.Geometry.Canonical
