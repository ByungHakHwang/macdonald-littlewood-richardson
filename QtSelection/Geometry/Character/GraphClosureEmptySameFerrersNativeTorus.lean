import QtSelection.Geometry.Character.GraphClosureEmptyNativeTorus
import QtSelection.Geometry.Character.GraphClosureEmptySameFerrersTorus

/-!
# Affine chart of the native torus on the surviving Hilbert pair
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Algebra.TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

set_option maxHeartbeats 1000000

variable (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n) (a b : Kˣ)

local notation "A" => CoordinateRing K (ferrersWords D)
local notation "R" => PairRing K D D
local notation "σ" => chartScaleEquiv (w := ferrersWords D) a b
local notation "τ" => emptyInputSameFerrersPairScale K D a b
local notation "s" => Spec.map (CommRingCat.ofHom («R» := A) (S := A)
  (AlgHom.toRingHom (AlgEquiv.toAlgHom (σ))))
local notation "t" => Spec.map (CommRingCat.ofHom («R» := R) (S := R)
  (AlgHom.toRingHom (AlgEquiv.toAlgHom (τ))))
local notation "p₁" => Spec.map (CommRingCat.ofHom («R» := A) (S := R)
  (includeLeftRingHom («R» := K)))
local notation "p₂" => Spec.map (CommRingCat.ofHom («R» := A) (S := R)
  (AlgHom.toRingHom (includeRight («R» := K))))
local notation "j" => ferrersChartInclusion K hn D
local notation "c" => chartPairInclusion K D D hn hn
local notation "g" => emptyInputGraphAmbientTorus K hn a b

private theorem pairScaleSpec_fst : t ≫ p₁ = p₁ ≫ s := by
  have h : (AlgHom.toRingHom (AlgEquiv.toAlgHom (τ))).comp (includeLeftRingHom («R» := K) : A →+* R) =
      (includeLeftRingHom («R» := K) : A →+* R).comp (AlgHom.toRingHom (AlgEquiv.toAlgHom (σ))) :=
    congrArg AlgHom.toRingHom (emptyInputSameFerrersPairScale_left K D a b)
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, h]

private theorem pairScaleSpec_snd : t ≫ p₂ = p₂ ≫ s := by
  have h : (AlgHom.toRingHom (AlgEquiv.toAlgHom (τ))).comp (AlgHom.toRingHom (includeRight («R» := K) : A →ₐ[K] R)) =
      (AlgHom.toRingHom (includeRight («R» := K) : A →ₐ[K] R)).comp (AlgHom.toRingHom (AlgEquiv.toAlgHom (σ))) :=
    congrArg AlgHom.toRingHom (emptyInputSameFerrersPairScale_right K D a b)
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, h]

/-- The literal simultaneous torus on the ambient Hilbert pair restricts
to the simultaneous tensor action on the common affine chart. -/
@[reassoc]
theorem emptyInputSameFerrersPairChart_torus : t ≫ c = c ≫ g := by
  have hs : s ≫ j = j ≫ ferrersCoordinateTorus K hn a b :=
    ferrersChartInclusion_coordinateTorus K hn a b D
  apply pullback.hom_ext
  · simp only [Category.assoc, chartPairInclusion_fst, chartPairInclusion_fst_assoc,
      emptyInputGraphAmbientTorus_fst]
    calc
      t ≫ p₁ ≫ j = (t ≫ p₁) ≫ j := (Category.assoc t p₁ j).symm
      _ = (p₁ ≫ s) ≫ j := congrArg (· ≫ j) (pairScaleSpec_fst K D a b)
      _ = p₁ ≫ j ≫ ferrersCoordinateTorus K hn a b :=
        (Category.assoc p₁ s j).trans (congrArg (p₁ ≫ ·) hs)
  · simp only [Category.assoc, chartPairInclusion_snd, chartPairInclusion_snd_assoc,
      emptyInputGraphAmbientTorus_snd]
    calc
      t ≫ p₂ ≫ j = (t ≫ p₂) ≫ j := (Category.assoc t p₂ j).symm
      _ = (p₂ ≫ s) ≫ j := congrArg (· ≫ j) (pairScaleSpec_snd K D a b)
      _ = p₂ ≫ j ≫ ferrersCoordinateTorus K hn a b :=
        (Category.assoc p₂ s j).trans (congrArg (p₂ ≫ ·) hs)

/-- The native ambient action on the chart used by the ordered input
comparison is the same simultaneous tensor action. -/
@[reassoc]
theorem emptyInputHilbertSameFerrersPairChart_torus :
    t ≫ emptyInputHilbertSameFerrersPairChart K D hn =
      emptyInputHilbertSameFerrersPairChart K D hn ≫ g := by
  rw [emptyInputHilbertSameFerrersPairChart_eq]
  exact emptyInputSameFerrersPairChart_torus K D hn a b

end QtSelection.Geometry.Character
