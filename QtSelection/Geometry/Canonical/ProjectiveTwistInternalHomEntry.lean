import QtSelection.Geometry.Canonical.ProjectivePositiveTwistSheafMatrices
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistComplementInternalHom
import QtSelection.Geometry.Canonical.ProjectiveTwistInternalHomPrecomp

/-!
# Polynomial entries of projective internal Hom matrices

The canonical internal Hom comparisons carry precomposition with one
homogeneous polynomial entry to multiplication between positive twists.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory CategoryTheory.Limits

universe u

namespace QtSelection.Geometry.Canonical

private theorem transportInternalHomPrecompSquare {X : Scheme.{u}} {A B S T N : X.Modules}
    {α α' : S ⟶ schemeModuleInternalHom B N} {β β' : T ⟶ schemeModuleInternalHom A N}
    {f f' : A ⟶ B} {g g' : S ⟶ T}
    (hα : α = α') (hβ : β = β') (hf : f = f') (hg : g = g')
    (h : α' ≫ schemeModuleInternalHomPrecomp f' = g' ≫ β') :
    α ≫ schemeModuleInternalHomPrecomp f = g ≫ β := by
  rw [hα, hβ, hf, hg]
  exact h

end QtSelection.Geometry.Canonical

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

variable (R : Type u) [CommRing R] (m : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "K" => (m + 1 + 1)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) R
local notation "Pos" => positiveTwistingSheaf R (m + 1)
local notation "ω" => relativeExteriorCotangentSheaf R (projectiveSpaceToSpec R (m + 1)) (m + 1)

private theorem byNormalizingTwistEntry
    (Q : ∀ (a b c d : ℕ), a = K + c → b = K + d → ProjectiveTwistMatrixEntry R m a b → Prop)
    (hz : ∀ c d, Q (K + c) (K + d) c d rfl rfl .zero)
    (hm : ∀ d e (p : 𝒜 e), Q (K + (d + e)) (K + d) (d + e) d rfl rfl
      (.polynomial e (Nat.add_assoc K d e).symm p))
    {a b c d : ℕ} (ha : a = K + c) (hb : b = K + d) (p : ProjectiveTwistMatrixEntry R m a b) :
    Q a b c d ha hb p := by
  subst a
  subst b
  cases p with
  | zero => exact hz c d
  | polynomial e h p =>
    have hc : c = d + e := Nat.add_left_cancel (h.trans (Nat.add_assoc K d e))
    subst c
    exact hm d e p

private theorem twistComplementIso_hom_normalized (c : ℕ) :
    (projectiveTwistComplementInternalHomIso R m (rfl : K + c = K + c)).hom =
      (projectiveTwistInternalHomIso R m c).hom := rfl

private theorem twistPositiveEntry_normalized (d e : ℕ) (p : 𝒜 e) :
    projectiveTwistMatrixEntryPositiveSheaf R m
      (rfl : K + (d + e) = K + (d + e)) (rfl : K + d = K + d)
      (.polynomial e (Nat.add_assoc K d e).symm p) =
        positiveTwistMultiplication R (m + 1) d e p := by
  let μ : Pos d ⟶ Pos (d + e) := positiveTwistMultiplication R (m + 1) d e p
  change μ ≫ 𝟙 (Pos (d + e)) = μ
  exact Category.comp_id μ

private theorem twistNegativeEntry_normalized (d e : ℕ) (p : 𝒜 e) :
    projectiveTwistMatrixEntrySheaf R m (.polynomial e (Nat.add_assoc K d e).symm p) =
      complementaryNegativeTwistMultiplication R m d e p := by
  rfl

private theorem polynomialComplementPrecomp_normalized (d e : ℕ) (p : 𝒜 e) :
    let hi : K + (d + e) = K + (d + e) := rfl
    let hj : K + d = K + d := rfl
    let a : ProjectiveTwistMatrixEntry R m (K + (d + e)) (K + d) :=
      .polynomial e (Nat.add_assoc K d e).symm p
    (projectiveTwistComplementInternalHomIso R m hj).hom ≫
      schemeModuleInternalHomPrecomp (N := ω) (projectiveTwistMatrixEntrySheaf R m a) =
      projectiveTwistMatrixEntryPositiveSheaf R m hi hj a ≫
        (projectiveTwistComplementInternalHomIso R m hi).hom := by
  exact transportInternalHomPrecompSquare (N := ω)
    (twistComplementIso_hom_normalized R m d) (twistComplementIso_hom_normalized R m (d + e))
    (twistNegativeEntry_normalized R m d e p) (twistPositiveEntry_normalized R m d e p)
    (projectiveTwistInternalHomIso_precomp_polynomial R m d e p)

/-- The line isomorphisms identify each precomposition map with its positive entry. -/
theorem projectiveTwistComplementInternalHomIso_precomp_entry {a b c d : ℕ}
    (ha : a = K + c) (hb : b = K + d) (p : ProjectiveTwistMatrixEntry R m a b) :
    (projectiveTwistComplementInternalHomIso R m hb).hom ≫
      schemeModuleInternalHomPrecomp (N := ω) (projectiveTwistMatrixEntrySheaf R m p) =
      projectiveTwistMatrixEntryPositiveSheaf R m ha hb p ≫
        (projectiveTwistComplementInternalHomIso R m ha).hom := by
  refine byNormalizingTwistEntry R m (fun _ _ _ _ ha hb p =>
    (projectiveTwistComplementInternalHomIso R m hb).hom ≫
      schemeModuleInternalHomPrecomp (N := ω) (projectiveTwistMatrixEntrySheaf R m p) =
      projectiveTwistMatrixEntryPositiveSheaf R m ha hb p ≫
        (projectiveTwistComplementInternalHomIso R m ha).hom) ?_ ?_ ha hb p
  · intro c d
    simp only [projectiveTwistMatrixEntryPositiveSheaf, projectiveTwistMatrixEntrySheaf_zero,
      schemeModuleInternalHomPrecomp_zero, comp_zero, zero_comp]
  · exact polynomialComplementPrecomp_normalized R m

end QtSelection.Geometry.Canonical.ProjectiveSpace
