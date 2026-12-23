import QtSelection.Geometry.Canonical.RelativeExteriorCotangentStalkGerm
import QtSelection.Geometry.Canonical.RelativeExteriorAffineSections
import QtSelection.Geometry.Canonical.SchemePresheafModuleStalkDesc

/-!
# The actual stalk of the relative exterior cotangent sheaf
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [CommRing K] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of K)) (n : ℕ) (x : X)

local notation "S" => X.presheaf.stalk x
local notation "E" => relativeExteriorCotangentPresheaf K f n
local notation "L" => relativeExteriorCotangentSheaf K f n
local notation "ES" => (CommRingCat.KaehlerDifferential (affineBaseStalkRingHom K f x)).exteriorPower n
local notation "η" => (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (E)

/-- The map from the sheaf stalk to algebraic exterior forms in the actual local ring. -/
def relativeExteriorCotangentStalkLinearMap : schemeModuleStalk L x →ₗ[S] ES :=
  schemePresheafModuleStalkDesc E x (relativeExteriorCotangentStalkGermSemilinear K f x n)
    (relativeExteriorCotangentStalkGerm_restrict K f x n)

/-- The comparison evaluates germs by applying the actual local-ring map to
native exterior forms on a neighborhood. -/
theorem relativeExteriorCotangentStalkLinearMap_unitGerm (U : X.Opens) (hx : x ∈ U)
    (z : (E).obj (op U)) :
    relativeExteriorCotangentStalkLinearMap K f n x
      (schemeModuleStalkGerm L x U hx ((η).app (op U) z)) =
    relativeExteriorCotangentStalkGerm K f x n U hx z :=
  schemePresheafModuleStalkDesc_germ E x
    (relativeExteriorCotangentStalkGermSemilinear K f x n)
    (relativeExteriorCotangentStalkGerm_restrict K f x n) U hx z

private theorem relativeExteriorCotangentStalkLinearMap_bijective :
    Function.Bijective (relativeExteriorCotangentStalkLinearMap K f n x) := by
  let l := relativeExteriorCotangentStalkLinearMap K f n x
  constructor
  · apply (injective_iff_map_eq_zero l).mpr
    intro m hm
    obtain ⟨U, hx, hU, w, hw⟩ := (L).presheaf.exists_mem_germ_eq_of_isBasis
      X.isBasis_affineOpens x m
    obtain ⟨z, hz⟩ := (relativeExteriorCotangentSectionsEquiv K f n hU).surjective w
    have hη : (η).app (op U) z = w := (relativeExteriorCotangentSectionsEquiv_apply K f n hU z).symm.trans hz
    let s := schemeModuleStalkGerm L x U hx
    have he : s ((η).app (op U) z) = m := (congrArg s hη).trans hw
    let R := Γ(X, U)
    let g := X.presheaf.germ U x hx
    let M := (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    let _ : Algebra R S := g.hom.toAlgebra
    let _ : IsLocalization M S := hU.isLocalization_stalk ⟨x, hx⟩
    let w₀ := relativeExteriorCotangentStalkGerm K f x n U hx
    let _ : IsLocalizedModule M w₀.hom := relativeExteriorCotangentStalkGerm_isLocalizedModule K f x n hU hx
    have h₀ : w₀.hom z = 0 := (relativeExteriorCotangentStalkLinearMap_unitGerm K f n x U hx z).symm.trans
      ((congrArg l he).trans hm)
    obtain ⟨a, ha⟩ := (IsLocalizedModule.eq_zero_iff M w₀.hom).mp h₀
    have hs : s ((η).app (op U) (a • z)) = algebraMap R S a • m :=
      (congrArg s (((η).app (op U)).hom.map_smul (a : R) z)).trans
        ((s.map_smulₛₗ (a : R) ((η).app (op U) z)).trans (congrArg (algebraMap R S a • ·) he))
    have hzero : s ((η).app (op U) (a • z)) = 0 := by
      rw [ha, map_zero, map_zero]
    exact (IsLocalization.map_units S a).smul_eq_zero.mp (hs.symm.trans hzero)
  · intro y
    obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
    let R := Γ(X, U)
    let g := X.presheaf.germ U x hx
    let M := (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    let _ : Algebra R S := g.hom.toAlgebra
    let _ : IsLocalization M S := hU.isLocalization_stalk ⟨x, hx⟩
    let w := relativeExteriorCotangentStalkGerm K f x n U hx
    let _ : IsLocalizedModule M w.hom := relativeExteriorCotangentStalkGerm_isLocalizedModule K f x n hU hx
    obtain ⟨⟨z, a⟩, ha⟩ := IsLocalizedModule.surj M w.hom y
    let m := schemeModuleStalkGerm L x U hx ((η).app (op U) z)
    let b : S := algebraMap R S a
    have hb : IsUnit b := IsLocalization.map_units S a
    obtain ⟨v, hv⟩ := hb.smul_bijective.surjective m
    refine ⟨v, hb.smul_bijective.injective ?_⟩
    change b • l v = b • y
    exact (l.map_smul b v).symm.trans <| (congrArg l hv).trans <|
      (relativeExteriorCotangentStalkLinearMap_unitGerm K f n x U hx z).trans ha.symm

/-- Exterior powers of the algebraic cotangent module of the native local
ring compute the stalk of the exterior cotangent sheaf. -/
def relativeExteriorCotangentStalkEquiv :
    letI : Algebra K S := affineBaseStalkAlgebra K f x
    schemeModuleStalk L x ≃ₗ[S] (⋀[S]^n (KaehlerDifferential K S)) :=
  LinearEquiv.ofBijective (relativeExteriorCotangentStalkLinearMap K f n x)
    (relativeExteriorCotangentStalkLinearMap_bijective K f n x)

/-- The intrinsic stalk equivalence applies the exterior cotangent map
of the literal section-ring germ on any affine open containing the point. -/
theorem relativeExteriorCotangentStalkEquiv_germ {U : X.Opens} (hU : IsAffineOpen U)
    (hx : x ∈ U) (z : (E).obj (op U)) :
    relativeExteriorCotangentStalkEquiv K f n x
      (schemeModuleStalkGerm L x U hx (relativeExteriorCotangentSectionsEquiv K f n hU z)) =
    relativeExteriorCotangentStalkGerm K f x n U hx z :=
  (congrArg (fun w : Γ(L, U) ↦ relativeExteriorCotangentStalkLinearMap K f n x
    (schemeModuleStalkGerm L x U hx w)) (relativeExteriorCotangentSectionsEquiv_apply K f n hU z)).trans
      (relativeExteriorCotangentStalkLinearMap_unitGerm K f n x U hx z)

end QtSelection.Geometry.Canonical
