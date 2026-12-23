import QtSelection.Geometry.Canonical.AffineBaseDifferentials
import QtSelection.Geometry.Canonical.AffineBaseSectionsTower
import QtSelection.Geometry.Canonical.KaehlerTransitivityFrame
import QtSelection.Geometry.Canonical.ProjectiveChartExteriorGenerator
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.RelativeVolumeForm

/-!
# Absolute projective volume forms

Wedging a coefficient volume with the oriented ratio differentials
gives absolute volume forms. Their restriction and overlap identities
use the same projective cocycle as the relative volume forms.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory Opposite
open Scheme.Modules.GlueOfCocycle Module MvPolynomial
open scoped KaehlerDifferential

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable (K R : Type u) [CommRing K] [CommRing R] [Algebra K R]

/-! The next lemmas use a variable scheme, so the kernel does not unfold projective space. -/

section VolumeForm

variable {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) {d m : ℕ}
  (b : Basis (Fin d) R (CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap K R))))

local notation "Δ" => relativeCotangentPresheaf K (f ≫ Spec.algebraMap K R)
local notation "E" => relativeExteriorCotangentPresheaf K (f ≫ Spec.algebraMap K R) (d + m)

private def volumeBaseVectors (W : X.Opens) (j : Fin d) : (Δ).obj (op W) :=
  affineBaseDifferentialsToSection K R f (op W) (b j)

private def volumeVectors {W : X.Opens} (r : Fin m → Γ(X, W)) : Fin (d + m) → (Δ).obj (op W) :=
  Fin.append (volumeBaseVectors K R f b W)
    fun j ↦ relativeSectionDerivation K (f ≫ Spec.algebraMap K R) W (r j)

private theorem volumeVectors_restrict {W Z : X.Opens} (k : Z ≤ W)
    (r : Fin m → Γ(X, W)) (r' : Fin m → Γ(X, Z))
    (hr : ∀ j, X.presheaf.map (homOfLE k).op (r j) = r' j) (j : Fin (d + m)) :
    (Δ).map (homOfLE k).op (volumeVectors K R f b r j) = volumeVectors K R f b r' j := by
  refine Fin.addCases (fun u => ?_) (fun u => ?_) j
  · simp only [volumeVectors, Fin.append_left, volumeBaseVectors]
    exact affineBaseDifferentialsToSection_restrict K R f (homOfLE k).op (b u)
  · simp only [volumeVectors, Fin.append_right]
    exact (relativeSectionDerivation_restrict K _ k _).trans (congrArg _ (hr u))

private theorem wedge_ιMulti_append {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {s t : ℕ} (x : Fin s → M) (y : Fin t → M) :
    exteriorPower.wedge A M s t (exteriorPower.ιMulti A s x) (exteriorPower.ιMulti A t y) =
      exteriorPower.ιMulti A (s + t) (Fin.append x y) := by
  apply Subtype.ext
  simp only [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_mul_ιMulti]

private def volumeWedge (W : X.Opens) :
    (⋀[Γ(X, W)]^m ((Δ).obj (op W))) →ₗ[Γ(X, W)] ⋀[Γ(X, W)]^(d + m) ((Δ).obj (op W)) :=
  exteriorPower.wedge Γ(X, W) ((Δ).obj (op W)) d m
    (exteriorPower.ιMulti Γ(X, W) d (volumeBaseVectors K R f b W))

private theorem relativeVolumeForm_eq_wedge (s : ℤ) {W : X.Opens} (r : Fin m → Γ(X, W)) :
    relativeVolumeForm K (f ≫ Spec.algebraMap K R) s (volumeVectors K R f b r) = volumeWedge K R f b W
      ((s : Γ(X, W)) • exteriorPower.ιMulti Γ(X, W) m
        fun j ↦ relativeSectionDerivation K (f ≫ Spec.algebraMap K R) W (r j)) :=
  (congrArg ((s : Γ(X, W)) • ·) (wedge_ιMulti_append (volumeBaseVectors K R f b W) _).symm).trans
    ((volumeWedge K R f b W).map_smul _ _).symm

/-- If the sections over `W` are formally smooth over the coefficient ring and have a coordinate
basis of relative differentials, the absolute volume form generates the determinant freely. -/
private theorem volumeForm_bijective_smul {W : X.Opens} [aR : Algebra R Γ(X, W)]
    (haR : aR = ((affineBaseSections R f).app (op W)).hom.toAlgebra)
    [Algebra.FormallySmooth R Γ(X, W)] (c : Basis (Fin m) Γ(X, W) Ω[Γ(X, W)⁄R])
    {r : Fin m → Γ(X, W)} (hc : ∀ j, c j = KaehlerDifferential.D R Γ(X, W) (r j)) (s : ℤˣ) :
    Function.Bijective fun a : Γ(X, W) =>
      a • relativeVolumeForm K (f ≫ Spec.algebraMap K R) s (volumeVectors K R f b r) := by
  let _ : Algebra K R := (algebraMap K R).toAlgebra
  let _ : Algebra K Γ(X, W) :=
    ((affineBaseSections K (f ≫ Spec.algebraMap K R)).app (op W)).hom.toAlgebra
  have : IsScalarTower K R Γ(X, W) := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    subst haR
    exact congrArg CommRingCat.Hom.hom (affineBaseSections_comp_algebraMap K R f (op W))
  have hw (j : Fin m) : KaehlerDifferential.map K R Γ(X, W) Γ(X, W)
      (KaehlerDifferential.D K Γ(X, W) (r j)) = c j :=
    (KaehlerDifferential.map_D K R Γ(X, W) Γ(X, W) (r j)).trans (hc j).symm
  have h := kaehlerTransitivityBasis_eq_append K R Γ(X, W) b c _ hw
  subst haR
  exact relativeVolumeForm_bijective_smul K (f ≫ Spec.algebraMap K R) _ h s

end VolumeForm

variable (n : ℕ) {d : ℕ}
  (b : Basis (Fin d) R (CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap K R))))

local notation "P" => projectiveSpace R (n + 1)
local notation "V" => standardOpen R (n + 1)
local notation "f" => projectiveSpaceToSpec R (n + 1)
local notation "g" => projectiveSpaceToSpec R (n + 1) ≫ Spec.algebraMap K R
local notation "E" => relativeExteriorCotangentPresheaf K (g) (d + (n + 1))
local notation "L" => relativeExteriorCotangentSheaf K (g) (d + (n + 1))
local notation "c" => negativeTwistingCocycle R (n + 1) (n + 2)

private def absoluteRatios (i : Fin (n + 1 + 1)) {W : (P).Opens} (h : W ≤ V i)
    (j : Fin (n + 1)) : Γ((P), W) :=
  rO h (coordinateRatioSection R (n + 1) i (projectiveChartFrame i j).val)

/-- The absolute form wedges the coefficient vectors with the oriented
coordinate-ratio vectors. -/
def projectiveAbsoluteExteriorForm (i : Fin (n + 1 + 1)) {W : (P).Opens} (h : W ≤ V i) :
    (E).obj (op W) :=
  relativeVolumeForm K (g) (Equiv.Perm.sign (Equiv.swap 0 i))
    (volumeVectors K R (f) b (absoluteRatios R n i h))

/-- The absolute form generates the actual section module on its standard chart. -/
theorem projectiveAbsoluteExteriorForm_bijective_smul (i : Fin (n + 1 + 1)) :
    Function.Bijective fun a : Γ((P), V i) => a • projectiveAbsoluteExteriorForm K R n b i le_rfl :=
  let _ := projectiveSectionAlgebra R (n + 1) (V i)
  have := projectiveChartSection_formallySmooth R (n + 1) i
  volumeForm_bijective_smul K R (f) b rfl _
    (projectiveChartSectionCotangentBasis_reindex_apply R i) (Equiv.Perm.sign (Equiv.swap 0 i))

/-- Absolute projective exterior forms commute with restriction. -/
theorem projectiveAbsoluteExteriorForm_restrict (i : Fin (n + 1 + 1))
    {W Z : (P).Opens} (h : W ≤ V i) (k : Z ≤ W) :
    (E).map (homOfLE k).op (projectiveAbsoluteExteriorForm K R n b i h) =
      projectiveAbsoluteExteriorForm K R n b i (k.trans h) :=
  relativeVolumeForm_restrict K (g) _ k _ _ (volumeVectors_restrict K R (f) b k _ _ fun _ ↦ rO_rO h k _)

private theorem absoluteExteriorForm_eq_wedge (i : Fin (n + 1 + 1))
    {W : (P).Opens} (h : W ≤ V i) :
    projectiveAbsoluteExteriorForm K R n b i h = volumeWedge K R (f) b W
      (projectiveOrientedRatioWedge R i h (relativeSectionDerivation K (g) W)) :=
  relativeVolumeForm_eq_wedge K R (f) b _ (absoluteRatios R n i h)

/-- On every common subopen the absolute forms have the native
negative-twist transition. -/
theorem projectiveAbsoluteExteriorForm_transition (i j : ULift.{u} (Fin (n + 1 + 1)))
    {W : (P).Opens} (h : W ≤ V i.down ⊓ V j.down) :
    projectiveAbsoluteExteriorForm K R n b j.down (h.trans inf_le_right) =
      rO h ((c).u i j) • projectiveAbsoluteExteriorForm K R n b i.down (h.trans inf_le_left) := by
  let F := volumeWedge K R (f) (m := n + 1) b W
  exact (absoluteExteriorForm_eq_wedge K R n b j.down (h.trans inf_le_right)).trans <|
    (congrArg F (projectiveOrientedRatioWedge_transition R i j h (relativeSectionDerivation K (g) W))).trans <|
    (F.map_smul _ _).trans (congrArg (rO h ((c).u i j) • ·)
      (absoluteExteriorForm_eq_wedge K R n b i.down (h.trans inf_le_left)).symm)

/-- Sheafification of the absolute volume on a standard chart or subopen. -/
def projectiveAbsoluteExteriorVolume (i : Fin (n + 1 + 1)) {W : (P).Opens} (h : W ≤ V i) :
    Γ(L, W) :=
  relativeVolume K (g) (projectiveAbsoluteExteriorForm K R n b i h)

theorem projectiveAbsoluteExteriorVolume_restrict (i : Fin (n + 1 + 1))
    {W Z : (P).Opens} (h : W ≤ V i) (k : Z ≤ W) :
    (L).presheaf.map (homOfLE k).op (projectiveAbsoluteExteriorVolume K R n b i h) =
      projectiveAbsoluteExteriorVolume K R n b i (k.trans h) :=
  (relativeVolume_restrict K (g) k _).trans
    (congrArg (relativeVolume K (g)) (projectiveAbsoluteExteriorForm_restrict K R n b i h k))

theorem projectiveAbsoluteExteriorVolume_transition (i j : ULift.{u} (Fin (n + 1 + 1))) :
    (L).presheaf.map (homOfLE inf_le_right).op (projectiveAbsoluteExteriorVolume K R n b j.down le_rfl) =
      (c).u i j •
        (L).presheaf.map (homOfLE inf_le_left).op (projectiveAbsoluteExteriorVolume K R n b i.down le_rfl) := by
  have h := projectiveAbsoluteExteriorForm_transition K R n b i j le_rfl
  rw [rO_refl] at h
  rw [projectiveAbsoluteExteriorVolume_restrict, projectiveAbsoluteExteriorVolume_restrict]
  exact (congrArg (relativeVolume K (g)) h).trans (relativeVolume_smul K (g) _ _)

end QtSelection.Geometry.Canonical.ProjectiveSpace
