import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedResidualProjectiveBase
import QtSelection.Upstream.NYLL.SchemeTheory.ProjectiveSpace.Basic

/-!
# Reindexing the variables of polynomial projective space
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

namespace QtSelection.Geometry.AffineFamily

open MonomialChart.Atlas

universe u v w

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false

variable (R : Type u) [CommRing R]

section Grading

variable {ι : Type v} {κ : Type w}

local notation "P" => MvPolynomial ι R
local notation "Q" => MvPolynomial κ R
local notation "𝒜" => homogeneousSubmodule ι R
local notation "ℬ" => homogeneousSubmodule κ R

private def polynomialGradedRename (e : ι ≃ κ) : 𝒜 →+*ᵍ ℬ where
  __ := (renameEquiv R e).toRingHom
  map_mem := fun hx ↦ (mem_homogeneousSubmodule _ _).mpr
    ((mem_homogeneousSubmodule _ _).mp hx).rename_isHomogeneous

private theorem polynomialGradedRename_irrelevant (e : ι ≃ κ) :
    HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map
      (polynomialGradedRename R e) := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro d hd x hx
  change x ∈ ℬ d at hx
  have hy := (polynomialGradedRename R e.symm).map_mem hx
  have hy₀ := HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd hy
  change x ∈ Ideal.map (polynomialGradedRename R e).toRingHom
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal
  have hz := Ideal.mem_map_of_mem (polynomialGradedRename R e).toRingHom hy₀
  change (renameEquiv R e) ((renameEquiv R e.symm) x) ∈ _ at hz
  rwa [← renameEquiv_symm R e, AlgEquiv.apply_symm_apply] at hz

private theorem polynomialGradedRename_inverse (e : ι ≃ κ) :
    (polynomialGradedRename R e.symm).comp (polynomialGradedRename R e) = GradedRingHom.id 𝒜 := by
  apply GradedRingHom.ext
  intro x
  change (renameEquiv R e.symm) ((renameEquiv R e) x) = x
  rw [← renameEquiv_symm R e, AlgEquiv.symm_apply_apply]

end Grading

variable {ι : Type u} {κ : Type}

local notation "P" => MvPolynomial ι R
local notation "Q" => MvPolynomial κ R
local notation "𝒜" => homogeneousSubmodule ι R
local notation "ℬ" => homogeneousSubmodule κ R

private theorem projective_map_eq_id {B : Type u} [CommRing B] [Algebra R B] {G : ℕ → Submodule R B}
    [GradedRing G] (r : G →+*ᵍ G) (h : HomogeneousIdeal.irrelevant G ≤
      (HomogeneousIdeal.irrelevant G).map r) (hr : r = GradedRingHom.id G) :
    Proj.map r h = 𝟙 (Proj G) := by
  subst r
  exact Proj.map_id

/-- Reindexing variables gives an isomorphism of actual projective schemes. -/
def polynomialProjectiveReindex (e : ι ≃ κ) : Proj 𝒜 ≅ Proj ℬ where
  hom := Proj.map (polynomialGradedRename R e.symm) (polynomialGradedRename_irrelevant R e.symm)
  inv := Proj.map (polynomialGradedRename R e) (polynomialGradedRename_irrelevant R e)
  hom_inv_id := by
    rw [← Proj.map_comp]
    exact projective_map_eq_id R _ _ (polynomialGradedRename_inverse R e)
  inv_hom_id := by
    rw [← Proj.map_comp]
    exact projective_map_eq_id R _ _ (polynomialGradedRename_inverse R e.symm)

@[reassoc]
theorem polynomialProjectiveReindex_hom_overBase (e : ι ≃ κ) :
    (polynomialProjectiveReindex R e).hom ≫ polynomialProjectiveToBase (K := R) (ι := κ) =
      polynomialProjectiveToBase.{u,u} (K := R) (ι := ι) := by
  let φ := polynomialGradedRename R e.symm
  let hφ := polynomialGradedRename_irrelevant R e.symm
  let W := Proj.mapAffineOpenCover φ hφ
  apply W.openCover.hom_ext
  intro s
  let h := s.2.2
  let hp := s.1.2
  change Proj.awayι 𝒜 (φ s.2.1) (φ.map_mem h) hp ≫
      (Proj.map φ hφ ≫ polynomialProjectiveToBase (K := R) (ι := κ)) =
    Proj.awayι 𝒜 (φ s.2.1) (φ.map_mem h) hp ≫ polynomialProjectiveToBase.{u,u} (K := R) (ι := ι)
  rw [Proj.awayι_comp_map_assoc φ hφ hp s.2.1 h]
  simp only [polynomialProjectiveToBase, Proj.awayι_toSpecZero_assoc]
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine congrArg (fun r : R →+* Away 𝒜 (φ s.2.1) ↦ Spec.map (CommRingCat.ofHom r)) ?_
  apply RingHom.ext
  intro a
  change (Away.map φ s.2.1) (fromZeroRingHom ℬ _ (projectiveConstantHom a)) =
    fromZeroRingHom 𝒜 _ (projectiveConstantHom.{u,u} a)
  have hC : ∀ {m : ℕ} {x : Q} (hx : x ∈ ℬ m),
      fromZeroRingHom ℬ (Submonoid.powers x) (projectiveConstantHom a) =
        Away.mk ℬ hx 0 (C a)
          (by simpa only [zero_smul, mem_homogeneousSubmodule] using isHomogeneous_C κ a) := by
    intro m x hx
    apply HomogeneousLocalization.val_injective
    rfl
  have hC' : ∀ {m : ℕ} {x : P} (hx : x ∈ 𝒜 m),
      fromZeroRingHom 𝒜 (Submonoid.powers x) (projectiveConstantHom.{u,u} a) =
        Away.mk 𝒜 hx 0 (C a)
          (by simpa only [zero_smul, mem_homogeneousSubmodule] using isHomogeneous_C ι a) := by
    intro m x hx
    apply HomogeneousLocalization.val_injective
    rfl
  refine Eq.trans ?_ (hC' (φ.map_mem h)).symm
  rw [hC h, Away.map_mk]
  apply HomogeneousLocalization.val_injective
  have ha : φ (C a) = C a := rename_C e.symm a
  simp [Away.val_mk, ha]

@[simp]
theorem polynomialProjectiveToBase_fin (d : ℕ) :
    polynomialProjectiveToBase (K := R) (ι := Fin (d + 1)) = Canonical.projectiveSpaceToSpec R d := by
  rfl

end QtSelection.Geometry.AffineFamily
