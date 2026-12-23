import Mathlib.AlgebraicGeometry.AffineScheme
import QtSelection.Geometry.Cohomology.PrincipalPairCech

/-!
# Extension of sections across a regular pair on an affine scheme

The degree-zero affine Čech calculation identifies actual structure
sheaf sections on the union of two principal opens.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalization Opposite

namespace QtSelection.Geometry.Cohomology

universe u

variable (X : Scheme.{u}) {V₀ : X.Opens}

set_option quotPrecheck false
local notation "R" => Γ(X, V₀)
local notation "D(" x ")" => X.basicOpen x

private def restrictRing {U V : X.Opens} (h : U ≤ V) : Γ(X, V) →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE h).op).hom

private theorem restrictRing_comp {U V W : X.Opens} (h : U ≤ V) (k : V ≤ W)
    (r : Γ(X, W)) : restrictRing X h (restrictRing X k r) = restrictRing X (h.trans k) r := by
  change X.presheaf.map (homOfLE h).op (X.presheaf.map (homOfLE k).op r) = _
  rw [← Functor.map_comp_apply]
  rfl

private def basicOpenAwayIso (hV₀ : IsAffineOpen V₀) (r : R) :
    Localization.Away r ≃ₐ[R] Γ(X, D(r)) :=
  letI := hV₀.isLocalization_basicOpen r
  Localization.algEquiv (Submonoid.powers r) _

private theorem restrictRing_basicOpenAwayIso (hV₀ : IsAffineOpen V₀) {r s : R} (h : D(s) ≤ D(r))
    (g : Localization.Away r →+* Localization.Away s)
    (hg : ∀ z : R, g (algebraMap R (Localization.Away r) z) =
      algebraMap R (Localization.Away s) z) (z : Localization.Away r) :
    restrictRing X h (basicOpenAwayIso X hV₀ r z) = basicOpenAwayIso X hV₀ s (g z) := by
  have H : (restrictRing X h).comp (basicOpenAwayIso X hV₀ r).toRingHom =
      (basicOpenAwayIso X hV₀ s).toRingHom.comp g := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r)
    ext a
    change restrictRing X h (basicOpenAwayIso X hV₀ r (algebraMap R (Localization.Away r) a)) =
      basicOpenAwayIso X hV₀ s (g (algebraMap R (Localization.Away r) a))
    rw [(basicOpenAwayIso X hV₀ r).commutes, hg, (basicOpenAwayIso X hV₀ s).commutes]
    exact restrictRing_comp X h (X.basicOpen_le r) a
  exact DFunLike.congr_fun H z

/-- Restriction to a union of principal opens is bijective when two of
its equations are a regular pair in the affine ring. -/
theorem bijective_restrict_sections_of_affine_principal_cover_regular_pair
    (hV₀ : IsAffineOpen V₀) {ι : Type*}
    (q : ι → R) (i₀ i₁ : ι) (h₀ : IsRegular (q i₀))
    (h₁ : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {q i₀}) (q i₁)))
      (U : X.Opens) (hU : (⨆ i, D(q i)) = U) (hUV : U ≤ V₀) :
    Function.Bijective (X.presheaf.map (homOfLE hUV).op) := by
  change Function.Bijective (restrictRing X hUV)
  let h (i : ι) : D(q i) ≤ U := hU ▸ le_iSup (fun i ↦ D(q i)) i
  constructor
  · intro r s hrs
    have he : restrictRing X (X.basicOpen_le (q i₀)) r = restrictRing X (X.basicOpen_le (q i₀)) s := by
      simpa only [restrictRing_comp] using congrArg (restrictRing X (h i₀)) hrs
    let := hV₀.isLocalization_basicOpen (q i₀)
    apply (IsLocalization.injective_iff_isRegular (S := Γ(X, D(q i₀)))
      (Submonoid.powers (q i₀))).mpr ?_ he
    rintro ⟨_, n, rfl⟩
    exact h₀.pow n
  · intro s
    let a (i : ι) := (basicOpenAwayIso X hV₀ (q i)).symm (restrictRing X (h i) s)
    have ha (i : ι) : basicOpenAwayIso X hV₀ (q i) (a i) = restrictRing X (h i) s :=
      (basicOpenAwayIso X hV₀ (q i)).apply_symm_apply _
    have hCompat (i j : ι) :
        Away.awayToAwayRight (P := Localization.Away (q i * q j)) (q i) (q j) (a i) =
        Away.awayToAwayLeft (P := Localization.Away (q i * q j)) (q j) (q i) (a j) := by
      let h₃ : D(q i * q j) ≤ D(q i) := (Scheme.basicOpen_mul X (q i) (q j)).le.trans inf_le_left
      let h₄ : D(q i * q j) ≤ D(q j) := (Scheme.basicOpen_mul X (q i) (q j)).le.trans inf_le_right
      apply (basicOpenAwayIso X hV₀ (q i * q j)).injective
      rw [← restrictRing_basicOpenAwayIso X hV₀ h₃ _ (Away.awayToAwayRight_eq (q i) (q j)) (a i),
        ← restrictRing_basicOpenAwayIso X hV₀ h₄ _ (Away.awayToAwayLeft_eq (q j) (q i)) (a j), ha, ha,
        restrictRing_comp, restrictRing_comp]
    obtain ⟨r, hr, _⟩ := existsUnique_principalCech_glue_of_regular_pair q i₀ i₁ h₀ h₁ a hCompat
    have hOn (i : ι) : restrictRing X (h i) (restrictRing X hUV r) = restrictRing X (h i) s := by
      calc
        _ = restrictRing X (X.basicOpen_le (q i)) r := restrictRing_comp X (h i) hUV r
        _ = basicOpenAwayIso X hV₀ (q i) (algebraMap R (Localization.Away (q i)) r) :=
          ((basicOpenAwayIso X hV₀ (q i)).commutes r).symm
        _ = restrictRing X (h i) s := by rw [hr i, ha]
    refine ⟨r, X.toLocallyRingedSpace.IsSheaf.section_ext (U := op U) ?_⟩
    intro p hp
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hU.symm ▸ hp)
    exact ⟨D(q i), h i, hi, hOn i⟩

end QtSelection.Geometry.Cohomology
