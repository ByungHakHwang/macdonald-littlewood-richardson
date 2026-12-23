import QtSelection.Algebra.Rees.DegreeZero
import QtSelection.Algebra.Rees.HomogeneousChart
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# The blowup projection on Rees charts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace QtSelection.Geometry.Blowup

open QtSelection.Algebra.Rees

universe u


variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The Rees Proj is a scheme over the spectrum of the original ring. -/
def reesProjection : Proj (grading I) ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (grading I) ≫ Spec.map (CommRingCat.ofHom (degreeZeroRingEquiv I).symm.toRingHom)

instance reesProjection_isSeparated : IsSeparated (reesProjection I) := by
  unfold reesProjection
  infer_instance

variable (d : R) (hd : d ∈ I)

local notation "t" => chartGenerator I d hd
local notation "U" => HomogeneousLocalization.Away (grading I) t
local notation "Q" => Localization.Away d

private theorem homogeneousChart_fromZero_eq_mk (a : grading I 0) :
    fromZeroRingHom (grading I) (Submonoid.powers t) a =
      HomogeneousLocalization.Away.mk (grading I) (chartGenerator_mem_grading I d hd)
        0 a.val a.property := by
  apply HomogeneousLocalization.val_injective
  let y : Submonoid.powers t := ⟨t ^ 0, ⟨0, rfl⟩⟩
  change Localization.mk a.val (1 : Submonoid.powers t) =
    Localization.mk a.val y
  exact congrArg (Localization.mk a.val) (Subtype.ext (pow_zero t).symm)

theorem homogeneousChartEvaluation_fromZeroRingHom (a : grading I 0) :
    homogeneousChartEvaluation I d hd (fromZeroRingHom (grading I) (Submonoid.powers t) a) =
      algebraMap R Q (degreeZeroRingEquiv I a) := by
  rw [homogeneousChart_fromZero_eq_mk I d hd, homogeneousChartEvaluation_mk]
  have h := chartEvaluation_monomial I d (a.val.property 0)
  change chartEvaluation I d (monomial I 0 (a.val.val.coeff 0) (a.val.property 0)) = _ at h
  rw [monomial_coeff_eq_of_mem_grading I a.property, pow_zero, mul_one] at h
  exact h

theorem homogeneousChartEquiv_fromBase [IsDomain R] (hne : d ≠ 0) (a : R) :
    homogeneousChartEquiv I d hd hne
      (fromZeroRingHom (grading I) (Submonoid.powers t) ((degreeZeroRingEquiv I).symm a)) =
       algebraMap R (chartAlgebra I d) a := by
  apply Subtype.ext
  rw [homogeneousChartEquiv_toLocalization, homogeneousChartEvaluation_fromZeroRingHom,
    RingEquiv.apply_symm_apply]
  rfl

/-- Include the affine chart algebra into the Rees Proj by its degree-one standard open. -/
def reesChartInclusion [IsDomain R] (hne : d ≠ 0) :
    Spec (CommRingCat.of (chartAlgebra I d)) ⟶ Proj (grading I) :=
  Spec.map (CommRingCat.ofHom (homogeneousChartEquiv I d hd hne).toRingHom) ≫
    Proj.awayι (grading I) t (chartGenerator_mem_grading I d hd) Nat.one_pos

instance reesChartInclusion_isOpenImmersion [IsDomain R] (hne : d ≠ 0) :
    IsOpenImmersion (reesChartInclusion I d hd hne) := by
  let f : CommRingCat.of U ⟶ CommRingCat.of (chartAlgebra I d) :=
    CommRingCat.ofHom (homogeneousChartEquiv I d hd hne).toRingHom
  let : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr (homogeneousChartEquiv I d hd hne).bijective
  change IsOpenImmersion (Spec.map f ≫ Proj.awayι (grading I) t
    (chartGenerator_mem_grading I d hd) Nat.one_pos)
  infer_instance

/-- The projection of a standard chart is the inclusion of the original
ring into its algebra of fractions `a/d`. -/
@[reassoc (attr := simp)]
theorem reesChartInclusion_comp_projection [IsDomain R] (hne : d ≠ 0) :
    reesChartInclusion I d hd hne ≫ reesProjection I =
      Spec.map (CommRingCat.ofHom (algebraMap R (chartAlgebra I d))) := by
  rw [reesChartInclusion, reesProjection, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f : R →+* chartAlgebra I d ↦ Spec.map (CommRingCat.ofHom f))
    (RingHom.ext fun a ↦ homogeneousChartEquiv_fromBase I d hd hne a)

end QtSelection.Geometry.Blowup
