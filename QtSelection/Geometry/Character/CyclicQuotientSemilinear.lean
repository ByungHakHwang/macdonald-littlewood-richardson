import QtSelection.Geometry.Character.PointTorQuotientAction

/-!
# Semilinear operators on a cyclic quotient
-/

noncomputable section

open CategoryTheory

namespace QtSelection.Geometry.Koszul

universe u


variable {R : Type u} [CommRing R] (I : Ideal R) (α : R ≃+* R)

local notation "Q" => ModuleCat.of R (R ⧸ I)
local notation "T" => ModuleCat.restrictScalars α.toRingHom

/-- Multiply the native semilinear quotient action by a specified weight
on the underlying quotient. -/
def quotientWeightedSemilinear (hI : I.map α.toRingHom ≤ I) (w : R) :
    Q ⟶ (T).obj Q :=
  quotientSemilinear I α hI ≫ (T).map (ModuleCat.ofHom (w • LinearMap.id))

variable (v : ModuleCat.of R (R ⧸ I) ⟶
  (ModuleCat.restrictScalars α.toRingHom).obj (ModuleCat.of R (R ⧸ I))) (w : R)

private abbrev quotientSmul (I : Ideal R) (r : R) (x : R ⧸ I) : R ⧸ I := r • x

private theorem quotient_mk_eq_smul (r : R) :
    Ideal.Quotient.mk I r = r • (1 : R ⧸ I) := by
  rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]

private theorem quotientSemilinear_smul_one (r : R) :
    (v (r • (1 : R ⧸ I)) : R ⧸ I) = quotientSmul I (α r) (v (1 : R ⧸ I)) := by
  let f := (ModuleCat.semilinearMapAddEquiv α.toRingHom Q Q).symm v
  exact f.map_smulₛₗ r (1 : R ⧸ I)

/-- A semilinear operator carrying the cyclic generator to a unit multiple
forces the ideal of relations to be preserved by the scalar automorphism. -/
theorem quotientIdeal_stable_of_semilinear_unitWeight
    (hw : IsUnit w) (hv : (v (1 : R ⧸ I) : R ⧸ I) = w • (1 : R ⧸ I)) :
    I.map α.toRingHom ≤ I := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro r hr
  have hr₁ : r • (1 : R ⧸ I) = 0 :=
    (quotient_mk_eq_smul I r).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hr)
  have hσ := quotientSemilinear_smul_one I α v r
  rw [hr₁, map_zero, hv] at hσ
  have hc : α r • (w • (1 : R ⧸ I)) = w • (α r • (1 : R ⧸ I)) := smul_comm _ _ _
  have hz : α r • (1 : R ⧸ I) = 0 := hw.smul_eq_zero.mp (hc.symm.trans hσ.symm)
  change α r ∈ I
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((quotient_mk_eq_smul I (α r)).trans hz)

/-- A semilinear operator with a prescribed cyclic generator is the
corresponding weighted quotient action. -/
theorem quotientSemilinear_eq_weighted_of_one
    (hI : I.map α.toRingHom ≤ I) (hv : (v (1 : R ⧸ I) : R ⧸ I) = w • (1 : R ⧸ I)) :
    v = quotientWeightedSemilinear I α hI w := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
  have h₁ := quotientSemilinear_smul_one I α v r
  change (v (Ideal.Quotient.mk I r) : R ⧸ I) = quotientSmul I w (Ideal.Quotient.mk I (α r))
  rw [quotient_mk_eq_smul I r, h₁, hv, quotient_mk_eq_smul I (α r)]
  exact smul_comm (α r) w (1 : R ⧸ I)

/-- A cyclic frame with a unit eigenweight intertwines its semilinear map
with the weighted automorphism of the actual quotient ideal. -/
theorem exists_quotientWeightedSemilinear_intertwining {M : ModuleCat.{u} R}
    (i : M ≅ Q) (g : M ⟶ (T).obj M) (w : R) (hw : IsUnit w)
    (hg : (g (i.inv (1 : R ⧸ I)) : M) = w • i.inv (1 : R ⧸ I)) :
    ∃ hI : I.map α.toRingHom ≤ I,
      g ≫ (T).map i.hom = i.hom ≫ quotientWeightedSemilinear I α hI w := by
  let v := i.inv ≫ g ≫ (T).map i.hom
  have hV : (v (1 : R ⧸ I) : R ⧸ I) = w • (1 : R ⧸ I) := by
    change i.hom (g (i.inv (1 : R ⧸ I))) = w • (1 : R ⧸ I)
    have hi : i.hom (i.inv (1 : R ⧸ I)) = (1 : R ⧸ I) :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom i.inv_hom_id) _
    exact (congrArg (fun z : M ↦ i.hom z) hg).trans ((i.hom.hom.map_smul w _).trans
      (congrArg (quotientSmul I w) hi))
  let hI := quotientIdeal_stable_of_semilinear_unitWeight I α v w hw hV
  have hv := quotientSemilinear_eq_weighted_of_one I α v w hI hV
  refine ⟨hI, (cancel_epi i.inv).mp ?_⟩
  change v = i.inv ≫ (i.hom ≫ quotientWeightedSemilinear I α hI w)
  rw [← Category.assoc i.inv i.hom, i.inv_hom_id, Category.id_comp]
  exact hv

end QtSelection.Geometry.Koszul
