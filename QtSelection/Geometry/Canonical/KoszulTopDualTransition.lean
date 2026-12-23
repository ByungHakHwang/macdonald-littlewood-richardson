import QtSelection.Geometry.Canonical.KoszulTopDualExt
import QtSelection.Geometry.Canonical.TopExteriorCoordinate
import QtSelection.Geometry.Character.KoszulPointTorAction

/-!
# Change of equations in top Koszul Ext

The map of Koszul resolutions attached to a change of generators acts by
its determinant on the volume coordinate. Consequently the actual top
Ext classes obey the determinant transition of the dual conormal line.
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian Module RingTheory.Sequence

namespace QtSelection.Geometry.Koszul

universe u

variable {R ι : Type u} [CommRing R] [Fintype ι] [LinearOrder ι]

private theorem exteriorPower_map_top_smul_det {M : Type u} [AddCommGroup M] [Module R M]
    {q : ℕ} (b : Basis (Fin q) R M) (f : M →ₗ[R] M) (v : ⋀[R]^q M) :
    exteriorPower.map q f v = LinearMap.det f • v := by
  let c := Canonical.topExteriorCoordinate b
  let w := exteriorPower.ιMulti R q b
  have hw : c w = 1 := by
    rw [show c w = b.det b from Canonical.topExteriorCoordinate_ιMulti b b, Basis.det_self]
  have hwf : c (exteriorPower.map q f w) = LinearMap.det f := by
    change Canonical.topExteriorCoordinate b (exteriorPower.map q f (exteriorPower.ιMulti R q b)) = _
    rw [exteriorPower.map_apply_ιMulti, Canonical.topExteriorCoordinate_ιMulti,
      Basis.det_comp, Basis.det_self, mul_one]
  have hv : v = c v • w := by
    apply c.injective
    rw [map_smul, hw, smul_eq_mul, mul_one]
  apply c.injective
  calc
    c (exteriorPower.map q f v) = c (exteriorPower.map q f (c v • w)) :=
      congrArg (fun x => c (exteriorPower.map q f x)) hv
    _ = c (LinearMap.det f • v) := by rw [map_smul, map_smul, hwf, map_smul, smul_eq_mul, smul_eq_mul,
      mul_comm]

/-- The actual top Koszul term of a coordinate map is scalar multiplication by its determinant. -/
theorem gradeMap_top_smul_det (q : ℕ) (h : Fintype.card ι = q)
    (f : (ι → R) →ₗ[R] ι → R) (v : grade R ι q) :
    gradeMap R ι q f v = LinearMap.det f • v := by
  let b := (Pi.basisFun R ι).reindex ((Fintype.equivFin ι).trans (finCongr h))
  apply (gradeExteriorEquiv R ι q).injective
  rw [gradeExteriorEquiv_gradeMap, map_smul, exteriorPower_map_top_smul_det b]

variable {n : ℕ} (a b : Fin (n + 1) → R)
  (ha : IsWeaklyRegular R (List.ofFn a)) (hb : IsWeaklyRegular R (List.ofFn b))
  (g : (KoszulFin.{u} (n + 1) → R) →ₗ[R] KoszulFin.{u} (n + 1) → R)
  (hg : (coordinateCovector (finEquations b)).comp g = coordinateCovector (finEquations a))
  (hI : Ideal.span (Set.range (finEquations a)) ≤ Ideal.span (Set.range (finEquations b)))

local notation "Qa" => projectiveResolutionOfIsWeaklyRegular a ha
local notation "Qb" => projectiveResolutionOfIsWeaklyRegular b hb

set_option backward.isDefEq.respectTransparency false in
/-- The change of generators gives a map of the actual projective resolutions of the quotients. -/
def koszulResolutionCovectorHom : ProjectiveResolution.Hom (Qa) (Qb) (equationQuotientMap a b hI) where
  hom := complexMapOfCovector a b g hg
  hom_f_zero_comp_π_f_zero := by
    have h := complexMapOfCovector_augmentation a b g hg hI
    rw [projectiveResolutionOfIsWeaklyRegular_π_f_zero,
      projectiveResolutionOfIsWeaklyRegular_π_f_zero]
    simpa using h

include hg in
set_option backward.isDefEq.respectTransparency false in
/-- Pulling back a top Ext volume class under a change of Koszul equations
multiplies its coefficient by the determinant of the change matrix. -/
theorem topKoszulExtClass_naturality (r : R) :
    (Ext.mk₀ (equationQuotientMap a b hI)).comp (topKoszulExtClass b hb r) (zero_add _) =
      topKoszulExtClass a ha (LinearMap.det g * r) := by
  let φ := koszulResolutionCovectorHom a b ha hb g hg hI
  change (Ext.mk₀ (equationQuotientMap a b hI)).comp
    ((Qb).extMk (topKoszulCocycle b hb r) (n + 2) rfl (topKoszulCocycle_closed b hb r)) (zero_add _) =
      (Qa).extMk (topKoszulCocycle a ha (LinearMap.det g * r)) (n + 2) rfl
        (topKoszulCocycle_closed a ha (LinearMap.det g * r))
  rw [ProjectiveResolution.mk₀_comp_extMk _ _ _ _ φ]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  have hg' := gradeMap_top_smul_det (n + 1)
    (show Fintype.card (KoszulFin.{u} (n + 1)) = n + 1 by simp) g v
  have hmap : (φ.hom.f (n + 1)).hom v = LinearMap.det g • v := hg'
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, hmap]
  have hsmul := (topKoszulCocycle b hb r).hom.map_smul (LinearMap.det g) v
  rw [hsmul]
  exact mul_smul _ _ _ |>.symm

end QtSelection.Geometry.Koszul
