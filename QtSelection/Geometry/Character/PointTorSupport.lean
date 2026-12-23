import QtSelection.Geometry.Character.PointTorFlatBaseChange
import QtSelection.Geometry.Character.PointTorWeightedAction

/-!
# Derived point fibres outside the support of a cyclic module
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Character

open Koszul

universe u

variable (R K : Type u) [CommRing R] [Field K] (x : R →+* K)

/-- An annihilating scalar nonzero at the point forces all native point
Tor modules to vanish. -/
theorem isZero_pointTor_of_annihilator (M : ModuleCat.{u} R) (r : R) (hr : x r ≠ 0)
    (hM : r • 𝟙 M = 0) (d : ℕ) :
    let : Algebra R K := x.toAlgebra
    IsZero (((Tor (ModuleCat.{u} R) d).obj (ModuleCat.of R K)).obj M) := by
  let : Algebra R K := x.toAlgebra
  let F := (Tor (ModuleCat.{u} R) d).obj (ModuleCat.of R K)
  let V := F.obj M
  let e := (torPointRestrictIso x d).app M
  let : F.Additive := leftDerived_additive (CategoryTheory.MonoidalCategory.tensorLeft (ModuleCat.of R K)) d
  have hv : r • 𝟙 V = 0 := by
    rw [← Koszul.pointTor_map_smul_id K M r d, hM, Functor.map_zero]
  let : Subsingleton V := ⟨fun a b ↦ by
    have hz (v : V) : r • v = 0 := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hv) v
    have hx (v : V) : (x r) • (show (pointTorOver x d).obj M from e.hom v) = 0 := by
      change r • e.hom v = 0
      rw [← map_smul, hz, map_zero]
    apply e.toLinearEquiv.injective
    exact (smul_eq_zero.mp (hx a)).resolve_left hr |>.trans
      ((smul_eq_zero.mp (hx b)).resolve_left hr).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- A point outside the closed support of an ideal quotient has zero
derived fibre in every degree. -/
theorem isZero_pointTor_quotient_of_not_le_ker (I : Ideal R) (h : ¬ I ≤ RingHom.ker x) (d : ℕ) :
    let : Algebra R K := x.toAlgebra
    IsZero (((Tor (ModuleCat.{u} R) d).obj (ModuleCat.of R K)).obj (ModuleCat.of R (R ⧸ I))) := by
  obtain ⟨r, hr, hx⟩ := IsConcreteLE.not_le_iff_exists.mp h
  refine isZero_pointTor_of_annihilator R K x (ModuleCat.of R (R ⧸ I)) r hx ?_ d
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change Ideal.Quotient.mk I r * z = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]

end QtSelection.Geometry.Character
