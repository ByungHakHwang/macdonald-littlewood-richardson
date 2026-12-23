import QtSelection.Geometry.Character.KoszulExteriorDifferential

/-!
# The exterior action in degree zero
-/

noncomputable section

namespace QtSelection.Geometry.Koszul

universe u

variable {R ι : Type u} [CommRing R] [Fintype ι] [LinearOrder ι]

/-- Every endomorphism of the coordinate module acts trivially on exterior degree zero. -/
theorem gradeMap_zero (f : (ι → R) →ₗ[R] ι → R) : gradeMap R ι 0 f = LinearMap.id := by
  apply (gradeBasis R ι 0).ext
  intro s
  apply (gradeExteriorEquiv R ι 0).injective
  rw [LinearMap.id_apply, gradeExteriorEquiv_gradeMap, gradeExteriorEquiv_basis]
  let b := Pi.basisFun R ι
  have hb : exteriorGradeBasis R ι 0 = b.exteriorPower 0 :=
    Module.Basis.reindex_refl (b.exteriorPower 0)
  rw [hb]
  have he (t : Set.powersetCard ι 0) :
      exteriorPower.map 0 f (b.exteriorPower 0 t) = b.exteriorPower 0 t := by
    rw [exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family,
      exteriorPower.ιMulti_family, exteriorPower.ιMulti_family]
    congr 1
    exact Subsingleton.elim _ _
  exact he s

end QtSelection.Geometry.Koszul
