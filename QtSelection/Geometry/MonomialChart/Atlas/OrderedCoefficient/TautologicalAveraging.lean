import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalInvariantBridge
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.Flat.Basic

/-!
# Averaging onto a fixed subalgebra

When the order of a finite group is a unit in the coefficient ring, the
fixed subalgebra is a direct summand of the coefficient module. In
particular it inherits finiteness and flatness from the original algebra.
-/

namespace QtSelection.Geometry.MonomialChart.Atlas

variable {R C G : Type*} [CommRing R] [CommRing C] [Algebra R C] [Group G] [Fintype G]

/-- The normalized group average, with codomain restricted to the fixed subalgebra. -/
noncomputable def averagingRetraction (act : G →* (C →ₐ[R] C))
    (hcard : IsUnit (Fintype.card G : R)) : C →ₗ[R] fixedSubalgebra act := by
  letI := hcard.invertible
  let ρ : Representation R G C := AlgHom.toEnd.comp act
  refine LinearMap.codRestrict (fixedSubalgebra act).toSubmodule ρ.averageMap ?_
  intro x
  exact (mem_fixedSubalgebra act).mpr ((ρ.mem_invariants _).mp (ρ.averageMap_invariant x))

/-- The averaged value is the orbit sum divided by the group order. -/
theorem coe_averagingRetraction_apply (act : G →* (C →ₐ[R] C))
    (hcard : IsUnit (Fintype.card G : R)) (x : C) :
    (averagingRetraction act hcard x : C) = (↑(hcard.unit⁻¹) : R) • ∑ g : G, act g x := by
  let hInv : Invertible (Fintype.card G : R) := hcard.invertible
  let ρ : Representation R G C := AlgHom.toEnd.comp act
  change ρ.averageMap x = _
  have hinv : ⅟(Fintype.card G : R) = (↑(hcard.unit⁻¹) : R) := by
    apply invOf_eq_right_inv
    calc
      _ = (↑hcard.unit : R) * (↑(hcard.unit⁻¹) : R) :=
        congrArg (fun z : R ↦ z * (↑(hcard.unit⁻¹) : R)) hcard.unit_spec.symm
      _ = 1 := hcard.unit.mul_inv
  simp only [Representation.averageMap, GroupAlgebra.average, map_smul, map_sum,
    Representation.asAlgebraHom_of, LinearMap.smul_apply, LinearMap.sum_apply, hinv]
  rfl

/-- Averaging a fixed element returns the original element. -/
theorem averagingRetraction_leftInverse (act : G →* (C →ₐ[R] C))
    (hcard : IsUnit (Fintype.card G : R)) :
    Function.LeftInverse (averagingRetraction act hcard) (fixedSubalgebra act).val := by
  intro x
  apply Subtype.ext
  let hInv : Invertible (Fintype.card G : R) := hcard.invertible
  let ρ : Representation R G C := AlgHom.toEnd.comp act
  change ρ.averageMap (x : C) = (x : C)
  exact ρ.averageMap_id _ ((ρ.mem_invariants _).mpr ((mem_fixedSubalgebra act).mp x.property))

end QtSelection.Geometry.MonomialChart.Atlas
