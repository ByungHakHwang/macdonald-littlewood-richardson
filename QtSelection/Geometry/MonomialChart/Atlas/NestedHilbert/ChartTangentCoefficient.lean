import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartDerivation
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedComplexBaseChange

/-!
# Coefficient maps on the derivative of the actual nested chart
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open NestedCommutator TraceBridge

universe u

private theorem adaptedSlice_heq_of_entries {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {e : Option ι → ℕ × ℕ} {P Q : AdaptedNestedPoint R e} (h : P = Q)
    (z : AdaptedDirectionSlice P) (z' : AdaptedDirectionSlice Q)
    (hx : ∀ i j, z.val.1.val.1.val i j = z'.val.1.val.1.val i j)
    (hy : ∀ i j, z.val.1.val.2.val i j = z'.val.1.val.2.val i j)
    (hv : ∀ i, z.val.2 i = z'.val.2 i) :
    HEq z z' := by
  subst Q
  apply heq_of_eq
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (funext fun i ↦ funext (hx i))
    · exact Subtype.ext (funext fun i ↦ funext (hy i))
  · exact funext hv

section Derivations

variable {S C R T : Type*} [CommRing S] [CommRing C] [CommRing R] [CommRing T]
  [Algebra S C] [Algebra S R] [Algebra S T]

/-- Apply a coefficient map to a pointed derivation. -/
def mapPointDerivation (a : C →ₐ[S] R) (v : R →ₐ[S] T) (d : PointDerivation a) :
    PointDerivation (v.comp a) := by
  let _ : Algebra C R := a.toRingHom.toAlgebra
  let _ : Algebra R T := v.toRingHom.toAlgebra
  let _ : Algebra C T := (v.comp a).toRingHom.toAlgebra
  let _ : IsScalarTower C R T := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsScalarTower S C R := IsScalarTower.of_algebraMap_eq (fun s ↦ (a.commutes s).symm)
  let _ : IsScalarTower S C T := IsScalarTower.of_algebraMap_eq (fun s ↦ ((v.comp a).commutes s).symm)
  exact ((Algebra.linearMap R T).restrictScalars C).compDer d

@[simp]
theorem mapPointDerivation_apply (a : C →ₐ[S] R) (v : R →ₐ[S] T) (d : PointDerivation a) (x : C) :
    mapPointDerivation a v d x = v (d x) := rfl

end Derivations

variable (S : Type u) [CommRing S] {n m : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m)
  (ix : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin m))
  (hs : ∀ i : ULift.{u} (Fin n), ferrersWords E (ix (some i)) = ferrersWords D i)
  (hn : 0 < n) (hm : 0 < m) {R T : Type u} [CommRing R] [CommRing T] [Algebra S R] [Algebra S T]
  (a : nestedChartRing S D E →ₐ[S] R) (v : R →ₐ[S] T) (d : PointDerivation a)

local notation "x" => chartPointDerivationLinearEquivSlice S D E ix hs hn hm a d
local notation "x'" => chartPointDerivationLinearEquivSlice S D E ix hs hn hm (AlgHom.comp v a)
  (mapPointDerivation a v d)

/-- First-matrix entries of the adapted chart tangent extend coefficientwise. -/
theorem chartPointTangent_coefficient_x (i j : Option (ULift.{u} (Fin n))) :
    (x').val.1.val.1.val i j = v ((x).val.1.val.1.val i j) := by
  rw [chartPointDerivationLinearEquivSlice_x, chartPointDerivationLinearEquivSlice_x,
    mapPointDerivation_apply]

/-- Second-matrix entries of the adapted chart tangent extend coefficientwise. -/
theorem chartPointTangent_coefficient_y (i j : Option (ULift.{u} (Fin n))) :
    (x').val.1.val.2.val i j = v ((x).val.1.val.2.val i j) := by
  rw [chartPointDerivationLinearEquivSlice_y, chartPointDerivationLinearEquivSlice_y,
    mapPointDerivation_apply]

/-- The cyclic-vector direction of the adapted chart tangent extends coefficientwise. -/
theorem chartPointTangent_coefficient_vector (i : Option (ULift.{u} (Fin n))) :
    (x').val.2 i = v ((x).val.2 i) := by
  rw [chartPointDerivationLinearEquivSlice_vector, chartPointDerivationLinearEquivSlice_vector,
    mapPointDerivation_apply]

/-- The full actual normalized chart tangent compares with the adapted
coefficient map under the canonical change of its pointed coefficient ring. -/
theorem chartPointTangent_coefficient :
    let _ : Algebra R T := v.toRingHom.toAlgebra
    HEq (x') (adaptedSliceCoefficientMap (S := T)
      (adaptedNestedChartPointEquiv S D E ix hs hn hm a) (x)) := by
  let _ : Algebra R T := v.toRingHom.toAlgebra
  exact adaptedSlice_heq_of_entries (adaptedNestedChartPointEquiv_comp S D E ix hs hn hm a v)
    _ _
    (chartPointTangent_coefficient_x S D E ix hs hn hm a v d)
    (chartPointTangent_coefficient_y S D E ix hs hn hm a v d)
    (chartPointTangent_coefficient_vector S D E ix hs hn hm a v d)

end QtSelection.Geometry.MonomialChart.Atlas
