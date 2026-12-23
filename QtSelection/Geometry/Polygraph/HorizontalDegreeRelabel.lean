import QtSelection.Geometry.Polygraph.FinalArrangementDegreeModule

/-!
# Relabelling the vertical coefficients and the horizontal degree
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (κ : Type*) {ι ι' : Type*} (e : ι ≃ ι')

/-- Relabel the variables of the vertical coefficient ring. -/
def verticalRelabelEquiv : VerticalRing K ι ≃+* VerticalRing K ι' :=
  (renameEquiv K e).toRingEquiv

local notation "eV" => verticalRelabelEquiv K e
local notation "eA" => originalRelabelEquiv K κ e

local instance : RingHomInvPair (eV).toRingHom (eV).symm.toRingHom := RingHomInvPair.of_ringEquiv eV
local instance : RingHomInvPair (eV).symm.toRingHom (eV).toRingHom := RingHomInvPair.of_ringEquiv (eV).symm

private theorem originalRelabelEquiv_verticalCoordinates (v : VerticalRing K ι) :
    eA (verticalCoordinates K ι κ v) = verticalCoordinates K ι' κ (eV v) := by
  change eA (originalCoordinates K ι κ (rename (fun i : ι ↦ (i, true)) v)) =
    originalCoordinates K ι' κ (rename (fun i : ι' ↦ (i, true)) (rename e v))
  rw [originalRelabelEquiv_originalCoordinates]
  change originalCoordinates K ι' κ
    (rename (e.prodCongr (Equiv.refl Bool)) (rename (fun i : ι ↦ (i, true)) v)) = _
  rw [rename_rename, rename_rename]
  rfl

private theorem originalRelabelEquiv_mem_horizontalDegree_iff (d : ℕ) (a : CoordinateRing K ι κ) :
    eA a ∈ horizontalDegreeModule K ι' κ d ↔ a ∈ horizontalDegreeModule K ι κ d := by
  rw [mem_horizontalDegreeModule, mem_horizontalDegreeModule, horizontalDegreeProjection_apply,
    horizontalDegreeProjection_apply, coordinateRingHomogeneousComponent_originalRelabelEquiv]
  exact (eA).injective.eq_iff

/-- Relabelling induces a semilinear equivalence of actual degree pieces. -/
def horizontalDegreeRelabel (d : ℕ) :
    horizontalDegreeModule K ι κ d ≃ₛₗ[(eV).toRingHom] horizontalDegreeModule K ι' κ d := by
  let f : horizontalDegreeModule K ι κ d →ₛₗ[(eV).toRingHom] horizontalDegreeModule K ι' κ d :=
    { toFun := fun a ↦ ⟨eA a.val, (originalRelabelEquiv_mem_horizontalDegree_iff K κ e d a.val).mpr a.property⟩
      map_add' := fun a b ↦ Subtype.ext ((eA).map_add a.val b.val)
      map_smul' := fun v a ↦ Subtype.ext (by
        change eA (verticalCoordinates K ι κ v * a.val) = verticalCoordinates K ι' κ (eV v) * eA a.val
        rw [map_mul, originalRelabelEquiv_verticalCoordinates]) }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    exact Subtype.ext ((eA).injective (congrArg Subtype.val h))
  · intro b
    obtain ⟨a, ha⟩ := (eA).surjective b.val
    have h : a ∈ horizontalDegreeModule K ι κ d := by
      apply (originalRelabelEquiv_mem_horizontalDegree_iff K κ e d a).mp
      rw [ha]
      exact b.property
    exact ⟨⟨a, h⟩, Subtype.ext ha⟩

@[simp]
theorem horizontalDegreeRelabel_apply (d : ℕ) (a : horizontalDegreeModule K ι κ d) :
    (horizontalDegreeRelabel K κ e d a).val = eA a.val := rfl

/-- The semilinear relabelling also transports the degree pieces of all ideals. -/
theorem map_idealDegreePart_horizontalDegreeRelabel (d : ℕ) (I : Ideal (CoordinateRing K ι κ)) :
    ((I.restrictScalars (VerticalRing K ι)).comap (horizontalDegreeModule K ι κ d).subtype).map
        (horizontalDegreeRelabel K κ e d).toLinearMap =
      ((I.map (eA).toRingHom).restrictScalars (VerticalRing K ι')).comap
        (horizontalDegreeModule K ι' κ d).subtype := by
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    change eA b.val ∈ I.map (eA).toRingHom
    exact Ideal.mem_map_of_mem _ hb
  · intro ha
    let b := (horizontalDegreeRelabel K κ e d).symm a
    have hb : horizontalDegreeRelabel K κ e d b = a :=
      (horizontalDegreeRelabel K κ e d).apply_symm_apply a
    refine ⟨b, ?_, hb⟩
    change b.val ∈ I
    apply (Ideal.apply_mem_of_equiv_iff (f := (eA).toRingEquiv)).mp
    change eA b.val ∈ I.map (eA).toRingHom
    rw [← horizontalDegreeRelabel_apply K κ e d b, hb]
    exact ha

end QtSelection.Geometry.Polygraph
