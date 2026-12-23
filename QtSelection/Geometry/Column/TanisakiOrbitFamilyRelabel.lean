import QtSelection.Geometry.Column.TanisakiOrbitFamily

/-!
# Label permutations of the scaled orbit family

The permutation action on assignments preserves the generated
one-parameter algebra and acts on its labelled coordinates.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas

variable (K : Type u) [Field K] (μ : YoungDiagram) {H : ℕ} (z : Fin H → K)

local notation "Labels" => OrderedLabel μ.card
local notation "Orbit" => TanisakiOrbit μ H
local notation "A" => tanisakiOrbitFamily K μ z

private def tanisakiOrbitFamilyAmbientRelabel (σ : Equiv.Perm Labels) :
    (Orbit → Polynomial K) →ₐ[Polynomial K] (Orbit → Polynomial K) :=
  AlgHom.pi fun a ↦ Pi.evalAlgHom (Polynomial K) (fun _ : Orbit ↦ Polynomial K)
    (tanisakiOrbitRelabel μ σ.symm a)

private theorem tanisakiOrbitFamilyAmbientRelabel_coordinate (σ : Equiv.Perm Labels) (i : Labels) :
    tanisakiOrbitFamilyAmbientRelabel K μ σ (tanisakiOrbitScaledCoordinate K μ z i) =
      tanisakiOrbitScaledCoordinate K μ z (σ i) := by
  funext a
  change Polynomial.X * Polynomial.C (z ((tanisakiOrbitRelabel μ σ.symm a).val i)) =
    Polynomial.X * Polynomial.C (z (a.val (σ i)))
  rw [tanisakiOrbitRelabel_apply, Equiv.symm_symm]

/-- Relabelling extends to the generated family algebra over the parameter ring. -/
def tanisakiOrbitFamilyRelabel (σ : Equiv.Perm Labels) : A →ₐ[Polynomial K] A :=
  ((tanisakiOrbitFamilyAmbientRelabel K μ σ).comp (tanisakiOrbitFamilySubalgebra K μ z).val).codRestrict
    (tanisakiOrbitFamilySubalgebra K μ z) fun p ↦ by
      have h : (tanisakiOrbitFamilySubalgebra K μ z).map (tanisakiOrbitFamilyAmbientRelabel K μ σ) ≤
          tanisakiOrbitFamilySubalgebra K μ z := by
        unfold tanisakiOrbitFamilySubalgebra
        rw [AlgHom.map_adjoin]
        apply Algebra.adjoin_le
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        rw [tanisakiOrbitFamilyAmbientRelabel_coordinate]
        exact Algebra.subset_adjoin ⟨σ i, rfl⟩
      exact h ⟨p.val, p.property, rfl⟩

theorem tanisakiOrbitFamilyRelabel_apply (σ : Equiv.Perm Labels) (p : A) (a : Orbit) :
    (tanisakiOrbitFamilyRelabel K μ z σ p).val a = p.val (tanisakiOrbitRelabel μ σ.symm a) :=
  rfl

@[simp]
theorem tanisakiOrbitFamilyRelabel_coordinate (σ : Equiv.Perm Labels) (i : Labels) :
    tanisakiOrbitFamilyRelabel K μ z σ (tanisakiOrbitFamilyCoordinate K μ z i) =
      tanisakiOrbitFamilyCoordinate K μ z (σ i) :=
  Subtype.ext (tanisakiOrbitFamilyAmbientRelabel_coordinate K μ z σ i)

@[simp]
theorem tanisakiOrbitFamilyRelabel_one :
    tanisakiOrbitFamilyRelabel K μ z 1 = AlgHom.id (Polynomial K) A := by
  apply AlgHom.ext
  intro p
  apply Subtype.ext
  funext a
  rw [tanisakiOrbitFamilyRelabel_apply]
  rfl

theorem tanisakiOrbitFamilyRelabel_mul (σ τ : Equiv.Perm Labels) :
    tanisakiOrbitFamilyRelabel K μ z (σ * τ) =
      (tanisakiOrbitFamilyRelabel K μ z σ).comp (tanisakiOrbitFamilyRelabel K μ z τ) := by
  apply AlgHom.ext
  intro p
  apply Subtype.ext
  funext a
  simp only [AlgHom.comp_apply, tanisakiOrbitFamilyRelabel_apply]
  rfl

/-- The representation on the finite family algebra over the parameter ring. -/
def tanisakiOrbitFamilyLabelRepresentation : Equiv.Perm Labels →* Module.End (Polynomial K) A where
  toFun σ := (tanisakiOrbitFamilyRelabel K μ z σ).toLinearMap
  map_one' := by rw [tanisakiOrbitFamilyRelabel_one]; rfl
  map_mul' σ τ := by rw [tanisakiOrbitFamilyRelabel_mul]; rfl

end QtSelection.Geometry.Column
