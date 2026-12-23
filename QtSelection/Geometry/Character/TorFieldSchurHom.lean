import QtSelection.Geometry.Character.TorZeroHomVanishing
import QtSelection.Geometry.Character.ScalarSchurHom
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Field-valued Schur Hom tests for a relative Tor comparison
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace QtSelection.Geometry.Character

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "res" => ModuleCat.restrictScalars (algebraMap R K)
local notation "W" => ModuleCat.of R K
set_option hygiene true

variable {R K G U : Type u} [CommRing R] [IsLocalRing R] [Field K]
  [Algebra K R] [Algebra R K] [IsScalarTower K R K]
  [Group G] [Fintype G] [Invertible (Fintype.card G : R)]
  [AddCommGroup U] [Module K U] [Module.Finite K U]

/-- Restrict the scalar ring of a representation, with the same underlying linear action. -/
def restrictFieldRepresentation {V : ModuleCat.{u} K} (ρ : Representation K G V) :
    Representation R G ((res).obj V) :=
  (ModuleCat.endRingEquiv _).toMonoidHom.comp
    (((res).mapEnd _).comp ((ModuleCat.endRingEquiv _).symm.toMonoidHom.comp ρ))

omit [IsLocalRing R] [Fintype G] [Invertible (Fintype.card G : R)] [Module.Finite K U] in
private theorem fieldHom_invariants_iff (α : Representation K G U) {V : ModuleCat.{u} K}
    (ρ : Representation K G V) :
    (Representation.linHom (tensorRepresentation U R α) (restrictFieldRepresentation ρ)).invariants = ⊥ ↔
      (Representation.linHom α ρ).invariants = ⊥ := by
  let _ : Module R V := ((res).obj V).isModule
  let _ : IsScalarTower K R V := by
    apply IsScalarTower.of_algebraMap_smul
    intro k v
    change (algebraMap R K (algebraMap K R k)) • v = k • v
    rw [← IsScalarTower.algebraMap_apply K R K]
    rfl
  exact linHomExtended_invariants_eq_bot_iff (K := K) (R := R) (U := U) (V := V) α ρ
    (restrictFieldRepresentation (R := R) ρ) (fun _ _ ↦ rfl)

/-- A field-valued equivariant comparison identifies the absence of a Schur
Hom on degree-zero Tor with the corresponding absence on every Tor group. -/
theorem fieldLinHom_invariants_eq_bot_of_torZero {M : ModuleCat.{u} R} [Module.Finite R M]
    (e : (R ⧸ IsLocalRing.maximalIdeal R) ≃ₗ[R] K)
    (α : Representation K G U) (ρ : Representation R G M)
    {VZ VP : ModuleCat.{u} K} (τ₀ : Representation K G VZ) (τ : Representation K G VP) (p : ℕ)
    (j₀ : ((Tor (ModuleCat.{u} R) 0).obj W).obj M ≅ (res).obj VZ)
    (j : ((Tor (ModuleCat.{u} R) p).obj W).obj M ≅ (res).obj VP)
    (h₀ : ∀ g x, j₀.hom (torRepresentation W 0 ρ g x) = (restrictFieldRepresentation τ₀) g (j₀.hom x))
    (h : ∀ g x, j.hom (torRepresentation W p ρ g x) = (restrictFieldRepresentation τ) g (j.hom x))
    (hz : (Representation.linHom α τ₀).invariants = ⊥) :
    (Representation.linHom α τ).invariants = ⊥ := by
  let S := R ⊗[K] U
  let β := tensorRepresentation U R α
  let _ : Module.Free K U := Module.Free.of_divisionRing K U
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex K U)
  let b := (Module.Free.chooseBasis K U).baseChange R
  let _ : Module.Free R S := Module.Free.of_basis b
  let _ : Module.Finite R S := Module.Finite.of_basis b
  let b' := Module.Free.chooseBasis R S
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex R S)
  let _ : Module.Finite R (S →ₗ[R] M) :=
    Module.Finite.of_surjective (b'.constr R).toLinearMap (b'.constr R).surjective
  have hBase : (Representation.linHom β (restrictFieldRepresentation τ₀)).invariants = ⊥ :=
    (fieldHom_invariants_iff (R := R) α τ₀).mpr hz
  have hTorZero : (Representation.linHom β (torRepresentation W 0 ρ)).invariants = ⊥ :=
    (linHom_invariants_eq_bot_iff_of_equiv β (torRepresentation W 0 ρ)
      (restrictFieldRepresentation τ₀) j₀.toLinearEquiv h₀).mpr hBase
  have hTor : (Representation.linHom β (torRepresentation W p ρ)).invariants = ⊥ :=
    torRepresentation_linHom_invariants_eq_bot_of_torZero e β ρ hTorZero p
  apply (fieldHom_invariants_iff (R := R) α τ).mp
  exact (linHom_invariants_eq_bot_iff_of_equiv β (torRepresentation W p ρ)
    (restrictFieldRepresentation τ) j.toLinearEquiv h).mp hTor

/-- Morphism-level version of the field-valued Tor vanishing test. -/
theorem fieldLinHom_invariants_eq_bot_of_torZero_of_comp {M : ModuleCat.{u} R} [Module.Finite R M]
    (e : (R ⧸ IsLocalRing.maximalIdeal R) ≃ₗ[R] K)
    (α : Representation K G U) (ρ : Representation R G M)
    {VZ VP : ModuleCat.{u} K} (τ₀ : Representation K G VZ) (τ : Representation K G VP) (p : ℕ)
    (j₀ : ((Tor (ModuleCat.{u} R) 0).obj W).obj M ≅ (res).obj VZ)
    (j : ((Tor (ModuleCat.{u} R) p).obj W).obj M ≅ (res).obj VP)
    (h₀ : ∀ g, ((Tor (ModuleCat.{u} R) 0).obj W).map (ModuleCat.ofHom (ρ g)) ≫ j₀.hom =
      j₀.hom ≫ (res).map (ModuleCat.ofHom (τ₀ g)))
    (h : ∀ g, ((Tor (ModuleCat.{u} R) p).obj W).map (ModuleCat.ofHom (ρ g)) ≫ j.hom =
      j.hom ≫ (res).map (ModuleCat.ofHom (τ g)))
    (hz : (Representation.linHom α τ₀).invariants = ⊥) :
    (Representation.linHom α τ).invariants = ⊥ :=
  fieldLinHom_invariants_eq_bot_of_torZero e α ρ τ₀ τ p j₀ j
    (fun g x ↦ congrArg (fun f ↦ f x) (h₀ g)) (fun g x ↦ congrArg (fun f ↦ f x) (h g)) hz

end QtSelection.Geometry.Character
