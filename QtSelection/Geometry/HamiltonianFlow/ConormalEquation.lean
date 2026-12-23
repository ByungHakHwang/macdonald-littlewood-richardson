import QtSelection.Geometry.MonomialTangent.TraceBridge.TensorPointDerivation

/-!
# Equations realizing conormal covectors at arbitrary affine points
-/

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

open TraceBridge

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- The differential of a function at an algebra-valued rational point,
viewed as a functional on point derivations. -/
def equationDifferential (e : A →ₐ[K] K) : A →ₗ[K] Module.Dual K (PointDerivation e) := by
  let : Algebra A K := e.toAlgebra
  refine
    { toFun := fun a ↦
        { toFun := fun D ↦ D a
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_add' := ?_
      map_smul' := ?_ }
  · intro a b
    ext D
    exact map_add D a b
  · intro c a
    ext D
    exact D.map_smul c a

@[simp]
theorem equationDifferential_apply (e : A →ₐ[K] K) (a : A) (D : PointDerivation e) :
    equationDifferential e a D = D a := rfl

/-- Every covector annihilating the tangent of a closed affine subscheme is
realized by one of its equations. No smoothness of the closed subscheme is needed. -/
theorem exists_equationDifferential_eq_of_conormal (e : A →ₐ[K] K)
    [FiniteDimensional K (PointDerivation e)] (I : Ideal A) (ξ : Module.Dual K (PointDerivation e))
    (hξ : ∀ v : PointDerivation e, (∀ a ∈ I, v a = 0) → ξ v = 0) :
    ∃ f ∈ I, equationDifferential e f = ξ := by
  let d := (equationDifferential e).comp (I.restrictScalars K).subtype
  have hx : ξ ∈ (LinearMap.range d).dualCoannihilator.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    apply hξ
    intro a ha
    apply (Submodule.mem_dualCoannihilator v).mp hv (equationDifferential e a)
    exact ⟨⟨a, ha⟩, rfl⟩
  rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at hx
  obtain ⟨⟨f, hF⟩, hf⟩ := hx
  exact ⟨f, hF, hf⟩

end QtSelection.Geometry.HamiltonianFlow
