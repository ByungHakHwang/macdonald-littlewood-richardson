import QtSelection.Geometry.Polygraph.SpecialArrangementKernelLiftedBasis

/-!
# Extended ideals in a corrected special-arrangement kernel basis
-/

noncomputable section


namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*) [DecidableEq ι]

local notation "V" => VerticalRing K ι
local notation "A" => CoordinateRing K ι κ

variable {β : Type*} {small large : Finset ι} (h : small ⊆ large) (added : Finset κ)
  (smaller larger : β → ℕ) (hbound : smaller ≤ larger)

local notation "S" => SpecialArrangementRing K ι κ large added
local notation "T" => SpecialArrangementRing K ι κ small added
local notation "f" => AlgHom.toLinearMap (specialArrangementRestriction K ι κ h added)
local notation "idx" => cutoffIndexEmbedding hbound

/-- The corrected basis respects intersections with extended ideals whose
two original lifted bases are selected by the same ground subset. -/
theorem specialArrangementKernelBasisOfLiftedBases_span_extendedIdeal
    (B : Module.Basis (Σ i : β, Fin (larger i)) V S)
    (C : Module.Basis (Σ i : β, Fin (smaller i)) V T)
    (hMatch : ∀ i, f (B (idx i)) = C i)
    (I : Ideal A) (s : Set β)
    (hB : (I.map (algebraMap A S)).restrictScalars V = Submodule.span V (B '' {i | i.1 ∈ s}))
    (hC : (I.map (algebraMap A T)).restrictScalars V = Submodule.span V (C '' {i | i.1 ∈ s})) :
    let basis := specialArrangementKernelBasisOfLiftedBases K ι κ h added smaller larger hbound B C hMatch
    Submodule.span V ((fun i ↦ (basis i : S)) '' {i | i.val.1 ∈ s}) =
      (I.map (algebraMap A S)).restrictScalars V ⊓ LinearMap.ker f := by
  have hMap : (I.map (algebraMap A S)).map (specialArrangementRestriction K ι κ h added).toRingHom =
      I.map (algebraMap A T) := by
    rw [Ideal.map_map]
    rfl
  have hIncl : (Submodule.span V (B '' {j | j.1 ∈ s})).map f ≤
      Submodule.span V (C '' (idx ⁻¹' {j | j.1 ∈ s})) := by
    rintro _ ⟨x, hx, rfl⟩
    change f x ∈ Submodule.span V (C '' {j | j.1 ∈ s})
    have hxI : x ∈ I.map (algebraMap A S) := by
      change x ∈ (I.map (algebraMap A S)).restrictScalars V
      rwa [hB]
    have he : f x ∈ (I.map (algebraMap A T)).restrictScalars V := by
      change specialArrangementRestriction K ι κ h added x ∈ I.map (algebraMap A T)
      rw [← hMap]
      exact Ideal.mem_map_of_mem _ hxI
    rwa [hC] at he
  exact (splitBasisKernel_span_inf B C idx f hMatch _ hIncl).trans
    (congrArg (fun M : Submodule V S ↦ M ⊓ LinearMap.ker f) hB.symm)

end QtSelection.Geometry.Polygraph
