import QtSelection.Geometry.HamiltonianFlow.CornerPairingProjection

/-!
# Orthogonal corner directions outside one line

A codimension of at least two in the upper corner tangent space gives
a lower corner direction orthogonal to the entire graded graph tangent
space and outside a prescribed subspace of dimension at most one.
-/

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialTangent Replication


private theorem exists_mem_ker_notMem_of_finrank {K V W : Type*}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : V →ₗ[K] W) (A : Submodule K V)
    (h : Module.finrank K W + Module.finrank K A < Module.finrank K V) :
    ∃ x ∈ f.ker, x ∉ A := by
  by_contra! hall
  have hRange := Submodule.finrank_le f.range
  have hKer := f.finrank_range_add_finrank_ker
  have hLe : f.ker ≤ A := hall
  have hA := Submodule.finrank_mono hLe
  omega

private theorem exists_orthogonal_avoiding_line {K T : Type*}
    [Field K] [AddCommGroup T] [Module K T] [FiniteDimensional K T]
    (L Q : Submodule K T) (B : LinearMap.BilinForm K T) (A : Submodule K L)
    (hDim : Module.finrank K Q + 1 < Module.finrank K L) (hA : Module.finrank K A ≤ 1) :
    ∃ x : L, (∀ z : Q, B x.val z.val = 0) ∧ x ∉ A := by
  let f : L →ₗ[K] Module.Dual K Q := B.compl₁₂ L.subtype Q.subtype
  have hRank : Module.finrank K (Module.Dual K Q) + Module.finrank K A < Module.finrank K L := by
    rw [Subspace.dual_finrank_eq]
    exact (Nat.add_le_add_left hA _).trans_lt hDim
  obtain ⟨x, hx, hxA⟩ := exists_mem_ker_notMem_of_finrank f A hRank
  exact ⟨x, fun z ↦ LinearMap.congr_fun (LinearMap.mem_ker.mp hx) z, hxA⟩

private theorem exists_orthogonal_avoiding_line_of_extend {K T : Type*}
    [Field K] [AddCommGroup T] [Module K T] [FiniteDimensional K T]
    (L U V : Submodule K T) (B : LinearMap.BilinForm K T) (A : Submodule K L)
    (hDim : Module.finrank K (U ⊓ V : Submodule K T) + 1 < Module.finrank K L)
    (hA : Module.finrank K A ≤ 1)
    (hExtend : ∀ x : L, (∀ y ∈ V, y ∈ U → B x.val y = 0) → ∀ y ∈ V, B x.val y = 0) :
    ∃ x : L, (∀ y ∈ V, B x.val y = 0) ∧ x ∉ A := by
  obtain ⟨x, hx, hxA⟩ := exists_orthogonal_avoiding_line L (U ⊓ V) B A hDim hA
  exact ⟨x, hExtend x (fun y hyV hyU ↦ hx ⟨y, hyU, hyV⟩), hxA⟩

variable (K : Type*) [Field K] (D : Role → YoungDiagram)

local notation "T" => DiagramTangentFamily K D
local notation "L" => tangentFamilySector K D (-1) 0
local notation "U" => tangentFamilySector K D 0 (-1)
local notation "B" => familyTraceForm K D (roleTraceSign K)

private theorem finiteDimensional_cornerFamily : FiniteDimensional K T := by
  let _ (i : Role) := finiteDimensional_monomialTangent K (D i)
  exact Module.Finite.pi

local notation "orthogonal(" form "," hWeight "," V "," hProject "," hDim "," A "," hA ")" =>
  @exists_orthogonal_avoiding_line_of_extend K T _ _ _ (finiteDimensional_cornerFamily K D)
    L U V form A hDim hA (fun x ↦ lowerCorner_orthogonal_of_upperCorner_of_weight K D
      form hWeight V hProject (Subtype.val x) (Subtype.property x))

/-- The upper corner codimension gives a lower corner direction outside
the prescribed line and orthogonal for a weight-compatible form. -/
theorem exists_lowerCorner_orthogonal_outside_line_of_weight (form : LinearMap.BilinForm K T)
    (hWeight : PairsComplementaryDegrees K D form) (V : Submodule K T)
    (hProject : ∀ d y, y ∈ V → tangentFamilyDegreeProject K D d y ∈ V)
    (hDim : Module.finrank K (U ⊓ V : Submodule K T) + 1 < Module.finrank K L)
    (A : Submodule K L) (hA : Module.finrank K A ≤ 1) :
    type_of% (orthogonal(form, hWeight, V, hProject, hDim, A, hA)) :=
  orthogonal(form, hWeight, V, hProject, hDim, A, hA)

end QtSelection.Geometry.HamiltonianFlow
