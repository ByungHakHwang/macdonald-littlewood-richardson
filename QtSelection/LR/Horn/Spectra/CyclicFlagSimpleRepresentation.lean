import QtSelection.LR.Horn.Spectra.AdjointCyclicSimple
import QtSelection.LR.Horn.Spectra.PluckerFlagMinimumEigenspace

/-!
# Simplicity of the cyclic flag representation

The identity frame generates the actual flag representation. Its
one-dimensional diagonal eigenspace forces every invariant
orthogonal projection to be zero or the identity.
-/

noncomputable section

open scoped Matrix InnerProductSpace MonoidAlgebra

namespace QtSelection.LR.Horn

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {r : ι → ℕ}

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The identity-frame vector in the cyclic representation. -/
def standardCyclicFlagVector (h : ∀ s, r s ≤ n) (N : ι → ℕ) : (cyclicPluckerFlagSpan h N).toSubmodule :=
  ⟨cyclicPluckerFlagVector h N 1, Submodule.subset_span ⟨1,rfl⟩⟩

theorem standardCyclicFlagVector_ne_zero (h : ∀ s, r s ≤ n) (N : ι → ℕ) : standardCyclicFlagVector h N ≠ 0 := by
  intro hZero
  exact cyclicPluckerFlagVector_identity_ne_zero h N (congrArg Subtype.val hZero)

/-- The orbit of the identity frame spans the cyclic module. -/
theorem span_standardCyclicFlagVector (h : ∀ s, r s ≤ n) (N : ι → ℕ) :
    Submodule.span ℂ (Set.range fun G ↦ (cyclicPluckerFlagSpan h N).toRepresentation G (standardCyclicFlagVector h N)) = ⊤ := by
  let U := cyclicPluckerFlagSpan h N
  apply Submodule.map_injective_of_injective U.toSubmodule.subtype_injective
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
  change Submodule.span ℂ (Set.range _) = Submodule.span ℂ (Set.range (cyclicPluckerFlagVector h N))
  congr 2
  funext G
  change pluckerTensorRepresentation r N G (cyclicPluckerFlagVector h N 1) = cyclicPluckerFlagVector h N G
  rw [pluckerTensorRepresentation_cyclicPluckerFlagVector, Matrix.mul_one]

/-- The cyclic flag module is simple as a module over the ambient
matrix monoid algebra. -/
theorem isSimpleModule_cyclicPluckerFlagSpan (h : ∀ s, r s ≤ n) (N : ι → ℕ) :
    IsSimpleModule ℂ[Mat n] (cyclicPluckerFlagSpan h N).toRepresentation.asModule := by
  let U := cyclicPluckerFlagSpan h N
  let V := U.toSubmodule
  let ρ := U.toRepresentation
  let v := standardCyclicFlagVector h N
  have hv : v ≠ 0 := standardCyclicFlagVector_ne_zero h N
  let z := (2:ℂ)^(flagTensorRowCost (pluckerHeadCoordinate h N))
  have hAdj (G : Mat n) (x y : V) : ⟪x,ρ G y⟫_ℂ = ⟪ρ Gᴴ x,y⟫_ℂ :=
    pluckerTensorRepresentation_adjoint r N G x.val y.val
  have hEig : ρ (flagRowSeparationDiagonal n) v = z • v :=
    Subtype.ext (cyclicPluckerFlagVector_identity_separation_eigen h N)
  have hLine (x : V) (hx : ρ (flagRowSeparationDiagonal n) x = z • x) : ∃ a : ℂ, x = a • v := by
    obtain ⟨a,ha⟩ := exists_smul_cyclicPluckerFlagVector_identity_of_minimum_eigen h N x.val (congrArg Subtype.val hx)
    exact ⟨a,Subtype.ext ha⟩
  have hNe : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro he
    have hTop : v ∈ (⊤ : Subrepresentation ρ) := Submodule.mem_top
    have hBot : v ∈ (⊥ : Subrepresentation ρ) := he.symm ▸ hTop
    exact hv ((Submodule.mem_bot ℂ).mp hBot)
  let _ : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥,⊤,hNe⟩⟩
  have hSimple : IsSimpleOrder (Subrepresentation ρ) := by
    constructor
    intro K
    exact subrepresentation_eq_bot_or_top_of_cyclic_eigenline (E := V) ρ (fun G : Mat n ↦ Gᴴ) hAdj v hv
      (span_standardCyclicFlagVector h N) (flagRowSeparationDiagonal n) z hEig hLine K
  exact (isSimpleModule_iff _ _).mpr
    (Subrepresentation.subrepresentationSubmoduleOrderIso.isSimpleOrder_iff.mp hSimple)

end QtSelection.LR.Horn
