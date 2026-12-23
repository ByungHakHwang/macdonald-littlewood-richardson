import QtSelection.Geometry.MonomialTangent.WeightCount
import QtSelection.Geometry.MonomialTangent.Torus

/-!
# A monomial tangent basis indexed by the two weights of every cell
-/

noncomputable section

namespace QtSelection.Geometry.MonomialTangent

open MvPolynomial

set_option quotPrecheck false

variable (K : Type*) [Field K] (D : YoungDiagram)

local notation "A" => MvPolynomial (Fin 2) K
local notation "I" => diagramIdeal K D
local notation "H" => I →ₗ[A] A ⧸ I
local notation "J" => ↥D.cells ⊕ ↥D.cells
local notation "W" => coordinateDegrees D
local notation "Sector[" d "]" => homogeneousSector K D (Subtype.val d).1 (Subtype.val d).2

/-- The lower and upper bidegrees of a cell, viewed among the possible degrees. -/
def cellTangentDegree : J → W
  | .inl c => ⟨cellLowerWeight D c, cellLowerWeight_mem_coordinateDegrees D c.property⟩
  | .inr c => ⟨cellUpperWeight D c, cellUpperWeight_mem_coordinateDegrees D c.property⟩

private def cellWeightFilterEquiv (w : (ℕ × ℕ) → ℤ × ℤ) (d : ℤ × ℤ) :
    {c : ↥D.cells // w c = d} ≃ ↥(D.cells.filter fun c ↦ w c = d) where
  toFun c := ⟨c.val, Finset.mem_filter.mpr ⟨c.val.property, c.property⟩⟩
  invFun c := ⟨⟨c.val, (Finset.mem_filter.mp c.property).1⟩, (Finset.mem_filter.mp c.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_cellTangentDegree_fibre (d : W) :
    Fintype.card {i : J // cellTangentDegree D i = d} = Module.finrank K (Sector[d]) := by
  classical
  rw [Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum, finrank_homogeneousSector_weight_card]
  have hl : {c : ↥D.cells // cellTangentDegree D (.inl c) = d} ≃
      ↥(D.cells.filter fun c ↦ cellLowerWeight D c = d.val) :=
    (Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff).trans (cellWeightFilterEquiv D (cellLowerWeight D) d.val)
  have hu : {c : ↥D.cells // cellTangentDegree D (.inr c) = d} ≃
      ↥(D.cells.filter fun c ↦ cellUpperWeight D c = d.val) :=
    (Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff).trans (cellWeightFilterEquiv D (cellUpperWeight D) d.val)
  rw [Fintype.card_congr hl, Fintype.card_congr hu, Fintype.card_coe, Fintype.card_coe]

private def cellTangentSectorBasis (d : W) :
    Module.Basis {i : J // cellTangentDegree D i = d} K (Sector[d]) := by
  classical
  let : FiniteDimensional K H := finiteDimensional_monomialTangent K D
  let : Module.Free K ↥(Sector[d]) := Module.Free.of_divisionRing K ↥(Sector[d])
  exact (Module.finBasis K (Sector[d])).reindex
    (Fintype.equivOfCardEq ((Fintype.card_fin _).trans (card_cellTangentDegree_fibre K D d).symm))

/-- One eigenvector for each lower and upper cell weight, in a single basis of the tangent space. -/
def cellWeightTangentBasis : Module.Basis J K H :=
  ((Pi.basis (cellTangentSectorBasis K D)).map (degreeSumEquiv K D)).reindex
    (Equiv.sigmaFiberEquiv (cellTangentDegree D))

/-- Each basis vector is homogeneous of the bidegree of its indexed cell. -/
theorem cellWeightTangentBasis_mem_sector (i : J) :
    cellWeightTangentBasis K D i ∈ Sector[cellTangentDegree D i] := by
  classical
  let d := cellTangentDegree D i
  let x := cellTangentSectorBasis K D d ⟨i, rfl⟩
  rw [cellWeightTangentBasis, Module.Basis.reindex_apply, Module.Basis.map_apply, Pi.basis_apply]
  change degreeSumEquiv K D (Pi.single d x) ∈ Sector[d]
  rw [degreeSumEquiv_apply, Finset.sum_eq_single d]
  · simpa only [Pi.single_eq_same] using x.property
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- The torus eigenvalues on the cell basis are the corresponding bidegrees. -/
theorem cellWeightTangentBasis_scale (s t : Kˣ) (i : J) :
    scaleTangent K D s t (cellWeightTangentBasis K D i) =
      (↑(s ^ (cellTangentDegree D i).val.1 * t ^ (cellTangentDegree D i).val.2) : K) •
        cellWeightTangentBasis K D i :=
  scaleTangent_of_homogeneous K D s t _ _ _ (cellWeightTangentBasis_mem_sector K D i)

end QtSelection.Geometry.MonomialTangent
