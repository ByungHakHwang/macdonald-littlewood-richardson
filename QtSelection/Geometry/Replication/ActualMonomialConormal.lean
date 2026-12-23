import QtSelection.Geometry.Replication.ActualMonomialLagrangian
import QtSelection.Geometry.Replication.GraphTangentTorus
import QtSelection.Geometry.Replication.MonomialConormalSectors

/-!
# Hook multiplicities of the conormal at a smooth monomial graph point

The actual scheme tangent is self-orthogonal for the signed trace pairing.
The torus projectors restrict it to its homogeneous components, so the duals
of the two hook-sector quotients have complementary multiplicities.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Replication

open MonomialChart.Atlas MonomialTangent YoungDiagram

universe u

variable (K : Type u) [Field K] [IsAlgClosed K] [Infinite K]
variable {n m : ℕ} (D : Role → YoungDiagram)
variable (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m)

local notation "hsum" => Nat.add_pos_left hn m
local notation "G" => globalUnionGraphMap K hn hm hsum
local notation "Γ" => globalUnionGraphClosure K hn hm hsum
local notation "π" => globalUnionGraphClosureToBase K hn hm hsum

/-- The hook-pair conormal dimensions of the genuine tangent at a smooth
monomial point, in the coordinates of the three embedded diagram ideals. -/
theorem exists_actualConormalHookSector_finranks
    (z : Spec (CommRingCat.of K) ⟶ Γ)
    (hzFactor : z ≫ (G).imageι = globalGraphMonomialPoint K D hn hm h)
    (hzSmooth : z (default : PrimeSpectrum K) ∈ (π).smoothLocus) :
    ∃ V : Submodule K (DiagramTangentFamily K D),
      (∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm h φ) ∧
        ∀ a l : ℕ,
          Module.finrank K (Module.Dual K
            (tangentFamilySector K D (lowerWeight a l).1 (lowerWeight a l).2 ⧸
              tangentFamilySectorRestriction K D V (lowerWeight a l))) =
            hookMultiplicity (D .left) a l + hookMultiplicity (D .right) a l +
              hookMultiplicity (D .output) a l - lowerHookSectorRank K D V a l ∧
          Module.finrank K (Module.Dual K
            (tangentFamilySector K D (upperWeight a l).1 (upperWeight a l).2 ⧸
              tangentFamilySectorRestriction K D V (upperWeight a l))) =
            lowerHookSectorRank K D V a l := by
  obtain ⟨V, hV, _, hLag⟩ :=
    exists_lagrangian_globalGraphTangentSubmodule_of_smooth K D hn hm h z hzFactor hzSmooth
  have hProject (d : ℤ × ℤ) (φ : DiagramTangentFamily K D) (hφ : φ ∈ V) :
      tangentFamilyDegreeProject K D d φ ∈ V :=
    tangentFamilyDegreeProject_mem_of_scaleTangentFamily_stable K D V
      (fun a b ψ hψ => (hV _).mpr
        (GlobalGraphTangentLifts.torus K hn hm D h a b ((hV ψ).mp hψ))) d hφ
  exact ⟨V, hV, fun a l ↦ conormalHookSector_finranks K D a l V hLag hProject⟩

end QtSelection.Geometry.Replication
