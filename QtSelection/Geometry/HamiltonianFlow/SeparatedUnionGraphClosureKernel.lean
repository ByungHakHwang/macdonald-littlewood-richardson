import QtSelection.Geometry.HamiltonianFlow.SeparatedUnionGraphPullback

/-!
# The union-graph closure on separated support blocks

The preimage of the total schematic closure on the separation open
is the restriction of the product of the two block closures.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open QtSelection.Geometry.HamiltonianFlow

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

instance {S : Type u} [CommRing S] [IsNoetherianRing S] (n m : ℕ) :
    QuasiCompact (hilbertUnionGraphMap S n m) := by
  let : IsNoetherian (hilbertInputPair S n m) :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (hilbertInputPairToBase S n m)
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (hilbertInputPairToBase S n m) }
  let : NoetherianSpace (hilbertDisjointPairOpen S n m : Scheme) :=
    noetherianSpace_iff_isCompact.mpr (fun _ ↦
      (hilbertDisjointPairOpen S n m).ι.isOpenEmbedding.isEmbedding.isCompact_iff.mpr
        (NoetherianSpace.isCompact _))
  infer_instance

variable (K : Type u) [Field K] (n m n' m' : ℕ)

local notation "L" => unionGraphLengths n m
local notation "R" => unionGraphLengths n' m'
local notation "V" => separatedHilbertToTwoTriples K L R
local notation "M" => separatedUnionGraphAmbient K n m n' m'
local notation "G" => hilbertUnionGraphMap K (n + n') (m + m')
local notation "D" => hilbertUnionGraphProductMap K n m n' m'

/-- The closed inclusion of the product of the two union-graph closures. -/
abbrev hilbertUnionGraphClosureProductι :=
  schematicImageProductι (hilbertTripleToBase K n m (n + m))
    (hilbertTripleToBase K n' m' (n' + m'))
    (hilbertUnionGraphMap K n m) (hilbertUnionGraphMap K n' m')

private theorem productKer_eq :
    (D).ker = (hilbertUnionGraphClosureProductι K n m n' m').ker := by
  have h := schematicImageProductIso_hom_comp (hilbertTripleToBase K n m (n + m))
    (hilbertTripleToBase K n' m' (n' + m'))
    (hilbertUnionGraphMap K n m) (hilbertUnionGraphMap K n' m')
  have h' := congrArg Scheme.Hom.ker h
  rw [Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι] at h'
  exact h'.symm

/-- The two closed pullbacks on the separation open have the same ideal sheaf. -/
theorem separatedUnionGraphClosureKer_eq :
    (pullback.fst M (G).imageι).ker =
      (pullback.fst V (hilbertUnionGraphClosureProductι K n m n' m')).ker := by
  let : Etale M := etale_separatedUnionGraphAmbient K n m n' m'
  let : QuasiCompact D :=
    pullbackMap_mem_of_stable @QuasiCompact _ _ _ _ _ _ rfl rfl inferInstance inferInstance
  have hTot := ker_eq_comap_of_flat_of_isPullback (separatedDisjointGraphs_isPullback K n m n' m')
  have hProd := ker_pullback_fst_eq_comap_of_flat D V
  have h₁ := ker_pullback_fst_eq_comap_of_flat (G).imageι M
  have h₂ := ker_pullback_fst_eq_comap_of_flat
    (hilbertUnionGraphClosureProductι K n m n' m') V
  rw [h₁, h₂, Scheme.IdealSheafData.ker_subschemeι, ← productKer_eq,
    ← hTot, ← hProd]

/-- The total graph closure base-changed to the separation open. -/
abbrev separatedTotalGraphClosure : Scheme.{u} :=
  pullback M (G).imageι

/-- The product of block closures restricted to the separation open. -/
abbrev separatedBlockGraphClosure : Scheme.{u} :=
  pullback V (hilbertUnionGraphClosureProductι K n m n' m')

end QtSelection.Geometry.MonomialChart.Atlas
