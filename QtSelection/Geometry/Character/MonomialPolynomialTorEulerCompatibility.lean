import QtSelection.Geometry.Character.GraphClosureEmptyBothPointTor
import QtSelection.Geometry.Replication.GlobalMonomialGeometry

/-!
# Polynomial Tor and the literal union graph character
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open QtSelection.Geometry.Canonical

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas Replication QtSelection.Macdonald

set_option backward.isDefEq.respectTransparency false

/-- When both inputs are empty, the literal polynomial Tor trace is one
at every pair of torus weights. -/
theorem monomialPolynomialTorEulerTraceAllLengths_empty_both (K : Type) [Field K] (s t : Kˣ) :
    monomialPolynomialTorEulerTraceAllLengths (n := 0) (m := 0) K ⊥ ⊥ ⊥
      (by simp) (by simp) (by simp) s t = 1 := by
  let A := OrderedLabel.{0} (⊥ : YoungDiagram).card
  let : IsEmpty A := ⟨fun a ↦ by
    have ha := a.down.isLt
    simp [YoungDiagram.card] at ha⟩
  let : Unique (Equiv.Perm A) := ⟨⟨1⟩, fun g ↦ Equiv.ext (fun a ↦ isEmptyElim a)⟩
  rw [monomialPolynomialTorEulerTraceAllLengths_eq_signExteriorTrace]
  unfold monomialTripleSignExteriorTraceAllLengths
  simp_rw [alternating_exteriorTrace_permutation]
  simp [permutationSign_eq_prod_parts]

/-- The original derived graph sign fibre for the two empty inputs has
the literal polynomial Tor Euler trace at every pair of torus weights. -/
theorem emptyBothGraphSignPointTorEuler_eq_polynomialTorEulerTrace (K : Type) [Field K]
    (p : Spec (CommRingCat.of K) ⟶ hilbertTriple K 0 0 0) (r : ℕ) (s t : Kˣ) :
    let A := schemeModuleTensor (schemeClosedStructureModule (hilbertUnionGraphMap K 0 0).imageι)
      (emptyBothOrderedInputSignSheaf K)
    (∑ d ∈ Finset.range (r + 1), (-1 : K) ^ d *
      LinearMap.trace K (schemeModulePointTor p A d) LinearMap.id) =
        monomialPolynomialTorEulerTraceAllLengths (n := 0) (m := 0) K ⊥ ⊥ ⊥
          (by simp) (by simp) (by simp) s t :=
  (emptyBothGraphSignPointTorEuler_eq_one K p r).trans
    (monomialPolynomialTorEulerTraceAllLengths_empty_both K s t).symm

/-- At a monomial point outside the original Hilbert union graph, the
literal all-length polynomial Tor character vanishes. -/
theorem monomialPolynomialTorEulerTraceAllLengths_eq_zero_of_not_mem_graph
    (hFlat : ∀ n (hn : 0 < n), Flat (isospectralToHilbert ℂ hn)) (hSocle : punctualOrderedFiberSocleOne ℂ)
    (T : DiagramTriple) (h : T.output.card = T.left.card + T.right.card) (ev : QTField →+* ℂ)
    (hp : (hilbertDiagramTriplePoint T h) (IsLocalRing.closedPoint ℂ) ∉
      Set.range (hilbertUnionGraphMap ℂ T.left.card T.right.card).imageι) :
    let q := Units.map (RingHom.toMonoidHom ev) (Units.mk0 qParameter qParameter_ne_zero)
    let t := Units.map (RingHom.toMonoidHom ev) (Units.mk0 tParameter tParameter_ne_zero)
    monomialPolynomialTorEulerTraceAllLengths ℂ T.left T.right T.output rfl rfl h q t⁻¹ = 0 := by
  have hCoeff : stableStructureCoeff T.left T.right T.output = 0 :=
    not_ne_iff.mp fun hne ↦ hp (by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker]
      exact (monomialUnionGraph_geometry_of_isospectralFlat_and_punctualSocle hFlat hSocle T h).2.1.mpr hne)
  refine (monomialPolynomialTorEulerTraceAllLengths_eq_mapped_structureCoeff ℂ T.left T.right T.output
    rfl rfl h ev (hFlat _) (hFlat _) (hFlat _)).trans ?_
  rw [hCoeff, mul_zero, map_zero]

end QtSelection.Geometry.Character
