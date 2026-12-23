import QtSelection.Geometry.Cohomology.AffineVanishing
import QtSelection.Geometry.Cohomology.MayerVietorisVanishing
import QtSelection.Geometry.Cohomology.PrincipalCechRegularTriple
import QtSelection.Geometry.Cohomology.StructureUnitQuasicoherent
import QtSelection.Algebra.PrimeLocalGrade
import QtSelection.Geometry.Cohomology.RegularTriplePowers
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Degree-one cohomology of an affine open complement

Over a Noetherian affine open, the first structure-sheaf cohomology of an
open subset vanishes when the regular module has depth at least three at
every point of its complement.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace QtSelection.Geometry.Cohomology

universe u

variable {X : Scheme.{u}} {U W : X.Opens}

/-- A compact open of an affine open is a finite union of its principal opens. -/
theorem exists_finite_principalCover_of_isCompact (hU : IsAffineOpen U) (hWU : W ≤ U)
    (hW : IsCompact (W : Set X)) :
    ∃ (n : ℕ) (g : Fin n → Γ(X, U)), (⨆ i, X.basicOpen (g i)) = W := by
  classical
  have hlocal (p : W) : ∃ a : Γ(X, U), X.basicOpen a ≤ W ∧ (p : X) ∈ X.basicOpen a :=
    hU.exists_basicOpen_le p (hWU p.property)
  choose a hle hmem using hlocal
  obtain ⟨s, hs⟩ := hW.elim_finite_subcover (fun x : W => (X.basicOpen (a x) : Set X))
    (fun x => (X.basicOpen (a x)).isOpen)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩)
  let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  let g : Fin (Fintype.card s) → Γ(X, U) := fun i ↦ a (e.symm i)
  refine ⟨_, g, le_antisymm (iSup_le fun i ↦ hle (e.symm i)) ?_⟩
  intro x hx
  obtain ⟨p, hp, hxp⟩ := hs hx
  obtain ⟨p, rfl⟩ := hp
  obtain ⟨hp, hxp⟩ := Set.mem_iUnion.mp hxp
  exact (le_iSup (fun i ↦ X.basicOpen (g i)) (e ⟨p, hp⟩))
    (by simpa [g] using hxp)

end QtSelection.Geometry.Cohomology
