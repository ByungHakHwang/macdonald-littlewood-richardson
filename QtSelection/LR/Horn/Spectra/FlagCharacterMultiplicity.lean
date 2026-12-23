import QtSelection.LR.Schur
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Recovering LR multiplicities from a character decomposition

An equality of Schur character values on the invertible diagonal
matrices gives a polynomial identity. The Schur coordinates in the
fixed degree count the occurrences of each bounded partition.
-/

noncomputable section

open MvPolynomial TauCeti

namespace QtSelection.LR.Horn

private abbrev BoundedShape (n d : ℕ) := {μ : d.Partition // (YoungDiagram.ofPartition μ).colLen 0 ≤ n}

private theorem exists_boundedDiagramSchurCoordinate {n d : ℕ} (ν : BoundedShape n d) :
    ∃ f : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ, ∀ μ : BoundedShape n d,
      f (diagramSchurPoly n ℂ (YoungDiagram.ofPartition μ.val)) = if μ = ν then 1 else 0 := by
  classical
  let b := schurPolyBasis (Fin n) ℂ d
  let idx (μ : BoundedShape n d) : {p : d.Partition // p.parts.card ≤ Fintype.card (Fin n)} :=
    ⟨μ.val, by simpa only [Fintype.card_fin, YoungDiagram.colLen_zero_ofPartition] using μ.property⟩
  obtain ⟨f,hf⟩ := (b.coord (idx ν)).exists_extend
  refine ⟨f,fun μ ↦ ?_⟩
  have he := DFunLike.congr_fun hf (b (idx μ))
  change f (b (idx μ)).val = b.coord (idx ν) (b (idx μ)) at he
  rw [coe_schurPolyBasis, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at he
  have hid : idx μ = idx ν ↔ μ = ν :=
    ⟨fun h ↦ Subtype.ext (show (idx μ).val = (idx ν).val from congrArg Subtype.val h), fun h ↦ h ▸ rfl⟩
  simp only [hid] at he
  simpa only [idx, schurPoly_eq_rename, rename_diagramSchurPoly] using he

/-- A diagonal character decomposition of a Schur product counts the
tableau LR coefficient as the number of occurrences of the output
partition among the summands. -/
theorem coefficient_eq_card_of_schur_character_decomposition {ι : Type*} [Fintype ι] {n : ℕ}
    (A B : YoungDiagram) (label : ι → BoundedShape n (A.card + B.card))
    (h : ∀ x : Fin n → ℂ, (∀ j, x j ≠ 0) →
      MvPolynomial.eval x (diagramSchurPoly n ℂ A) * MvPolynomial.eval x (diagramSchurPoly n ℂ B) =
        ∑ i, MvPolynomial.eval x (diagramSchurPoly n ℂ (YoungDiagram.ofPartition (label i).val)))
    (ν : BoundedShape n (A.card + B.card)) :
    coefficient A B (YoungDiagram.ofPartition ν.val) = Nat.card {i : ι // label i = ν} := by
  classical
  have hPoly : diagramSchurPoly n ℂ A * diagramSchurPoly n ℂ B =
      ∑ i, diagramSchurPoly n ℂ (YoungDiagram.ofPartition (label i).val) := by
    refine MvPolynomial.funext_set (fun _ ↦ (Set.univ : Set ℂ) \ {0})
      (fun _ ↦ Set.infinite_univ.sdiff (Set.finite_singleton _)) ?_
    intro x hx
    have hx₀ (j : Fin n) : x j ≠ 0 := fun e ↦ (hx j (Set.mem_univ j)).2 (by simp [e])
    simpa only [map_mul, map_sum] using h x hx₀
  obtain ⟨f,hf⟩ := exists_boundedDiagramSchurCoordinate ν
  have hLeft : f (diagramSchurPoly n ℂ A * diagramSchurPoly n ℂ B) =
      (coefficient A B (YoungDiagram.ofPartition ν.val) : ℂ) := by
    rw [diagramSchurPoly_mul_eq_sum, map_sum, Finset.sum_eq_single ν]
    · rw [map_nsmul, hf, ite_eq_left rfl, nsmul_eq_mul, mul_one]
    · intro μ _ hne
      rw [map_nsmul, hf, ite_eq_right hne, nsmul_zero]
    · simp
  have hRight : f (∑ i, diagramSchurPoly n ℂ (YoungDiagram.ofPartition (label i).val)) =
      (Nat.card {i : ι // label i = ν} : ℂ) := by
    rw [map_sum, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    simp only [hf, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hPoly, hRight] at hLeft
  exact_mod_cast hLeft.symm

end QtSelection.LR.Horn
