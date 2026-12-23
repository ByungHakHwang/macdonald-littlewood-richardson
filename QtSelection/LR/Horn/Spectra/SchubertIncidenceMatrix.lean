import Mathlib.Analysis.Complex.Polynomial.Basic
import QtSelection.LR.Horn.Spectra.AffineIncidenceProjection
import QtSelection.LR.Horn.Spectra.ConstructibleIncidenceDensity
import QtSelection.LR.Horn.Spectra.SchubertIncidenceClosed
import QtSelection.LR.Horn.Spectra.SchubertIncidenceEquations

/-!
# Global incidence from local matrix-frame incidence

A matrix frame condition is the projection of a polynomial equation
locus. Incidence is closed by compactness of orthonormal frames, so a
nonempty open set of frame parameters implies incidence for every frame.
-/

noncomputable section

open Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {ι τ : Type*} {n : ℕ}

/-- The common plane condition in continuously varying matrix coordinates
is closed, including limits where a frame loses rank. -/
theorem isClosed_exists_plane_finrank_inf_matrixFlagKernel
    {X : Type*} [TopologicalSpace X]
    (S : ι → Finset (Fin n)) (M : ι → X → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i, Continuous (M i)) (r : ℕ) (k : ι → ℕ) :
    IsClosed {x : X | ∃ W : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ W = r ∧
      ∀ i, k i ≤ Module.finrank ℂ ↥(W ⊓ matrixFlagKernel (S i) (M i x))} := by
  let E := EuclideanSpace ℂ (Fin n)
  let e : E ≃ₗ[ℂ] (Fin n → ℂ) := WithLp.linearEquiv 2 ℂ _
  let P (i : ι) (x : X) : E →ₗ[ℂ] ({j : Fin n // j ∉ S i} → ℂ) :=
    LinearMap.pi (fun j ↦ (LinearMap.proj j.val).comp ((M i x).mulVecLin.comp e.toLinearMap))
  have hP (i : ι) : Continuous (fun t : X × E ↦ P i t.1 t.2) := by
    apply continuous_pi
    intro a
    change Continuous (fun t : X × E ↦ ((M i t.1) *ᵥ e t.2) a.val)
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finsetSum _ (fun b _ ↦ ?_)
    have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
    exact (((continuous_apply b).comp ((continuous_apply a.val).comp (hM i))).comp
      continuous_fst).mul (((continuous_apply b).comp he).comp continuous_snd)
  have hClosed := isClosed_exists_plane_finrank_inf_ker P hP r k
  have hKer (i : ι) (x : X) : LinearMap.ker (P i x) =
      (matrixFlagKernel (S i) (M i x)).comap e.toLinearMap := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_comap, mem_matrixFlagKernel]
    exact ⟨fun h j hj ↦ congrFun h ⟨j, hj⟩, fun h ↦ funext fun j ↦ h j.val j.property⟩
  have hInf (W : Submodule ℂ E) (T : Submodule ℂ (Fin n → ℂ)) :
      (W ⊓ T.comap e.toLinearMap).map e.toLinearMap = W.map e.toLinearMap ⊓ T := by
    ext v
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy.1, rfl⟩, hy.2⟩
    · rintro ⟨⟨y, hyW, rfl⟩, hyT⟩
      exact ⟨y, ⟨hyW, hyT⟩, rfl⟩
  convert hClosed using 1
  ext x
  constructor
  · rintro ⟨W, hW, hInc⟩
    let U := W.comap e.toLinearMap
    have hMap : U.map e.toLinearMap = W := by
      ext v
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hv
        exact ⟨e.symm v, by simpa [U] using hv, e.apply_symm_apply v⟩
    have hDim : Module.finrank ℂ U = r := by
      rw [← LinearEquiv.finrank_map_eq e U, hMap, hW]
    refine ⟨U, hDim, fun i ↦ ?_⟩
    rw [hKer, ← LinearEquiv.finrank_map_eq e, hInf, hMap]
    exact hInc i
  · rintro ⟨U, hU, hInc⟩
    let W := U.map e.toLinearMap
    refine ⟨W, (LinearEquiv.finrank_map_eq e U).trans hU, fun i ↦ ?_⟩
    have hi := hInc i
    rw [hKer, ← LinearEquiv.finrank_map_eq e, hInf] at hi
    exact hi

/-- A common plane exists for all complex matrix frames when it exists on
a nonempty ordinary open set of matrix-frame parameters. -/
theorem forall_exists_plane_finrank_inf_matrixFlagKernel_of_interior
    [Finite ι] [Finite τ] (frame : ι → τ) (S : ι → Finset (Fin n)) (r : ℕ) (k : ι → ℕ)
    {O : Set (τ × Fin n × Fin n → ℂ)} (hO : IsOpen O) (hNonempty : O.Nonempty)
    (hInc : ∀ x ∈ O, ∃ W : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ W = r ∧
      ∀ i, k i ≤ Module.finrank ℂ
        ↥(W ⊓ matrixFlagKernel (S i) (Matrix.of fun a b ↦ x (frame i, a, b)))) :
    ∀ x : τ × Fin n × Fin n → ℂ,
      ∃ W : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ W = r ∧
        ∀ i, k i ≤ Module.finrank ℂ
          ↥(W ⊓ matrixFlagKernel (S i) (Matrix.of fun a b ↦ x (frame i, a, b))) := by
  obtain ⟨I, hI⟩ := exists_schubertIncidence_ideal frame S r k
  obtain ⟨Z, hZ, hProj⟩ := exists_pointToPoint_constructible_projection I
  let M (i : ι) (x : τ × Fin n × Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun a b ↦ x (frame i, a, b)
  have hEq (x : τ × Fin n × Fin n → ℂ) :
      MvPolynomial.pointToPoint (k := ℂ) (K := ℂ) x ∈ Z ↔
        ∃ W : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ W = r ∧
          ∀ i, k i ≤ Module.finrank ℂ ↥(W ⊓ matrixFlagKernel (S i) (M i x)) :=
    (hProj x).trans (hI x).symm
  have hClosed : IsClosed {x | ∃ W : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ W = r ∧
          ∀ i, k i ≤ Module.finrank ℂ ↥(W ⊓ matrixFlagKernel (S i) (M i x))} :=
    isClosed_exists_plane_finrank_inf_matrixFlagKernel S M
      (fun i ↦ continuous_matrix fun a b ↦ continuous_apply (frame i, a, b)) r k
  have hEqClosed : IsClosed {x : τ × Fin n × Fin n → ℂ |
      MvPolynomial.pointToPoint (k := ℂ) (K := ℂ) x ∈ Z} := by
    simpa only [← hEq] using hClosed
  let X := τ × Fin n × Fin n → ℂ
  let U : Set X := Set.univ
  let V : Set U := Subtype.val ⁻¹' O
  have hAll := forall_mem_of_constructible_complexPoints_closed hZ
    (W := U) isOpen_univ (hEqClosed.preimage continuous_subtype_val)
    (V := V) (hO.preimage continuous_subtype_val)
    (by obtain ⟨x, hx⟩ := hNonempty; exact ⟨⟨x, Set.mem_univ _⟩, hx⟩)
    (fun x hx ↦ (hEq x.val).mpr (hInc x.val hx))
  intro x
  exact (hEq x).mp (hAll ⟨x, Set.mem_univ x⟩)

end QtSelection.LR.Horn
