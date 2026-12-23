import QtSelection.Geometry.Polygraph.SpecialArrangementHorizontalProjection
import QtSelection.Geometry.Polygraph.SpecialArrangementKernelLiftedBasis

/-!
# Homogeneous representatives for corrected special-arrangement lifts
-/

noncomputable section


namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*) [DecidableEq ι]

local notation "V" => VerticalRing K ι
local notation "A" => CoordinateRing K ι κ

variable {β : Type*}

omit [DecidableEq ι] in
private theorem horizontalDegreeProjection_groundBasis (ground : Module.Basis β V A)
    (degree : β → ℕ) (hDegree : ∀ i, ground i ∈ horizontalDegreeModule K ι κ (degree i))
    (d : ℕ) (i : β) :
    horizontalDegreeProjection K ι κ d (ground i) = if d = degree i then ground i else 0 := by
  have hFixed : horizontalDegreeProjection K ι κ (degree i) (ground i) = ground i :=
    (mem_horizontalDegreeModule K ι κ (degree i) (ground i)).mp (hDegree i)
  calc
    _ = horizontalDegreeProjection K ι κ d (horizontalDegreeProjection K ι κ (degree i) (ground i)) :=
      congrArg (horizontalDegreeProjection K ι κ d) hFixed.symm
    _ = _ := by rw [horizontalDegreeProjection_projection, hFixed]

variable {small large : Finset ι} (h : small ⊆ large) (added : Finset κ)
  (smaller larger : β → ℕ) (hbound : smaller ≤ larger)

local notation "S" => SpecialArrangementRing K ι κ large added
local notation "T" => SpecialArrangementRing K ι κ small added
local notation "f" => AlgHom.toLinearMap (specialArrangementRestriction K ι κ h added)
local notation "idx" => cutoffIndexEmbedding hbound

/-- Correcting an unmatched monomial lift by the shared basis preserves its
ground vector's horizontal degree. -/
theorem specialArrangementKernelBasisOfLiftedBases_exists_homogeneousCoefficients
    (ground : Module.Basis β V A) (degree : β → ℕ)
    (hDegree : ∀ i, ground i ∈ horizontalDegreeModule K ι κ (degree i))
    (B : Module.Basis (Σ i : β, Fin (larger i)) V S)
    (C : Module.Basis (Σ i : β, Fin (smaller i)) V T)
    (hB : ∀ i, B i = Ideal.Quotient.mk (specialArrangementIdeal K ι κ large added)
      (Polynomial.monomial i.2.val (ground i.1)))
    (hC : ∀ i, C i = Ideal.Quotient.mk (specialArrangementIdeal K ι κ small added)
      (Polynomial.monomial i.2.val (ground i.1)))
    (hMatch : ∀ i, f (B (idx i)) = C i)
    (j : {j : Σ i : β, Fin (larger i) // j ∉ Set.range idx}) :
    let basis := specialArrangementKernelBasisOfLiftedBases
      K ι κ h added smaller larger hbound B C hMatch
    ∃ p : Polynomial A,
      (∀ n : ℕ, p.coeff n ∈ horizontalDegreeModule K ι κ (degree j.val.1)) ∧
      Ideal.Quotient.mk (specialArrangementIdeal K ι κ large added) p = (basis j).val := by
  let d := degree j.val.1
  let P := specialArrangementHorizontalProjection K ι κ large added d
  let Q := specialArrangementHorizontalProjection K ι κ small added d
  let lift := splitBasisSection B C idx
  have hBP (i : Σ k : β, Fin (larger k)) : P (B i) = if d = degree i.1 then B i else 0 := by
    rw [hB, show P = specialArrangementHorizontalProjection K ι κ large added d from rfl,
      specialArrangementHorizontalProjection_monomial, horizontalDegreeProjection_groundBasis K ι κ ground degree hDegree]
    split_ifs <;> simp
  have hCP (i : Σ k : β, Fin (smaller k)) : Q (C i) = if d = degree i.1 then C i else 0 := by
    rw [hC, show Q = specialArrangementHorizontalProjection K ι κ small added d from rfl,
      specialArrangementHorizontalProjection_monomial, horizontalDegreeProjection_groundBasis K ι κ ground degree hDegree]
    split_ifs <;> simp
  have hLiftOnBasis (i : Σ k : β, Fin (smaller k)) : lift (C i) = B (idx i) :=
    splitBasisSection_apply_basis B C idx i
  have hLift : P.comp lift = lift.comp Q := by
    apply C.ext
    intro i
    simp only [LinearMap.comp_apply, hLiftOnBasis, hBP, hCP]
    change (if d = degree i.1 then B (idx i) else 0) =
      lift (if d = degree i.1 then C i else 0)
    split_ifs
    · exact (hLiftOnBasis i).symm
    · exact (map_zero lift).symm
  have hProj : P (B j.val) = B j.val := (hBP j.val).trans (ite_eq_left rfl)
  have hComm (x : S) : Q (f x) = f (P x) :=
    (specialArrangementRestriction_horizontalProjection K ι κ added h d x).symm
  let v : S := (specialArrangementKernelBasisOfLiftedBases
    K ι κ h added smaller larger hbound B C hMatch j).val
  apply exists_specialArrangement_homogeneousCoefficients K ι κ large added d v
  have hv : v = B j.val - lift (f (B j.val)) := by
    change ((splitBasisKernel B C idx f hMatch j : LinearMap.ker f) : S) = _
    rw [splitBasisKernel_apply, splitBasisKernelProjection_coe]
  change P v = v
  rw [hv, map_sub, hProj, show P (lift (f (B j.val))) = lift (Q (f (B j.val))) from
    DFunLike.congr_fun hLift _, hComm, hProj]

end QtSelection.Geometry.Polygraph
