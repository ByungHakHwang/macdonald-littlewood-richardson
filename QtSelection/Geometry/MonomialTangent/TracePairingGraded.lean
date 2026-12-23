import QtSelection.Geometry.MonomialTangent.WeightCount
import QtSelection.Geometry.MonomialTangent.SymplecticReduction

/-!
# Homogeneous representatives and perfect pairings of hook sectors

A graded surjection from the commuting deformation space gives homogeneous
representatives. A nondegenerate form respecting complementary degrees pairs
the two hook sectors perfectly.
-/

noncomputable section


namespace QtSelection.Geometry.TracePairingDiagram

open MonomialTangent SymplecticReduction MvPolynomial

variable {K ι : Type*} [Field K] [Fintype ι] (μ : YoungDiagram)

local notation "A" => MvPolynomial (Fin 2) K
local notation "I" => diagramIdeal K μ
local notation "H" => I →ₗ[A] (A ⧸ I)
local notation "M" => Matrix ι ι K

/-- A homogeneous ideal tangent has a representative of the same bidegree,
whenever the map from commuting deformations is surjective and graded. -/
theorem exists_homogeneous_matrix_preimage (w : ι → ℤ × ℤ) (X Y : M)
    (hX : HasMatrixShift w (1, 0) X) (hY : HasMatrixShift w (0, 1) Y)
    (f : commutingDeformations X Y →ₗ[K] H) (hf : Function.Surjective f)
    (hGraded : ∀ (d : ℤ × ℤ) (p : commutingDeformations X Y), HasMatrixWeight w d p.val →
      f p ∈ homogeneousSector K μ d.1 d.2)
    (d : ℤ × ℤ) (φ : H) (hφ : φ ∈ homogeneousSector K μ d.1 d.2) :
    ∃ p : commutingDeformations X Y, HasMatrixWeight w d p.val ∧ f p = φ := by
  obtain ⟨p, hp⟩ := hf φ
  let g (e : ℤ × ℤ) : commutingDeformations X Y :=
    ⟨projectMatrixDirection w e p.val,
      projectMatrixDirection_mem_commutingDeformations w X Y hX hY e p.prop⟩
  let W := insert d (matrixDirectionWeights w)
  have hD : ∀ e, HasMatrixWeight w e (g e).val := fun e =>
    projectMatrixDirection_hasWeight w e p.val
  have hG : ∀ e, f (g e) ∈ homogeneousSector K μ e.1 e.2 :=
    fun e => hGraded e (g e) (hD e)
  have hgSum : ∑ e ∈ W, g e = p := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, g, W]
    exact sum_projectMatrixDirection_insert w d p.val
  have hfSum : ∑ e ∈ W, f (g e) = φ := by rw [← map_sum, hgSum, hp]
  refine ⟨g d, hD d, ?_⟩
  apply hom_ext_rows K μ
  intro i
  apply (quotientCoefficients K μ).injective
  funext c
  by_cases ht : DegreeTarget μ d.1 d.2 i c
  · have hEq : ∑ e ∈ W, quotientCoefficients K μ (f (g e) (rowGenerator K μ i)) c =
        quotientCoefficients K μ (φ (rowGenerator K μ i)) c := by
      rw [← hfSum]
      simp only [LinearMap.sum_apply, map_sum, Finset.sum_apply]
    have hz (e : ℤ × ℤ) (_ : e ∈ W) (hne : e ≠ d) :
        quotientCoefficients K μ (f (g e) (rowGenerator K μ i)) c = 0 := by
      apply (hG e) i c
      intro he
      have heq := (degreeTarget_iff_rowCellDegree μ e.1 e.2 i c).mp he
      have hdq := (degreeTarget_iff_rowCellDegree μ d.1 d.2 i c).mp ht
      exact hne (heq.symm.trans hdq)
    rw [Finset.sum_eq_single_of_mem d (Finset.mem_insert_self _ _) hz] at hEq
    exact hEq
  · exact ((hG d) i c ht).trans (hφ i c ht).symm

theorem graded_traceForm_eq_zero (w : ι → ℤ × ℤ) (X Y : M)
    (hX : HasMatrixShift w (1, 0) X) (hY : HasMatrixShift w (0, 1) Y)
    (f : commutingDeformations X Y →ₗ[K] H) (hf : Function.Surjective f)
    (hGraded : ∀ (d : ℤ × ℤ) (p : commutingDeformations X Y), HasMatrixWeight w d p.val →
      f p ∈ homogeneousSector K μ d.1 d.2)
    (B : LinearMap.BilinForm K H)
    (hTrace : ∀ p q : commutingDeformations X Y, B (f p) (f q) = traceForm p.val q.val)
    {d e : ℤ × ℤ} {φ ψ : H}
    (hφ : φ ∈ homogeneousSector K μ d.1 d.2) (hψ : ψ ∈ homogeneousSector K μ e.1 e.2)
    (h : d + e ≠ (-1, -1)) : B φ ψ = 0 := by
  obtain ⟨p, hp, rfl⟩ := exists_homogeneous_matrix_preimage μ w X Y hX hY f hf hGraded d φ hφ
  obtain ⟨q, hq, rfl⟩ := exists_homogeneous_matrix_preimage μ w X Y hX hY f hf hGraded e ψ hψ
  rw [hTrace]
  exact traceForm_eq_zero_of_weight w hp hq h

end QtSelection.Geometry.TracePairingDiagram

namespace QtSelection.Geometry.MonomialTangent
open MvPolynomial
variable (K : Type*) [Field K] (μ : YoungDiagram)
local notation "A" => MvPolynomial (Fin 2) K
local notation "I" => diagramIdeal K μ
local notation "H" => I →ₗ[A] (A ⧸ I)

section HookSectors

variable (a l : ℕ)

local notation "L" => homogeneousSector K μ (Prod.fst (lowerWeight a l)) (Prod.snd (lowerWeight a l))
local notation "U" => homogeneousSector K μ (Prod.fst (upperWeight a l)) (Prod.snd (upperWeight a l))

/-- Orthogonality of all pairs of degrees whose sum is different from the trace degree. -/
def tracePairsComplementaryDegrees (B : LinearMap.BilinForm K H) : Prop :=
  ∀ {d e : ℤ × ℤ} {φ ψ : H},
    φ ∈ homogeneousSector K μ d.1 d.2 → ψ ∈ homogeneousSector K μ e.1 e.2 →
    d + e ≠ (-1, -1) → B φ ψ = 0

private def upperHookTraceToDual (B : LinearMap.BilinForm K H) :
    U →ₗ[K] Module.Dual K L :=
  B.flip.compl₁₂ (Submodule.subtype U) (Submodule.subtype L)

private theorem upperHookTraceToDual_injective (B : LinearMap.BilinForm K H)
    (hNondegenerate : B.Nondegenerate) (hWeight : tracePairsComplementaryDegrees K μ B) :
    Function.Injective (upperHookTraceToDual K μ a l B) := by
  let _ : AddCommGroup U := Module.addCommMonoidToAddCommGroup K
  let _ : AddCommGroup (Module.Dual K L) := Module.addCommMonoidToAddCommGroup K
  rw [← LinearMap.ker_eq_bot (f := upperHookTraceToDual K μ a l B), Submodule.eq_bot_iff]
  intro z hz
  apply Subtype.ext
  change z.val = 0
  apply hNondegenerate.2
  intro φ
  obtain ⟨g, rfl⟩ := (degreeSumEquiv K μ).surjective φ
  rw [degreeSumEquiv_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun d _ => ?_
  have hpair : lowerWeight a l + upperWeight a l = (-1, -1) := by
    simp only [lowerWeight, upperWeight, Nat.cast_add, Nat.cast_one, Prod.mk_add_mk]
    congr 1 <;> omega
  by_cases hd : d.val = lowerWeight a l
  · have hg : (g d).val ∈ L := by simpa only [← hd] using (g d).prop
    have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hz) ⟨(g d).val, hg⟩
    exact h
  · exact hWeight (g d).prop z.prop
      (fun h => hd (add_right_cancel (h.trans hpair.symm)))

/-- The ambient upper hook sector is the dual of its lower hook sector via
the trace pairing. -/
def gradedUpperHookDualEquiv (B : LinearMap.BilinForm K H)
    (hNondegenerate : B.Nondegenerate) (hWeight : tracePairsComplementaryDegrees K μ B) :
    U ≃ₗ[K] Module.Dual K L := by
  letI := finiteDimensional_monomialTangent K μ
  letI : FiniteDimensional K L := FiniteDimensional.finiteDimensional_submodule L
  letI : FiniteDimensional K U := FiniteDimensional.finiteDimensional_submodule U
  letI : AddCommGroup U := Module.addCommMonoidToAddCommGroup K
  letI : AddCommGroup (Module.Dual K L) := Module.addCommMonoidToAddCommGroup K
  letI : AddCommGroup L := Module.addCommMonoidToAddCommGroup K
  letI : FiniteDimensional K (Module.Dual K L) := Subspace.instModuleDualFiniteDimensional
  let f : U →ₗ[K] Module.Dual K L := upperHookTraceToDual K μ a l B
  have hf : Function.Injective f := upperHookTraceToDual_injective K μ a l B hNondegenerate hWeight
  refine f.linearEquivOfInjective hf ?_
  rw [Subspace.dual_finrank_eq]
  change Module.finrank K (homogeneousSector K μ (a : ℤ) (-((l + 1 : ℕ) : ℤ))) =
    Module.finrank K (homogeneousSector K μ (-((a + 1 : ℕ) : ℤ)) (l : ℤ))
  rw [finrank_homogeneousSector_upper K μ a l,
    finrank_homogeneousSector_lower K μ (a + 1) l (Nat.zero_lt_succ a), Nat.add_sub_cancel]

theorem gradedUpperHookDualEquiv_apply (B : LinearMap.BilinForm K H)
    (hNondegenerate : B.Nondegenerate) (hWeight : tracePairsComplementaryDegrees K μ B)
    (z : U) (w : L) :
    gradedUpperHookDualEquiv K μ a l B hNondegenerate hWeight z w = B w.val z.val :=
  rfl

end HookSectors
end QtSelection.Geometry.MonomialTangent
